import Sphincs.Proof.Reduction.Keys
import Sphincs.Proof.Infrastructure.Program
import Sphincs.Model.MultiUserUnforgeability

/-!
# The game of `N` keys, with the secret keys behind two queries

A signature needs the secret key twice: for the walk of the randomizers of its message, and for
its tail once the index and the selection are known. Everything else, the search for a
randomizer whose index lands and the digest, uses the public key only.

`play` is the game of `N` keys in this form. The adversary gets the public keys; its signing
requests are answered through two queries to the keys, `KeySpec`. The game counts the hash calls
of the adversary and of the verification of its forgery, and the signing requests per user:
beyond the budgets `qH` and `r` it answers nothing and sets a flag. A request that was answered
before gets the same answer again.

`realImpl` answers the two queries with secret keys. `Reduction/Translate.lean` answers them
from a table.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser

variable (p : Params) (F : FewTime) (N : ℕ)

/-- The tail of a signature: the opening and the layers, if the signer finds them. -/
abbrev Tail := Option (F.Opening × ((j : Fin p.layers) → LayerSignature p j))

/-- The queries to the keys: the walk of the randomizers of a message of a user, and the tail of
a signature of a user at an index with a selection. -/
abbrev KeySpec : OracleSpec ((Fin N × Message) ⊕ (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)) :=
  ((Fin N × Message) →ₒ (Digest × Digest)) +
    ((Fin N × Fin (2 ^ p.totalHeight) × F.Selection) →ₒ Tail p F)

/-- The random-oracle world with the queries to the keys. -/
abbrev GameSpec := OracleWorld + KeySpec p F N

/-- The secret key that holds a public key only, for the algorithms that use nothing else. -/
def SecretKey.ofPublic (pk : PublicKey) : SecretKey := { seed := 0, prf := 0, publicKey := pk }

variable {p F N}

/-- The walk of the randomizers of a message of a user. -/
def askWalk (u : Fin N) (message : Message) : OracleComp (GameSpec p F N) (Digest × Digest) :=
  liftM ((GameSpec p F N).query (.inr (.inl (u, message))))

/-- The tail of a signature of a user. -/
def askTail (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    OracleComp (GameSpec p F N) (Tail p F) :=
  liftM ((GameSpec p F N).query (.inr (.inr (u, index, selected))))

/-- A computation of the random-oracle world, in the game. -/
def liftWorld {α : Type} (x : OracleComp OracleWorld α) : OracleComp (GameSpec p F N) α :=
  simulateQ (fun t => liftM ((GameSpec p F N).query (.inl t))) x

/-- The queries of a computation of the random-oracle world are answered as queries of the
world. -/
theorem simulateQ_liftWorld {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (GameSpec p F N) m) (x : OracleComp OracleWorld α) :
    simulateQ impl (liftWorld x) = simulateQ (fun t => impl (.inl t)) x := by
  unfold liftWorld
  rw [Sphincs.Proof.simulateQ_comp]
  exact congrArg (fun h => simulateQ h x) (funext fun t => simulateQ_spec_query _ _)

/-- A signature of a user, with two queries to its key; with the signature, the index and the
selection of its digest. -/
def signVia (hp : p.Valid) (pk : PublicKey) (u : Fin N) (message : Message) :
    OracleComp (GameSpec p F N)
      (Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)) := do
  let walk ← askWalk u message
  let some randomizer ← liftWorld
    (grind p (SecretKey.ofPublic pk) message walk.2 attemptLimit walk.1) | return none
  let digest ← liftWorld (MessageDigest.digest p F pk message randomizer)
  let tail ← askTail u ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
    (MessageDigest.selection p F digest)
  return tail.map fun tail => ({ randomizer, opening := tail.1, layers := tail.2 },
    ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩,
    MessageDigest.selection p F digest)

variable (p F N)

/-- What the game keeps: the signing requests that it answered with their answers, for every
signature that it gave the user with the index and the selection of its digest, the number of
hash calls, and whether a budget was exceeded. -/
structure GameState where
  signed : List (SignRequest Message N × Option (Signature p F)) := []
  opened : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection) := []
  hashes : ℕ := 0
  over : Bool := false

variable {p F N}

/-- The signing requests of a user that the game answered. -/
def GameState.requests (g : GameState p F N) (u : Fin N) : ℕ :=
  g.signed.countP fun entry => decide (entry.1.user = u)

/-- The answer to a signing request, if the game answered it. -/
def GameState.answer (g : GameState p F N) (request : SignRequest Message N) :
    Option (Option (Signature p F)) :=
  (g.signed.find? fun entry => decide (entry.1 = request)).map Prod.snd

/-- The hash calls and the samples of the adversary and of the verification: a hash call beyond
the budget is not answered. -/
def worldHandler (qH : ℕ) :
    QueryImpl OracleWorld (StateT (GameState p F N) (OracleComp (GameSpec p F N)))
  | .inl n => StateT.lift (liftM ((GameSpec p F N).query (.inl (.inl n))))
  | .inr x => StateT.mk fun g =>
    if g.hashes < qH then
      (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
        (liftM ((GameSpec p F N).query (.inl (.inr x))) : OracleComp (GameSpec p F N) HashOutput)
    else pure (default, { g with over := true })

/-- The signing requests: a request answered before gets its answer again, and a request beyond
the budget of its user is not answered. -/
def signHandler (hp : p.Valid) (r : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (SigningSpec Message (Signature p F) N)
      (StateT (GameState p F N) (OracleComp (GameSpec p F N))) :=
  fun request => StateT.mk fun g =>
    match g.answer request with
    | some answer => pure (answer, g)
    | none =>
      if g.requests request.user < r then
        (fun found => (found.map Prod.fst, { g with
            signed := g.signed ++ [(request, found.map Prod.fst)],
            opened := g.opened ++ (found.map fun s => (request.user, s.2)).toList })) <$>
          signVia hp (pk request.user) request.user request.message
      else pure (none, { g with over := true })

/-- The game of `N` keys with budgets: run the adversary on the public keys and verify its
forgery. -/
def play (hp : p.Valid) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (pk : Fin N → PublicKey) :
    OracleComp (GameSpec p F N) ((Forgery Message (Signature p F) N × Bool) × GameState p F N) :=
  (do
    let forgery ← simulateQ
      (worldHandler (p := p) (F := F) (N := N) qH + signHandler (F := F) hp r pk)
      (adversary.main pk)
    let verified ← simulateQ (worldHandler (p := p) (F := F) (N := N) qH)
      (verify p F (pk forgery.user) forgery.message forgery.signature)
    return (forgery, verified) :
      StateT (GameState p F N) (OracleComp (GameSpec p F N)) _).run {}

/-- The forgery verifies, it is not an answer of the game to its request, and no budget was
exceeded. -/
def Won (out : (Forgery Message (Signature p F) N × Bool) × GameState p F N) : Prop :=
  out.1.2 = true ∧ out.2.over = false ∧
    ¬ ∃ entry ∈ out.2.signed, entry.1 = out.1.1.request ∧ entry.2 = some out.1.1.signature

instance (out : (Forgery Message (Signature p F) N × Bool) × GameState p F N) :
    Decidable (Won out) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ¬ ∃ entry ∈ out.2.signed, _ ∧ _))

/-! ## The keys of the real game -/

/-- The queries of the game with secret keys: those to the keys are answered by the algorithms
of the scheme. -/
def realImpl (sk : Fin N → SecretKey) : QueryImpl (GameSpec p F N) (OracleComp OracleWorld)
  | .inl t => liftM (OracleWorld.query t)
  | .inr (.inl (u, message)) => randomizerWalk (sk u) message
  | .inr (.inr (u, index, selected)) => signTail p F (sk u) index.val selected

/-- The search for a randomizer uses the public key only. -/
theorem grind_ofPublic {m : Type → Type} [Monad m] [HasQuery HashSpec m] (sk : SecretKey)
    (message : Message) (step : Digest) (attempts : ℕ) (randomizer : Digest) :
    grind (m := m) p (SecretKey.ofPublic sk.publicKey) message step attempts randomizer =
      grind p sk message step attempts randomizer := by
  induction attempts generalizing randomizer with
  | zero => rfl
  | succ attempts ih =>
    simp only [grind]
    refine bind_congr fun first => ?_
    rw [ih]
    rfl

/-- With secret keys, a computation of the random-oracle world stays what it is. -/
theorem simulateQ_realImpl_liftWorld {α : Type} (sk : Fin N → SecretKey)
    (x : OracleComp OracleWorld α) :
    simulateQ (realImpl (p := p) (F := F) sk) (liftWorld x) = x := by
  rw [simulateQ_liftWorld]
  have h : (fun t => realImpl (p := p) (F := F) sk (.inl t)) = QueryImpl.id' OracleWorld :=
    funext fun t => (QueryImpl.id'_apply t).symm
  rw [h]
  exact simulateQ_id' x

theorem simulateQ_realImpl_askWalk (sk : Fin N → SecretKey) (u : Fin N) (message : Message) :
    simulateQ (realImpl (p := p) (F := F) sk) (askWalk u message) =
      randomizerWalk (sk u) message :=
  simulateQ_spec_query _ _

theorem simulateQ_realImpl_askTail (sk : Fin N → SecretKey) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    simulateQ (realImpl sk) (askTail u index selected) =
      signTail p F (sk u) index.val selected :=
  simulateQ_spec_query _ _

/-- **With secret keys, the two queries make the signature of the scheme.** -/
theorem simulateQ_realImpl_signVia (hp : p.Valid) (sk : Fin N → SecretKey) (u : Fin N)
    (message : Message) :
    (fun found => found.map Prod.fst) <$>
        simulateQ (realImpl sk) (signVia (F := F) hp (sk u).publicKey u message) =
      sign p F (sk u) message := by
  rw [sign_eq_tail]
  unfold signVia
  rw [simulateQ_bind, simulateQ_realImpl_askWalk, map_bind]
  refine bind_congr fun walk => ?_
  rw [simulateQ_bind, simulateQ_realImpl_liftWorld, grind_ofPublic, map_bind]
  refine bind_congr fun found => ?_
  cases found with
  | none =>
    change _ <$> simulateQ (realImpl sk) (pure none) = _
    rw [simulateQ_pure, map_pure]
    rfl
  | some randomizer =>
    change _ <$> simulateQ (realImpl sk) (_ >>= _) = _
    rw [simulateQ_bind, simulateQ_realImpl_liftWorld, map_bind]
    refine bind_congr fun digest => ?_
    rw [simulateQ_bind, simulateQ_realImpl_askTail, map_bind]
    refine bind_congr fun tail => ?_
    rw [simulateQ_pure, map_pure]
    cases tail <;> rfl

end Sphincs.LeanSphincs
