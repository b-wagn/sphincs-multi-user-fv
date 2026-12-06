import Sphincs.Proof.Reduction.Event
import Sphincs.Proof.Reduction.Trace

/-!
# What the game of a table keeps true

The game with the keys of a table runs under the simulator with the table. This file names the
state of the two together and what every query keeps true in it (`EInv`):

* the simulator reveals public values only, where the public set is that of the selections that
  the game opened;
* every opened index lands in the kept subtree of its user, and the encodings up to the counter
  of every key on its path are revealed;
* under every hash function that follows the table and extends the log of the simulator, the
  answers of the game are the signatures of the scheme, and the opened selections are those of
  the digests of these signatures.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}

variable (hp S N) in
/-- The state of the simulator for `N` keys: its log and its flag, and the state of the table
and of the random oracle. -/
abbrev SimState : Type :=
  State Bytes HashOutput ×
    HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput

/-- The queries of the game with the keys of a table, answered by the simulator with the
table. -/
noncomputable def gameSim (hF : S.Describes F) (T : (hypertree hp S).Table N) :
    QueryImpl (GameSpec p F N) (StateT (SimState hp S N) ProbComp) :=
  fun t => simulateQ (tableSim (keyGraph hp S N) T) (keysImpl hF t)

variable {T : (hypertree hp S).Table N}

/-- The game with the keys of a table under the simulator is the game under `gameSim`. -/
theorem simulateQ_gameSim {α : Type} (X : OracleComp (GameSpec p F N) α) :
    simulateQ (tableSim (keyGraph hp S N) T) (simulateQ (keysImpl hF) X) =
      simulateQ (gameSim hF T) X :=
  simulateQ_comp _ _ _

theorem gameSim_sample (n : ℕ) :
    gameSim hF T (.inl (.inl n)) = sampleSim (keyGraph hp S N) T n :=
  simulateQ_spec_query _ _

theorem gameSim_hash (x : Bytes) :
    gameSim hF T (.inl (.inr x)) = hashSim (keyGraph hp S N) T x :=
  simulateQ_spec_query _ _

/-- A hash function follows the table and extends the log of the simulator. -/
def Compatible (T : (hypertree hp S).Table N) (s : State Bytes HashOutput) (H : HashFun) : Prop :=
  (hypertree hp S).Follows N H T ∧ ∀ x y, s.log x = some y → H x = y

theorem Compatible.mono {s s' : State Bytes HashOutput} {H : HashFun}
    (h : Compatible T s' H) (hlog : ∀ x y, s.log x = some y → s'.log x = some y) :
    Compatible T s H :=
  ⟨h.1, fun x y hxy => h.2 x y (hlog x y hxy)⟩

/-- **What the game of a table keeps true**, in the state of the game and of the simulator. -/
structure EInv (hG : S.Guards hF Snd) (T : (hypertree hp S).Table N)
    (w : GameState p F N × SimState hp S N) : Prop where
  /-- The simulator answers as the labelled oracle and reveals public values only. -/
  inv : Inv (keyGraph hp S N) T (PubT hG T w.1.opened) w.2
  /-- The revealed values are those of the table. -/
  knownT : KnownT T w.2.2.known
  /-- The label of every node whose input was answered is revealed. -/
  revealed : Revealed (keyGraph hp S N) T w.2.1 w.2.2.known
  /-- The parameters of the users are revealed. -/
  params : ∀ u : Fin N,
    (w.2.2.known (Layout.halfC (Layout.paramNode (L := hypertree hp S) u) 0)).isSome = true
  /-- Every opened index lands in the kept subtree of its user. -/
  landed : ∀ e ∈ w.1.opened, Merkle.Landed p (Layout.param T e.1) e.2.1.val
  /-- The encodings of the keys on the path of an opened index are revealed up to their
  counters. -/
  searched : ∀ e ∈ w.1.opened, ∀ (j : Fin p.layers) (c : Counter) (digit : Fin p.chains → ℕ),
    encSearch (encDigits (Layout.labs T e.1) (keyOn e.2.1.val e.2.1.isLt j))
      WotsC.counterLimit 0 = some (c, digit) →
    ∀ k ≤ c.toNat, (w.2.2.known
      (encC e.1 (keyOn e.2.1.val e.2.1.isLt j) (BitVec.ofNat 32 k))).isSome = true
  /-- The answers of the game are the signatures of the scheme. -/
  signed : ∀ H, Compatible T w.2.1 H → ∀ entry ∈ w.1.signed,
    entry.2 = eval H (sign p F (tableSecretKey T entry.1.user) entry.1.message)
  /-- The selection of the digest of every signature is opened. -/
  opened_of_signed : ∀ H, Compatible T w.2.1 H → ∀ entry ∈ w.1.signed, ∀ sig,
    entry.2 = some sig → ∃ e ∈ w.1.opened, e.1 = entry.1.user ∧
      e.2.1.val = digestIndex H p F (tablePublicKey T entry.1.user) entry.1.message
        sig.randomizer ∧
      e.2.2 = digestSelection H p F (tablePublicKey T entry.1.user) entry.1.message
        sig.randomizer
  /-- Every opened selection is that of the digest of a signature. -/
  signed_of_opened : ∀ H, Compatible T w.2.1 H → ∀ e ∈ w.1.opened, ∃ entry ∈ w.1.signed,
    entry.1.user = e.1 ∧ ∃ sig, entry.2 = some sig ∧
      digestIndex H p F (tablePublicKey T e.1) entry.1.message sig.randomizer = e.2.1.val ∧
      digestSelection H p F (tablePublicKey T e.1) entry.1.message sig.randomizer = e.2.2

variable {hG : S.Guards hF Snd}

/-- A step that keeps the answers and the opened selections of the game, lets the log and the
revealed values grow, and keeps the simulator sound. -/
theorem EInv.of_step {g g' : GameState p F N} {z z' : SimState hp S N} (h : EInv hG T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened)
    (hinv : Inv (keyGraph hp S N) T (PubT hG T g.opened) z') (hknownT : KnownT T z'.2.known)
    (hrev : Revealed (keyGraph hp S N) T z'.1 z'.2.known)
    (hle : KnownLE z.2.known z'.2.known)
    (hlog : ∀ x y, z.1.log x = some y → z'.1.log x = some y) : EInv hG T (g', z') where
  inv := by
    change Inv _ T (PubT hG T g'.opened) z'
    rw [hopened]
    exact hinv
  knownT := hknownT
  revealed := hrev
  params := fun u => hle.isSome (h.params u)
  landed := fun e he => h.landed e (by
    change e ∈ g'.opened at he
    rwa [hopened] at he)
  searched := fun e he j c digit hfound k hk => hle.isSome (h.searched e (by
    change e ∈ g'.opened at he
    rwa [hopened] at he) j c digit hfound k hk)
  signed := fun H hH entry hentry => h.signed H (hH.mono hlog) entry (by
    change entry ∈ g'.signed at hentry
    rwa [hsigned] at hentry)
  opened_of_signed := fun H hH entry hentry sig hsig => by
    change entry ∈ g'.signed at hentry
    rw [hsigned] at hentry
    obtain ⟨e, he, h1⟩ := h.opened_of_signed H (hH.mono hlog) entry hentry sig hsig
    exact ⟨e, by change e ∈ g'.opened; rw [hopened]; exact he, h1⟩
  signed_of_opened := fun H hH e he => by
    change e ∈ g'.opened at he
    rw [hopened] at he
    obtain ⟨entry, hentry, h1⟩ := h.signed_of_opened H (hH.mono hlog) e he
    exact ⟨entry, by change entry ∈ g'.signed; rw [hsigned]; exact hentry, h1⟩

/-- A uniform sample keeps the invariant. -/
theorem EInv.sample {g g' : GameState p F N} {z : SimState hp S N} (h : EInv hG T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened) {n : ℕ}
    {w : Fin (n + 1) × SimState hp S N}
    (hw : w ∈ support ((sampleSim (keyGraph hp S N) T n).run z)) : EInv hG T (g', w.2) := by
  obtain ⟨hlog, hknown⟩ := known_of_mem_sampleSim hw
  refine h.of_step hsigned hopened (inv_of_mem_sampleSim h.inv hw) ?_ ?_ ?_ ?_
  · rw [hknown]
    exact h.knownT
  · rw [hknown, hlog]
    exact h.revealed
  · rw [hknown]
    exact KnownLE.refl _
  · rw [hlog]
    exact fun _ _ hxy => hxy

/-- A hash call keeps the invariant. -/
theorem EInv.hash (hT : (hypertree hp S).Good N T) {g g' : GameState p F N}
    {z : SimState hp S N} (h : EInv hG T (g, z)) (hsigned : g'.signed = g.signed)
    (hopened : g'.opened = g.opened) {x : Bytes} {w : HashOutput × SimState hp S N}
    (hw : w ∈ support ((hashSim (keyGraph hp S N) T x).run z)) : EInv hG T (g', w.2) := by
  have hinj : Function.Injective ((keyGraph hp S N).input T) := Layout.injective_build hT
  obtain ⟨hknownT, hle, hrev⟩ := known_of_mem_hashSim hinj h.knownT h.revealed hw
  exact h.of_step hsigned hopened
    (inv_of_mem_hashSim hinj (closed_pubT hG h.landed) h.inv hw) hknownT hrev hle
    (log_of_mem_hashSim hw).2

/-- Reveals of public values keep the invariant. -/
theorem EInv.reveals {g : GameState p F N} {z : SimState hp S N} (h : EInv hG T (g, z))
    {α : Type} {X : KeyProg hp S N α} {a : α} {cs : List ((hypertree hp S).Coord N)}
    (hx : RevealsT (keyGraph hp S N) T X a cs) (hcs : ∀ c ∈ cs, PubT hG T g.opened c) :
    EInv hG T (g, (z.1, revealAllT T cs z.2)) :=
  h.of_step rfl rfl (hx.inv hcs h.inv) (knownT_revealAllT h.knownT)
    (h.revealed.mono (knownLE_revealAllT T cs z.2)) (knownLE_revealAllT T cs z.2)
    fun _ _ hxy => hxy

/-! ## Programs with hash calls only -/

/-- A program with hash calls only, in the game under the simulator: it keeps the invariant, the
log grows, and it returns its value under every hash function that extends the log, under which
it hashes logged inputs only. -/
theorem EInv.trace (hT : (hypertree hp S).Good N T) {g : GameState p F N} {z : SimState hp S N}
    (h : EInv hG T (g, z)) {α : Type} {x : OracleComp OracleWorld α} {y : Det α}
    (hxy : Agrees x y) {r : α × SimState hp S N}
    (hr : r ∈ support ((simulateQ (gameSim hF T) (liftWorld x)).run z)) :
    EInv hG T (g, r.2) ∧ (∀ x' y', z.1.log x' = some y' → r.2.1.log x' = some y') ∧
      ∀ H : HashFun, (∀ x' y', r.2.1.log x' = some y' → H x' = y') →
        r.1 = eval H y ∧ ∀ input ∈ log H y, (r.2.1.log input).isSome = true := by
  rw [simulateQ_liftWorld] at hr
  obtain ⟨hI, hmono, hval⟩ := Agrees.trace hxy (fun t => gameSim hF T (.inl t))
    (fun z' : SimState hp S N => EInv hG T (g, z')) (fun z' => z'.1.log) (fun _ => True)
    (fun input s hs r hr => by
      have hr' : r ∈ support ((hashSim (keyGraph hp S N) T input).run s) := by
        rw [← gameSim_hash (hF := hF)]
        exact hr
      exact ⟨hs.hash hT rfl rfl hr', (log_of_mem_hashSim hr').2,
        fun _ => ⟨trivial, (log_of_mem_hashSim hr').1⟩⟩) h hr
  exact ⟨hI, hmono, (hval trivial).2⟩

/-! ## A signature -/

/-- The value of a signature, by its walk, its search, its digest and its tail. -/
theorem eval_sign_tail (H : HashFun) (sk : SecretKey) (message : Message) :
    eval H (sign p F sk message) =
      match eval H (grind p sk message (eval H (randomizerWalk sk message)).2 attemptLimit
          (eval H (randomizerWalk sk message)).1) with
      | none => none
      | some randomizer =>
        (eval H (signTail p F sk
          (MessageDigest.index p
            (eval H (MessageDigest.digest p F sk.publicKey message randomizer)))
          (MessageDigest.selection p F
            (eval H (MessageDigest.digest p F sk.publicKey message randomizer))))).map
          fun tail => ({ randomizer, opening := tail.1, layers := tail.2 } : Signature p F) := by
  rw [sign_eq_tail, eval_bind, eval_bind]
  cases eval H (grind p sk message (eval H (randomizerWalk sk message)).2 attemptLimit
      (eval H (randomizerWalk sk message)).1) with
  | none => simp
  | some randomizer => simp

/-- The game answers a new request: the invariant with the answer and what it opened. -/
theorem EInv.append {g : GameState p F N} {z z' : SimState hp S N} (h : EInv hG T (g, z))
    (request : SignRequest Message N)
    (found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection))
    (hinv : Inv (keyGraph hp S N) T
      (PubT hG T (g.opened ++ (found.map fun s => (request.user, s.2)).toList)) z')
    (hknownT : KnownT T z'.2.known) (hrev : Revealed (keyGraph hp S N) T z'.1 z'.2.known)
    (hle : KnownLE z.2.known z'.2.known)
    (hlog : ∀ x y, z.1.log x = some y → z'.1.log x = some y)
    (hsig : ∀ H, Compatible T z'.1 H →
      found.map Prod.fst = eval H (sign p F (tableSecretKey T request.user) request.message))
    (hfound : ∀ s, found = some s →
      Merkle.Landed p (Layout.param T request.user) s.2.1.val ∧
      (∀ (j : Fin p.layers) (c : Counter) (digit : Fin p.chains → ℕ),
        encSearch (encDigits (Layout.labs T request.user) (keyOn s.2.1.val s.2.1.isLt j))
          WotsC.counterLimit 0 = some (c, digit) →
        ∀ k ≤ c.toNat, (z'.2.known
          (encC request.user (keyOn s.2.1.val s.2.1.isLt j) (BitVec.ofNat 32 k))).isSome = true) ∧
      ∀ H, Compatible T z'.1 H →
        s.2.1.val = digestIndex H p F (tablePublicKey T request.user) request.message
          s.1.randomizer ∧
        s.2.2 = digestSelection H p F (tablePublicKey T request.user) request.message
          s.1.randomizer) :
    EInv hG T ({ g with
      signed := g.signed ++ [(request, found.map Prod.fst)],
      opened := g.opened ++ (found.map fun s => (request.user, s.2)).toList }, z') := by
  have hnew : ∀ e ∈ (found.map fun s => (request.user, s.2)).toList,
      ∃ s, found = some s ∧ e = (request.user, s.2) := by
    intro e he
    rw [Option.mem_toList, Option.map_eq_some_iff] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact ⟨s, hs, rfl⟩
  refine ⟨hinv, hknownT, hrev, fun u => hle.isSome (h.params u), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.landed e he
    · obtain ⟨s, hs, rfl⟩ := hnew e he
      exact (hfound s hs).1
  · intro e he j c digit hsearch k hk
    rcases List.mem_append.mp he with he | he
    · exact hle.isSome (h.searched e he j c digit hsearch k hk)
    · obtain ⟨s, hs, rfl⟩ := hnew e he
      exact (hfound s hs).2.1 j c digit hsearch k hk
  · intro H hH entry hentry
    rcases List.mem_append.mp hentry with hentry | hentry
    · exact h.signed H (hH.mono hlog) entry hentry
    · rw [List.mem_singleton] at hentry
      subst hentry
      exact hsig H hH
  · intro H hH entry hentry sig hsig'
    rcases List.mem_append.mp hentry with hentry | hentry
    · obtain ⟨e, he, h1⟩ := h.opened_of_signed H (hH.mono hlog) entry hentry sig hsig'
      exact ⟨e, List.mem_append_left _ he, h1⟩
    · rw [List.mem_singleton] at hentry
      subst hentry
      obtain ⟨s, hs, hs1⟩ := Option.map_eq_some_iff.mp hsig'
      obtain ⟨h1, h2⟩ := (hfound s hs).2.2 H hH
      refine ⟨(request.user, s.2), List.mem_append_right _ ?_, rfl, ?_, ?_⟩
      · rw [hs]
        simp
      · rw [← hs1]
        exact h1
      · rw [← hs1]
        exact h2
  · intro H hH e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨entry, hentry, h1⟩ := h.signed_of_opened H (hH.mono hlog) e he
      exact ⟨entry, List.mem_append_left _ hentry, h1⟩
    · obtain ⟨s, hs, rfl⟩ := hnew e he
      obtain ⟨h1, h2⟩ := (hfound s hs).2.2 H hH
      refine ⟨(request, found.map Prod.fst), List.mem_append_right _ (List.mem_singleton.mpr rfl),
        rfl, s.1, ?_, h1.symm, h2.symm⟩
      rw [hs]
      rfl

/-- **A signature of the game keeps the invariant**, with its answer and what it opened. -/
theorem EInv.signVia (hT : (hypertree hp S).Good N T) {g : GameState p F N}
    {z : SimState hp S N} (h : EInv hG T (g, z)) (request : SignRequest Message N)
    {r : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hr : r ∈ support ((simulateQ (gameSim hF T)
      (signVia hp (tablePublicKey T request.user) request.user request.message)).run z)) :
    EInv hG T ({ g with
      signed := g.signed ++ [(request, r.1.map Prod.fst)],
      opened := g.opened ++ (r.1.map fun s => (request.user, s.2)).toList }, r.2) := by
  unfold LeanSphincs.signVia at hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨r1, hr1, hr⟩ := hr
  -- the walk of the randomizers
  have hwalk : simulateQ (gameSim hF T) (askWalk request.user request.message) =
      simulateQ (tableSim (keyGraph hp S N) T) (revealWalk request.user request.message) :=
    simulateQ_spec_query _ _
  rw [hwalk, revealsT_revealWalk request.user request.message z, support_pure,
    Set.mem_singleton_iff] at hr1
  subst hr1
  have h1 := h.reveals (revealsT_revealWalk request.user request.message)
    (pub_walkCoords hG request.user request.message)
  dsimp only at hr
  -- the search for a randomizer
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨found, z2⟩, hr2, hr⟩ := hr
  obtain ⟨h2, hlog2, hval2⟩ := h1.trace hT (agrees_grind p _ _ _ _ _) hr2
  have hgrind : ∀ H, Compatible T z2.1 H → found = eval H (grind p
      (tableSecretKey T request.user) request.message
      (eval H (randomizerWalk (tableSecretKey T request.user) request.message)).2 attemptLimit
      (eval H (randomizerWalk (tableSecretKey T request.user) request.message)).1) := by
    intro H hH
    rw [(reads_randomizerWalk hH.1 request.user request.message).1]
    exact (hval2 H hH.2).1.trans (congrArg (eval H)
      (grind_ofPublic (tableSecretKey T request.user) _ _ _ _))
  cases found with
  | none =>
    dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    refine h2.append request none (by simpa using h2.inv) h2.knownT h2.revealed
      (KnownLE.refl _) (fun _ _ hxy => hxy) (fun H hH => ?_) (fun s hs => absurd hs (by simp))
    rw [eval_sign_tail, ← hgrind H hH]
    rfl
  | some randomizer =>
    dsimp only at hr
    -- the digest
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨digest, z3⟩, hr3, hr⟩ := hr
    obtain ⟨h3, hlog3, hval3⟩ := h2.trace hT (MessageDigest.agrees_digest p F _ _ _) hr3
    dsimp only at hr
    -- the tail
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r4, hr4, hr⟩ := hr
    have htail : simulateQ (gameSim hF T) (askTail request.user
        ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
        (MessageDigest.selection p F digest)) =
        simulateQ (tableSim (keyGraph hp S N) T) (revealTail hF request.user
          ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
          (MessageDigest.selection p F digest)) :=
      simulateQ_spec_query _ _
    rw [htail, revealsT_revealTail hF request.user _ _ z3, support_pure,
      Set.mem_singleton_iff] at hr4
    subst hr4
    dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    -- the index of the digest lands
    have hland : Merkle.Landed p (Layout.param T request.user) (MessageDigest.index p digest) := by
      have hext : ∀ x' y', z3.1.log x' = some y' → logFun z3.1.log x' = y' :=
        fun x' y' hxy => logFun_of_some hxy
      have hg := (hval2 (logFun z3.1.log) fun x' y' hxy => hext x' y' (hlog3 x' y' hxy)).1
      have hd : digest = eval (logFun z3.1.log) (MessageDigest.digest p F
          (tablePublicKey T request.user) request.message randomizer) :=
        (hval3 (logFun z3.1.log) hext).1
      have hl := eval_grind_some (H := logFun z3.1.log) (p := p)
        (SecretKey.ofPublic (tablePublicKey T request.user)) request.message _ _ _ hg.symm
      rw [hd, index_eval_digest (logFun z3.1.log) p F hp]
      exact hl
    have hdigest : ∀ H, Compatible T z3.1 H → digest = eval H (MessageDigest.digest p F
        (tablePublicKey T request.user) request.message randomizer) :=
      fun H hH => (hval3 H hH.2).1
    refine h3.append request _ ?_ (knownT_revealAllT h3.knownT)
      (h3.revealed.mono (knownLE_revealAllT T _ z3.2)) (knownLE_revealAllT T _ z3.2)
      (fun _ _ hxy => hxy) (fun H hH => ?_) (fun s hs => ?_)
    · -- the simulator stays sound
      refine RevealsT.inv (revealsT_revealTail hF request.user _ _)
        (pub_tailCoords hG hp fun hsome => ⟨hland, ?_⟩)
        (h3.inv.mono fun c hc => PubT.mono hG (fun e he => List.mem_append_left _ he) c hc)
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
      rw [ht]
      simp
    · -- the answer is the signature of the scheme
      have hd : eval H (MessageDigest.digest p F (tableSecretKey T request.user).publicKey
          request.message randomizer) = digest := (hdigest H hH).symm
      rw [eval_sign_tail, ← hgrind H ⟨hH.1, fun x y hxy => hH.2 x y (hlog3 x y hxy)⟩]
      dsimp only
      rw [hd, (reads_signTail hF hH.1 request.user
        ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
        (MessageDigest.selection p F digest)).1, Option.map_map]
      rfl
    · -- what it opened
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
      refine ⟨hland, fun j c digit hsearch k hk => ?_, fun H hH => ⟨?_, ?_⟩⟩
      · rw [tableTail_eq] at ht
        obtain ⟨found', hall, -⟩ := Option.map_eq_some_iff.mp ht
        have hc : (found' j).1 = c :=
          congrArg Prod.fst (Option.some.inj ((allSome_eq_some.mp hall j).symm.trans hsearch))
        have hmem := mem_tailCoords_enc hF T request.user
          ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
          (MessageDigest.selection p F digest) hall j (k := k) (by rw [hc]; exact hk)
        exact Option.isSome_iff_exists.mpr ⟨_, revealAllT_known_of_mem h3.knownT hmem⟩
      · exact congrArg (MessageDigest.index p) (hdigest H hH)
      · exact congrArg (MessageDigest.selection p F) (hdigest H hH)

/-! ## The queries of the adversary -/

/-- A uniform sample of the adversary keeps the invariant. -/
theorem EInv.worldSample (qH : ℕ) {g : GameState p F N} {z : SimState hp S N}
    (h : EInv hG T (g, z)) (n : ℕ) {out : Fin (n + 1) × GameState p F N × SimState hp S N}
    (hout : out ∈ support ((stack (worldHandler (p := p) (F := F) (N := N) qH)
      (gameSim hF T) (.inl n)).run (g, z))) : EInv hG T out.2 := by
  change out ∈ support ((fun r : (Fin (n + 1) × GameState p F N) × SimState hp S N =>
    (r.1.1, (r.1.2, r.2))) <$> (simulateQ (gameSim hF T)
      ((liftM ((GameSpec p F N).query (.inl (.inl n))) : OracleComp (GameSpec p F N) _) >>=
        fun a => pure (a, g))).run z) at hout
  rw [simulateQ_bind, simulateQ_spec_query, gameSim_sample, StateT.run_bind, map_bind,
    mem_support_bind_iff] at hout
  obtain ⟨w, hw, hout⟩ := hout
  rw [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  exact h.sample (g' := g) rfl rfl hw

/-- A hash call of the adversary or of the verification: it keeps the invariant, the log grows,
and unless the budget is exceeded its answer is logged. -/
theorem EInv.worldHash (hT : (hypertree hp S).Good N T) (qH : ℕ) {g : GameState p F N}
    {z : SimState hp S N} (h : EInv hG T (g, z)) (x : Bytes)
    {out : HashOutput × GameState p F N × SimState hp S N}
    (hout : out ∈ support ((stack (worldHandler (p := p) (F := F) (N := N) qH)
      (gameSim hF T) (.inr x)).run (g, z))) :
    EInv hG T out.2 ∧ (∀ x' y', z.1.log x' = some y' → out.2.2.1.log x' = some y') ∧
      (out.2.1.over = false → g.over = false ∧ out.2.2.1.log x = some out.1) := by
  change out ∈ support ((fun r : (HashOutput × GameState p F N) × SimState hp S N =>
    (r.1.1, (r.1.2, r.2))) <$> (simulateQ (gameSim hF T)
      (if g.hashes < qH then
        (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
          (liftM ((GameSpec p F N).query (.inl (.inr x))) :
            OracleComp (GameSpec p F N) HashOutput)
      else pure (default, { g with over := true }))).run z) at hout
  by_cases hlt : g.hashes < qH
  · rw [if_pos hlt, simulateQ_map, simulateQ_spec_query, gameSim_hash, StateT.run_map,
      Functor.map_map, support_map] at hout
    obtain ⟨w, hw, rfl⟩ := hout
    exact ⟨h.hash hT (g' := { g with hashes := g.hashes + 1 }) rfl rfl hw,
      (log_of_mem_hashSim hw).2, fun hover => ⟨hover, (log_of_mem_hashSim hw).1⟩⟩
  · rw [if_neg hlt, simulateQ_pure, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hout
    subst hout
    exact ⟨h.of_step (g' := { g with over := true }) rfl rfl h.inv h.knownT h.revealed
      (KnownLE.refl _) fun _ _ hxy => hxy, fun _ _ hxy => hxy,
      fun hover => absurd hover (by simp)⟩

/-- A signing request keeps the invariant. -/
theorem EInv.signStep (hT : (hypertree hp S).Good N T) (r : ℕ) {g : GameState p F N}
    {z : SimState hp S N} (h : EInv hG T (g, z)) (request : SignRequest Message N)
    {out : Option (Signature p F) × GameState p F N × SimState hp S N}
    (hout : out ∈ support ((stack (signHandler (F := F) hp r fun u => tablePublicKey T u)
      (gameSim hF T) request).run (g, z))) : EInv hG T out.2 := by
  change out ∈ support ((fun r : (Option (Signature p F) × GameState p F N) × SimState hp S N =>
    (r.1.1, (r.1.2, r.2))) <$> (simulateQ (gameSim hF T)
      (match g.answer request with
      | some answer => pure (answer, g)
      | none =>
        if g.requests request.user < r then
          (fun found => (found.map Prod.fst, { g with
              signed := g.signed ++ [(request, found.map Prod.fst)],
              opened := g.opened ++ (found.map fun s => (request.user, s.2)).toList })) <$>
            LeanSphincs.signVia hp (tablePublicKey T request.user) request.user request.message
        else pure (none, { g with over := true }))).run z) at hout
  cases hans : g.answer request with
  | some answer =>
    rw [hans] at hout
    dsimp only at hout
    rw [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact h
  | none =>
    rw [hans] at hout
    dsimp only at hout
    by_cases hlt : g.requests request.user < r
    · rw [if_pos hlt, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      exact h.signVia hT request hw
    · rw [if_neg hlt, simulateQ_pure, StateT.run_pure, map_pure, support_pure,
        Set.mem_singleton_iff] at hout
      subst hout
      exact h.of_step (g' := { g with over := true }) rfl rfl h.inv h.knownT h.revealed
        (KnownLE.refl _) fun _ _ hxy => hxy

/-- **Every query of the adversary keeps the invariant.** -/
theorem preservesInv_game (hT : (hypertree hp S).Good N T) (qH r : ℕ) :
    QueryImpl.PreservesInv
      (stack (worldHandler (p := p) (F := F) (N := N) qH +
        signHandler (F := F) hp r fun u => tablePublicKey T u) (gameSim hF T))
      (EInv hG T) := by
  rintro ((n | x) | request) ⟨g, z⟩ h out hout
  · exact h.worldSample qH n hout
  · exact (h.worldHash hT qH x hout).1
  · exact h.signStep hT r request hout

end Sphincs.LeanSphincs
