import Sphincs.Proof.Reduction.Labelled
import Sphincs.Proof.Completeness.Algorithms

/-!
# The keys of `N` users in a table

A table holds the seeds of `N` users and the labels of all their nodes. Under the hash function
that follows the table, the algorithms of a user return what the table says: the keys, the walk
of the randomizers of a message, and the tail of a signature, the part that depends on the index
and the selection only.

So when the hash oracle answers the input of every node by its label, these algorithms are
values of the table (`simulateQ_keygenFromSeed`, `simulateQ_randomizerWalk`,
`simulateQ_signTail`).
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim

/-! ## All the values -/

/-- The values, if every one is there. -/
def allSome : {size : ℕ} → {α : Fin size → Type} → ((i : Fin size) → Option (α i)) →
    Option ((i : Fin size) → α i)
  | 0, _, _ => some fun i => i.elim0
  | _ + 1, _, v =>
    match v 0, allSome fun i => v i.succ with
    | some first, some rest => some (Fin.cases first rest)
    | _, _ => none

theorem allSome_eq_some {size : ℕ} {α : Fin size → Type} {v : (i : Fin size) → Option (α i)}
    {w : (i : Fin size) → α i} : allSome v = some w ↔ ∀ i, v i = some (w i) := by
  induction size with
  | zero =>
    refine ⟨fun _ i => i.elim0, fun _ => ?_⟩
    rw [allSome]
    exact congrArg some (funext fun i => i.elim0)
  | succ size ih =>
    rw [allSome]
    constructor
    · intro h
      cases h0 : v 0 with
      | none => simp [h0] at h
      | some first =>
        cases hrest : allSome fun i => v i.succ with
        | none => simp [h0, hrest] at h
        | some rest =>
          simp only [h0, hrest, Option.some.injEq] at h
          subst h
          intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · exact h0
          · exact ih.mp hrest i
    · intro h
      have hrest : (allSome fun i : Fin size => v i.succ) = some fun i : Fin size => w i.succ :=
        ih.mpr fun i => h i.succ
      simp only [h 0, hrest]
      exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)

theorem allSome_some {size : ℕ} {α : Fin size → Type} (w : (i : Fin size) → α i) :
    (allSome fun i => some (w i)) = some w :=
  allSome_eq_some.mpr fun _ => rfl

theorem allSome_eq_none {size : ℕ} {α : Fin size → Type} {v : (i : Fin size) → Option (α i)}
    {i : Fin size} (h : v i = none) : allSome v = none := by
  cases hv : allSome v with
  | none => rfl
  | some w => rw [allSome_eq_some.mp hv i] at h; exact absurd h (by simp)

/-- Mapping every entry is mapping the whole. -/
theorem allSome_map {size : ℕ} {α β : Fin size → Type} (v : (i : Fin size) → Option (α i))
    (f : (i : Fin size) → α i → β i) :
    (allSome fun i => (v i).map (f i)) = (allSome v).map fun w i => f i (w i) := by
  cases hv : allSome v with
  | none =>
    cases hm : allSome fun i => (v i).map (f i) with
    | none => rfl
    | some w =>
      exfalso
      have h := allSome_eq_some.mp hm
      have hall : ∀ i, ∃ a, v i = some a := fun i => by
        have hi := h i
        cases hvi : v i with
        | none => rw [hvi] at hi; exact absurd hi (by simp)
        | some a => exact ⟨a, rfl⟩
      choose a ha using hall
      rw [allSome_eq_some.mpr ha] at hv
      exact absurd hv (by simp)
  | some w =>
    have h := allSome_eq_some.mp hv
    exact allSome_eq_some.mpr fun i => by rw [h i]; rfl

theorem Reads.sequenceOption {H : HashFun} {I : Set Bytes} {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → Det (Option (α i))} {v : (i : Fin size) → Option (α i)}
    (h : ∀ i, Reads H I (f i) (v i)) : Reads H I (sequenceOption f) (allSome v) := by
  induction size with
  | zero => exact Reads.pure _
  | succ size ih =>
    unfold LeanSphincs.sequenceOption
    refine Reads.bind (h 0) ?_
    rw [allSome]
    cases v 0 with
    | none => exact Reads.pure _
    | some first =>
      refine Reads.bind (ih fun i => h i.succ) ?_
      cases allSome fun i => v i.succ with
      | none => exact Reads.pure _
      | some rest => exact Reads.pure _

/-- A computation that reads labelled inputs only returns its value when the hash oracle answers
these inputs by their labels. -/
theorem Agrees.simulateQ_of_reads {α : Type} {x : OracleComp OracleWorld α} {y : Det α}
    (h : Agrees x y) {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl OracleWorld m)
    {H : HashFun} {I : Set Bytes} {v : α} (hr : Reads H I y v)
    (himpl : ∀ input ∈ I, impl (.inr input) = (Pure.pure (H input) : m HashOutput)) :
    simulateQ impl x = (Pure.pure v : m α) := by
  rw [h.simulateQ_eq_pure impl H fun input hinput => himpl input (hr.2 input hinput), hr.1]

/-! ## The tail of a signature -/

section Tail

variable (p : Params) (F : FewTime) {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The part of a signature that depends on the index and the selection only: the opening of
the selection and the signatures of the layers, if the signer finds them. -/
def signTail (sk : SecretKey) (index : ℕ) (selected : F.Selection) :
    m (Option (F.Opening × ((j : Fin p.layers) → LayerSignature p j))) := do
  let opening ← F.sign sk.publicKey.parameter sk.seed (treeAt p index 0) (leafAt p index 0)
    selected
  let layers ← sequenceOption fun j => signLayer p F sk index j
  return layers.map fun layers => (opening, layers)

/-- A signature: the walk of the randomizers, the search for one whose index lands, the digest,
and the tail. -/
theorem sign_eq_tail [LawfulMonad m] (sk : SecretKey) (message : Message) :
    sign p F sk message = (do
      let walk ← randomizerWalk sk message
      let some randomizer ← grind p sk message walk.2 attemptLimit walk.1 | return none
      let digest ← MessageDigest.digest p F sk.publicKey message randomizer
      let tail ← signTail p F sk (MessageDigest.index p digest)
        (MessageDigest.selection p F digest)
      return tail.map fun tail => ({ randomizer, opening := tail.1, layers := tail.2 } :
        Signature p F) : m (Option (Signature p F))) := by
  unfold sign signTail
  refine bind_congr fun walk => bind_congr fun found => ?_
  cases found with
  | none => rfl
  | some randomizer =>
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun digest => bind_congr fun opening => bind_congr fun layers => ?_
    cases layers <;> rfl

variable {F}

theorem agrees_signTail (hF : F.Agrees) (sk : SecretKey) (index : ℕ) (selected : F.Selection) :
    Agrees (signTail p F sk index selected) (signTail p F sk index selected) := by
  unfold signTail
  agrees [hF.sign, agrees_signLayer p hF]

end Tail

/-! ## The hash function that follows a table -/

section Follow

variable {L : Layout} {N : ℕ}

open scoped Classical in
/-- The hash function that follows a table: it answers the input of every node by its label. -/
noncomputable def Layout.follow (L : Layout) (N : ℕ) (T : L.Table N) : HashFun :=
  fun x => if h : ∃ b, L.build N T b = x then Layout.lab T h.choose else default

theorem Layout.follow_build {T : L.Table N} (hT : L.Good N T) (b : L.Node N) :
    L.follow N T (L.build N T b) = Layout.lab T b := by
  have h : ∃ b', L.build N T b' = L.build N T b := ⟨b, rfl⟩
  unfold Layout.follow
  rw [dif_pos h, Layout.injective_build hT h.choose_spec]

/-- A hash function follows a table: it answers the input of every node by its label. -/
def Layout.Follows (L : Layout) (N : ℕ) (H : HashFun) (T : L.Table N) : Prop :=
  ∀ b, H (L.build N T b) = Layout.lab T b

theorem Layout.follows_follow {T : L.Table N} (hT : L.Good N T) :
    L.Follows N (L.follow N T) T :=
  fun b => Layout.follow_build hT b

end Follow

/-! ## What the table says -/

section Table

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

/-- The public key of a user. -/
noncomputable def tablePublicKey (T : (hypertree hp S).Table N) (u : Fin N) : PublicKey where
  parameter := Layout.param T u
  root := (spineAtom p (Layout.param T u) (p.topHeight - p.keptTopHeight) :
    Atom (Ix p S)).value (Layout.labs T u)

/-- The secret key of a user. -/
noncomputable def tableSecretKey (T : (hypertree hp S).Table N) (u : Fin N) : SecretKey where
  seed := Layout.seed T u
  prf := Layout.prf T u
  publicKey := tablePublicKey T u

/-- The root of a key is a half of a label of a node that is not an encoding. -/
theorem spineAtom_eq_half (hp : p.Valid) (P : Digest) :
    ∃ j h, (spineAtom p P (p.topHeight - p.keptTopHeight) : Atom (Ix p S)) = .half j h ∧
      isEnc p S j = false := by
  rcases hs : p.topHeight - p.keptTopHeight with _ | s
  · have hlayers := hp.layers_pos
    have htop : p.layers - 1 + 1 = p.layers := by omega
    refine nodeAtom_eq_half (S := S) (by omega) (by rw [treeBits_top hp htop]; norm_num)
      (le_of_eq (Params.nodeHeight_top htop).symm) ?_
    rw [layerHeight_top htop]
    exact keptPosition_lt_pow hp P
  · have h : s < p.topHeight - p.keptTopHeight := by omega
    exact ⟨.inl (.spine ⟨s, h⟩), 0, by simp only [spineAtom, dif_pos h], rfl⟩

/-- **Under a good table the users have different public keys**: two users with the same
parameter differ in the half of a label that is their root. -/
theorem injective_tablePublicKey {T : (hypertree hp S).Table N}
    (hT : (hypertree hp S).Good N T) : Function.Injective fun u => tablePublicKey T u := by
  intro u v h
  by_contra huv
  have hP : Layout.param T u = Layout.param T v := congrArg PublicKey.parameter h
  have hroot : (spineAtom p (Layout.param T u) (p.topHeight - p.keptTopHeight) :
      Atom (Ix p S)).value (Layout.labs T u) =
      (spineAtom p (Layout.param T v) (p.topHeight - p.keptTopHeight) :
        Atom (Ix p S)).value (Layout.labs T v) := congrArg PublicKey.root h
  obtain ⟨j, h', hj, hne⟩ := spineAtom_eq_half (S := S) hp (Layout.param T u)
  rw [← hP, hj] at hroot
  simp only [Atom.value, Layout.labs, Layout.halfAt_lab] at hroot
  exact (hT.2 u v huv hP).2 (j, h') (mem_sepSet hne) hroot

/-- The start and the step of the walk of the randomizers of a message. -/
noncomputable def tableWalk (T : (hypertree hp S).Table N) (u : Fin N) (message : Message) : Digest × Digest :=
  (Layout.halfOf T (Layout.randNode u message) 0,
    Layout.halfOf T (Layout.randNode u message) 1 ||| 1)

/-- The tail of the signature of a user at an index. -/
noncomputable def tableTail (hF : S.Describes F) (T : (hypertree hp S).Table N) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    Option (F.Opening × ((j : Fin p.layers) → LayerSignature p j)) :=
  (allSome fun j => layerSignature (Layout.labs T u) index.val index.isLt j).map fun layers =>
    (hF.opening (Layout.labs T u ∘ Sum.inr) ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
      ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected, layers)

variable {T : (hypertree hp S).Table N} {H : HashFun}

/-- A hash function that follows a table answers the nodes of every user by their labels. -/
theorem keyLabelled_of_follows (hH : (hypertree hp S).Follows N H T) (u : Fin N) :
    KeyLabelled (S := S) H (Layout.param T u) (Layout.seed T u) (Layout.labs T u) :=
  fun i => hH (Layout.twNode u i)

theorem nodeInputs_subset (T : (hypertree hp S).Table N) (u : Fin N) :
    nodeInputs (S := S) (Layout.param T u) (Layout.seed T u) (Layout.labs T u) ⊆
      Set.range ((hypertree hp S).build N T) := by
  rintro x ⟨i, rfl⟩
  exact ⟨Layout.twNode u i, rfl⟩

/-- Key generation from the seed of a user. -/
theorem reads_keygenFromSeed (hH : (hypertree hp S).Follows N H T) (u : Fin N) :
    Reads H (Set.range ((hypertree hp S).build N T))
      (keygenFromSeed p (Layout.seed T u)) (tablePublicKey T u, tableSecretKey T u) := by
  have h0 : H (Hashing.seedInput (Layout.seed T u) 0) =
      Layout.lab T (Layout.paramNode u) := hH (Layout.paramNode u)
  have h1 : H (Hashing.seedInput (Layout.seed T u) 1) =
      Layout.lab T (Layout.prfNode u) := hH (Layout.prfNode u)
  unfold keygenFromSeed
  refine Reads.bind (Reads.hash ⟨Layout.paramNode u, rfl⟩) ?_
  refine Reads.bind (Reads.hash ⟨Layout.prfNode u, rfl⟩) ?_
  rw [h0, h1, Layout.firstHalf_lab]
  exact Reads.bind ((reads_topRoot hp (keyLabelled_of_follows hH u)).mono (nodeInputs_subset T u))
    (Reads.pure _)

/-- The walk of the randomizers of a message. -/
theorem reads_randomizerWalk (hH : (hypertree hp S).Follows N H T) (u : Fin N)
    (message : Message) :
    Reads H (Set.range ((hypertree hp S).build N T))
      (randomizerWalk (tableSecretKey T u) message) (tableWalk T u message) := by
  have h : H (Hashing.randomizerInput (Layout.prf T u) (Layout.param T u) message) =
        Layout.lab T (Layout.randNode u message) := hH (Layout.randNode u message)
  unfold randomizerWalk
  refine Reads.bind (Reads.hash ⟨Layout.randNode u message, rfl⟩) ?_
  change Reads _ _ (Pure.pure (firstHalf (H
    (Hashing.randomizerInput (Layout.prf T u) (Layout.param T u) message)),
    secondHalf (H
      (Hashing.randomizerInput (Layout.prf T u) (Layout.param T u) message)) ||| 1)) _
  rw [h, Layout.firstHalf_lab, Layout.secondHalf_lab]
  exact Reads.pure _

/-- The tail of a signature. -/
theorem reads_signTail (hF : S.Describes F) (hH : (hypertree hp S).Follows N H T) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    Reads H (Set.range ((hypertree hp S).build N T))
      (signTail p F (tableSecretKey T u) index.val selected)
      (tableTail hF T u index selected) := by
  have hH := keyLabelled_of_follows hH u
  unfold signTail
  refine Reads.bind (((hF.reads_sign _ _ _ _ hH.inr ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
    ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected).mono
      (range_inr_subset _ _ _)).mono (nodeInputs_subset T u)) ?_
  exact Reads.bind (Reads.sequenceOption fun j =>
    (reads_signLayer hp hF hH (tableSecretKey T u) rfl rfl index.isLt j).mono
      (nodeInputs_subset T u)) (Reads.pure _)

/-! ## Under an oracle that answers the nodes by their labels -/

variable {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl OracleWorld m)

theorem simulateQ_keygenFromSeed (hT : (hypertree hp S).Good N T)
    (himpl : ∀ b, impl (.inr ((hypertree hp S).build N T b)) =
      (Pure.pure (Layout.lab T b) : m HashOutput))
    (u : Fin N) :
    simulateQ impl (keygenFromSeed p (Layout.seed T u)) =
      Pure.pure (tablePublicKey T u, tableSecretKey T u) :=
  (agrees_keygenFromSeed p _).simulateQ_of_reads impl
    (reads_keygenFromSeed (Layout.follows_follow hT) u) (by
    rintro x ⟨b, rfl⟩
    rw [himpl, Layout.follow_build hT])

theorem simulateQ_randomizerWalk (hT : (hypertree hp S).Good N T)
    (himpl : ∀ b, impl (.inr ((hypertree hp S).build N T b)) =
      (Pure.pure (Layout.lab T b) : m HashOutput))
    (u : Fin N) (message : Message) :
    simulateQ impl (randomizerWalk (tableSecretKey T u) message) =
      Pure.pure (tableWalk T u message) :=
  (agrees_randomizerWalk _ _).simulateQ_of_reads impl
    (reads_randomizerWalk (Layout.follows_follow hT) u message) (by
    rintro x ⟨b, rfl⟩
    rw [himpl, Layout.follow_build hT])

theorem simulateQ_signTail (hA : F.Agrees) (hF : S.Describes F)
    (hT : (hypertree hp S).Good N T)
    (himpl : ∀ b, impl (.inr ((hypertree hp S).build N T b)) =
      (Pure.pure (Layout.lab T b) : m HashOutput))
    (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    simulateQ impl (signTail p F (tableSecretKey T u) index.val selected) =
      Pure.pure (tableTail hF T u index selected) :=
  (agrees_signTail p hA _ _ _).simulateQ_of_reads impl
    (reads_signTail hF (Layout.follows_follow hT) u index selected) (by
    rintro x ⟨b, rfl⟩
    rw [himpl, Layout.follow_build hT])

end Table

end Sphincs.LeanSphincs
