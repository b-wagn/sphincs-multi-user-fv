import Sphincs.Proof.Correctness.Fors
import Sphincs.Proof.Soundness.Fold
import Sphincs.Proof.Soundness.FewTime
import Sphincs.Proof.Cover.Covered

/-!
# A FORS signature that reaches the key of its instance

An opening that reaches the root of a tree is the secret of its leaf and the siblings, or it
hashed a collision with a leaf or a node of the tree. So a signature that reaches the key of an
instance is the signature of the signer, or it hashed a collision; and the signature of the
signer hashes the secret of every leaf it opens.
-/

namespace Sphincs.LeanSphincs.Fors

variable (H : HashFun) (k a : ℕ)

/-- The address of node `j` at height `z` of tree `κ`. -/
def nodeAddress (tree leaf κ z j : ℕ) : Address :=
  { instanceAddress tree leaf .forsTree with
    chainOrHeight := z, hashOrIndex := nodeNumber a κ z j }

/-- The secret of leaf `j` of tree `κ`. -/
def secret (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ) : Digest :=
  half j (eval H (secretPair a parameter seed tree leaf κ (j / 2)))

/-- The input of a leaf: its secret. -/
def leafInput (parameter : Digest) (tree leaf κ j : ℕ) (secret : Digest) : Bytes :=
  Hashing.tweakableInput parameter (nodeAddress a tree leaf κ 0 j) (bytes 16 secret)

/-- The input of the key of an instance: its roots. -/
def rootsInput (parameter : Digest) (tree leaf : ℕ) (roots : Fin k → Digest) : Bytes :=
  Hashing.tweakableInput parameter (instanceAddress tree leaf .forsRoots)
    (List.ofFn fun κ => bytes 16 (roots κ)).flatten

theorem eval_nodeHash (parameter : Digest) (tree leaf κ z j : ℕ) (left right : Digest) :
    eval H (nodeHash a parameter tree leaf κ z j left right) =
      hashStep H parameter (nodeAddress a tree leaf κ) z j left right := by
  rw [nodeHash, eval_tweakable]
  rfl

theorem eval_leafHash (parameter : Digest) (tree leaf κ j : ℕ) (secret : Digest) :
    eval H (leafHash a parameter tree leaf κ j secret) =
      firstHalf (H (leafInput a parameter tree leaf κ j secret)) := by
  rw [leafHash, eval_tweakable]
  rfl

theorem log_leafHash (parameter : Digest) (tree leaf κ j : ℕ) (secret : Digest) :
    log H (leafHash a parameter tree leaf κ j secret) =
      [leafInput a parameter tree leaf κ j secret] := by
  rw [leafHash, log_tweakable]
  rfl

theorem eval_rootsHash (parameter : Digest) (tree leaf : ℕ) (roots : Fin k → Digest) :
    eval H (rootsHash k parameter tree leaf roots) =
      firstHalf (H (rootsInput k parameter tree leaf roots)) := by
  rw [rootsHash, eval_tweakable]
  rfl

theorem log_rootsHash (parameter : Digest) (tree leaf : ℕ) (roots : Fin k → Digest) :
    log H (rootsHash k parameter tree leaf roots) = [rootsInput k parameter tree leaf roots] := by
  rw [rootsHash, log_tweakable]
  rfl

/-! ## One tree -/

theorem eval_rootFromOpening_climb (parameter : Digest) (tree leaf κ j : ℕ)
    (opening : TreeOpening a) :
    eval H (rootFromOpening a parameter tree leaf κ j opening) =
      climb (hashStep H parameter (nodeAddress a tree leaf κ)) j (extendPath opening.path)
        (firstHalf (H (leafInput a parameter tree leaf κ j opening.secret))) a := by
  rw [rootFromOpening, eval_bind, eval_leafHash]
  refine eval_foldlM_climb H _ j opening.path _ ?_ _
  intro value z
  rw [eval_ite, eval_nodeHash, eval_nodeHash]

/-- The verifier of an opening hashes the leaf and one input per height. -/
theorem log_rootFromOpening (parameter : Digest) (tree leaf κ j : ℕ) (opening : TreeOpening a) :
    log H (rootFromOpening a parameter tree leaf κ j opening) =
      leafInput a parameter tree leaf κ j opening.secret ::
        (List.range a).map fun z => climbInput parameter (nodeAddress a tree leaf κ) j z
          (climb (hashStep H parameter (nodeAddress a tree leaf κ)) j (extendPath opening.path)
            (firstHalf (H (leafInput a parameter tree leaf κ j opening.secret))) z)
          (extendPath opening.path z) := by
  have key := log_foldlM_climb H (hashStep H parameter (nodeAddress a tree leaf κ)) j
    (fun z value sibling => climbInput parameter (nodeAddress a tree leaf κ) j z value sibling)
    opening.path
    (fun value z =>
      if j / 2 ^ z.val % 2 = 0 then
        nodeHash a parameter tree leaf κ (z.val + 1) (j / 2 ^ (z.val + 1)) value (opening.path z)
      else
        nodeHash a parameter tree leaf κ (z.val + 1) (j / 2 ^ (z.val + 1)) (opening.path z) value)
    (fun value z => by rw [eval_ite, eval_nodeHash, eval_nodeHash])
    (fun value z => by
      show log H (if _ then _ else _) = [climbInput _ _ _ _ _ _]
      rw [log_ite]
      unfold climbInput
      split <;> (rw [nodeHash, log_tweakable]; rfl))
  rw [rootFromOpening, log_bind, log_leafHash, eval_leafHash, List.singleton_append]
  exact congrArg _ (key _)

/-- **An opening that reaches the root of a tree** is the opening of the signer, and it hashed
the secret of the leaf; or it hashed a collision with the leaf or with a node of the tree. -/
theorem rootFromOpening_sound (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ)
    (hj : j < 2 ^ a) (opening : TreeOpening a) {inputs : List Bytes}
    (hinputs : log H (rootFromOpening a parameter tree leaf κ j opening) ⊆ inputs)
    (h : eval H (rootFromOpening a parameter tree leaf κ j opening) =
      eval H (node a parameter seed tree leaf κ a 0)) :
    (opening = eval H (openTree a parameter seed tree leaf κ j) ∧
        leafInput a parameter tree leaf κ j (secret H a parameter seed tree leaf κ j) ∈ inputs) ∨
      (∃ forged, Collision H parameter inputs (nodeAddress a tree leaf κ 0 j) (bytes 16 forged)
        (bytes 16 (secret H a parameter seed tree leaf κ j))) ∨
      ∃ z index left right, z < a ∧ index < 2 ^ (a - (z + 1)) ∧
        Collision H parameter inputs (nodeAddress a tree leaf κ (z + 1) index)
          (bytes 16 left ++ bytes 16 right)
          (bytes 16 (eval H (node a parameter seed tree leaf κ z (2 * index))) ++
            bytes 16 (eval H (node a parameter seed tree leaf κ z (2 * index + 1)))) := by
  have hlog := log_rootFromOpening H a parameter tree leaf κ j opening
  have hleafmem : leafInput a parameter tree leaf κ j opening.secret ∈ inputs :=
    hinputs (by rw [hlog]; exact List.mem_cons_self)
  rw [eval_rootFromOpening_climb] at h
  rcases climb_hashStep_sound H parameter (nodeAddress a tree leaf κ) j (extendPath opening.path)
      _ (fun z i => eval H (node a parameter seed tree leaf κ z i)) a
      (fun z _ => by rw [eval_node_succ, eval_nodeHash])
      (fun z hz => hinputs (by
        rw [hlog]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩)))
      (by rw [h, Nat.div_eq_of_lt hj]) with ⟨hvalue, hpath⟩ | ⟨z, left, right, hz, hc⟩
  · rw [eval_node_zero, eval_leafHash] at hvalue
    by_cases hs : opening.secret = secret H a parameter seed tree leaf κ j
    · refine Or.inl ⟨?_, hs ▸ hleafmem⟩
      have hsec := eval_openTree_secret H a parameter seed tree leaf κ j
      have hpth : (eval H (openTree a parameter seed tree leaf κ j)).path = opening.path :=
        funext fun z => by
          rw [eval_openTree_path, ← extendPath_val opening.path z]
          exact (hpath z.val z.isLt).symm
      generalize eval H (openTree a parameter seed tree leaf κ j) = honest at hsec hpth ⊢
      cases opening
      cases honest
      simp only [TreeOpening.mk.injEq]
      exact ⟨hs.trans hsec.symm, hpth.symm⟩
    · exact Or.inr (Or.inl ⟨opening.secret, fun hb => hs (bytes_injective 16 hb), hleafmem,
        hvalue, by rw [length_bytes, length_bytes]⟩)
  · exact Or.inr (Or.inr ⟨z, _, left, right, hz, div_two_pow_lt hj hz, hc⟩)

/-! ## The key of an instance -/

/-- What the key of an instance hashes: the secrets of its leaves, the children of its nodes,
and its roots. -/
inductive Hashed (parameter : Digest) (seed : Seed) (tree leaf : ℕ) : Address → Bytes → Prop
  | leaf (κ j : ℕ) (hκ : κ < k) (hj : j < 2 ^ a) :
    Hashed parameter seed tree leaf (nodeAddress a tree leaf κ 0 j)
      (bytes 16 (secret H a parameter seed tree leaf κ j))
  | node (κ z index : ℕ) (hκ : κ < k) (hz : z < a) (hindex : index < 2 ^ (a - (z + 1))) :
    Hashed parameter seed tree leaf (nodeAddress a tree leaf κ (z + 1) index)
      (bytes 16 (eval H (node a parameter seed tree leaf κ z (2 * index))) ++
        bytes 16 (eval H (node a parameter seed tree leaf κ z (2 * index + 1))))
  | roots :
    Hashed parameter seed tree leaf (instanceAddress tree leaf .forsRoots)
      (List.ofFn fun κ : Fin k =>
        bytes 16 (eval H (node a parameter seed tree leaf κ.val a 0))).flatten

/-- The secrets of the leaves that no opened selection opens. -/
inductive Hidden (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (opened : List (Fin k → Fin (2 ^ a))) : Address → Bytes → Prop
  | leaf (κ : Fin k) (j : Fin (2 ^ a)) (h : ∀ s ∈ opened, s κ ≠ j) :
    Hidden parameter seed tree leaf opened (nodeAddress a tree leaf κ.val 0 j.val)
      (bytes 16 (secret H a parameter seed tree leaf κ.val j.val))

theorem mem_log_publicKeyFromSignature (parameter : Digest) (tree leaf : ℕ)
    (selected : Fin k → Fin (2 ^ a)) (signature : Fin k → TreeOpening a) (x : Bytes) :
    x ∈ log H (publicKeyFromSignature k a parameter tree leaf selected signature) ↔
      (∃ κ : Fin k, x ∈ log H (rootFromOpening a parameter tree leaf κ.val (selected κ).val
        (signature κ))) ∨
      x = rootsInput k parameter tree leaf fun κ =>
        eval H (rootFromOpening a parameter tree leaf κ.val (selected κ).val (signature κ)) := by
  rw [publicKeyFromSignature, log_bind, eval_sequenceFin, log_rootsHash]
  simp only [List.mem_append, mem_log_sequenceFin, List.mem_singleton]

/-- **A signature that reaches the key of its instance** hashed a collision with the instance,
or it is the signature of the signer and it hashed the secret of every leaf it opens. -/
theorem publicKeyFromSignature_sound (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (selected : Fin k → Fin (2 ^ a)) (signature : Fin k → TreeOpening a) {inputs : List Bytes}
    (hinputs : log H (publicKeyFromSignature k a parameter tree leaf selected signature) ⊆ inputs)
    (h : eval H (publicKeyFromSignature k a parameter tree leaf selected signature) =
      eval H (publicKey k a parameter seed tree leaf)) :
    (∃ address forged honest, Collision H parameter inputs address forged honest ∧
      Hashed H k a parameter seed tree leaf address honest) ∨
    (signature = eval H (sign k a parameter seed tree leaf selected) ∧
      ∀ κ : Fin k, leafInput a parameter tree leaf κ.val (selected κ).val
        (secret H a parameter seed tree leaf κ.val (selected κ).val) ∈ inputs) := by
  have hmem := fun x => (mem_log_publicKeyFromSignature H k a parameter tree leaf selected
    signature x).mpr
  rw [publicKeyFromSignature, publicKey] at h
  simp only [eval_bind, eval_sequenceFin, eval_rootsHash] at h
  by_cases hroots : (fun κ : Fin k => eval H (rootFromOpening a parameter tree leaf κ.val
      (selected κ).val (signature κ))) = fun κ => eval H (node a parameter seed tree leaf κ.val a 0)
  · have htree := fun κ : Fin k => rootFromOpening_sound H a parameter seed tree leaf κ.val
      (selected κ).val (selected κ).isLt (signature κ)
      (fun x hx => hinputs (hmem x (Or.inl ⟨κ, hx⟩))) (congrFun hroots κ)
    by_cases hall : ∀ κ : Fin k,
        signature κ = eval H (openTree a parameter seed tree leaf κ.val (selected κ).val) ∧
        leafInput a parameter tree leaf κ.val (selected κ).val
          (secret H a parameter seed tree leaf κ.val (selected κ).val) ∈ inputs
    · refine Or.inr ⟨?_, fun κ => (hall κ).2⟩
      rw [sign, eval_sequenceFin]
      exact funext fun κ => (hall κ).1
    · push Not at hall
      obtain ⟨κ, hκ⟩ := hall
      rcases htree κ with hcanon | ⟨forged, hc⟩ | ⟨z, index, left, right, hz, hindex, hc⟩
      · exact absurd hcanon.2 (hκ hcanon.1)
      · exact Or.inl ⟨_, _, _, hc, Hashed.leaf κ.val (selected κ).val κ.isLt (selected κ).isLt⟩
      · exact Or.inl ⟨_, _, _, hc, Hashed.node κ.val z index κ.isLt hz hindex⟩
  · exact Or.inl ⟨_, _, _, ⟨fun hflat => hroots (flatten_bytes_injective 16 _ _ hflat),
      hinputs (hmem _ (Or.inr rfl)), h,
      by rw [length_flatten_bytes, length_flatten_bytes]⟩, Hashed.roots⟩

end Sphincs.LeanSphincs.Fors

namespace Sphincs.LeanSphincs

/-- **FORS is sound**: a selection that the opened ones do not cover opens the secret of a leaf
that none of them opens. -/
def forsSound (k a : ℕ) : (fors k a).Sound where
  Hashed := fun H parameter seed tree leaf => Fors.Hashed H k a parameter seed tree leaf
  Hidden := fun H parameter seed tree leaf opened =>
    Fors.Hidden H k a parameter seed tree leaf opened
  Covers := Fors.Covers
  sound := by
    intro H parameter seed tree leaf selected opening opened inputs hinputs h
    have hlog : log H (Fors.publicKeyFromSignature k a parameter tree leaf selected opening) ⊆
        inputs := by
      intro x hx
      refine hinputs ?_
      simp only [fors, log_bind, log_pure, List.append_nil]
      exact hx
    have heval : eval H (Fors.publicKeyFromSignature k a parameter tree leaf selected opening) =
        eval H (Fors.publicKey k a parameter seed tree leaf) := by
      simp only [fors, eval_bind, eval_pure] at h
      exact bytes_injective 16 h
    rcases Fors.publicKeyFromSignature_sound H k a parameter seed tree leaf selected opening
        hlog heval with hhit | ⟨hsig, hleaves⟩
    · exact Or.inl hhit
    · refine Or.inr ⟨hsig, ?_⟩
      by_cases hcov : Fors.Covers opened selected
      · exact Or.inl hcov
      · unfold Fors.Covers at hcov
        push Not at hcov
        obtain ⟨κ, hκ⟩ := hcov
        exact Or.inr ⟨_, _, Fors.Hidden.leaf κ (selected κ) hκ, hleaves κ⟩

end Sphincs.LeanSphincs
