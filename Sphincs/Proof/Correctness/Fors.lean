import Sphincs.Proof.Correctness.Path
import Sphincs.Scheme.LeanSphincs.Fors

/-!
# FORS under one hash function

The opening of a leaf reaches the root of its tree, so a signature reaches the key of its
instance.
-/

namespace Sphincs.LeanSphincs.Fors

variable (H : HashFun) (k a : ℕ)

theorem eval_node_zero (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ) :
    eval H (node a parameter seed tree leaf κ 0 j) =
      eval H (leafHash a parameter tree leaf κ j
        (half j (eval H (secretPair a parameter seed tree leaf κ (j / 2))))) := by
  rw [node, eval_bind]

/-- Every node above the leaves is the hash of its two children. -/
theorem eval_node_succ (parameter : Digest) (seed : Seed) (tree leaf κ z j : ℕ) :
    eval H (node a parameter seed tree leaf κ (z + 1) j) =
      eval H (nodeHash a parameter tree leaf κ (z + 1) j
        (eval H (node a parameter seed tree leaf κ z (2 * j)))
        (eval H (node a parameter seed tree leaf κ z (2 * j + 1)))) := by
  cases z with
  | zero =>
    have h0 : 2 * j / 2 = j := by omega
    have h1 : (2 * j + 1) / 2 = j := by omega
    have hfirst : ∀ output : HashOutput, half (2 * j) output = firstHalf output :=
      fun output => by rw [half, if_pos (by omega)]
    have hsecond : ∀ output : HashOutput, half (2 * j + 1) output = secondHalf output :=
      fun output => by rw [half, if_neg (by omega)]
    rw [eval_node_zero, eval_node_zero, h0, h1, hfirst, hsecond, node]
    simp only [eval_bind]
  | succ z =>
    rw [node]
    simp only [eval_bind]

theorem sibling_div_two (j : ℕ) : Nat.xor j 1 / 2 = j / 2 := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [sibling_of_even h]; omega
  · rw [sibling_of_odd h]; omega

theorem eval_openTree_secret (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ) :
    (eval H (openTree a parameter seed tree leaf κ j)).secret =
      half j (eval H (secretPair a parameter seed tree leaf κ (j / 2))) := by
  rw [openTree]
  simp only [eval_bind, eval_pure]

/-- The path of an opening holds the siblings of the leaf and of its ancestors. -/
theorem eval_openTree_path (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ) (z : Fin a) :
    (eval H (openTree a parameter seed tree leaf κ j)).path z =
      eval H (node a parameter seed tree leaf κ z.val (Nat.xor (j / 2 ^ z.val) 1)) := by
  rw [openTree]
  simp only [eval_bind, eval_pure, eval_sequenceFin]
  by_cases hz : z.val = 0
  · rw [eval_ite, if_pos hz, eval_pure, hz, pow_zero, Nat.div_one, eval_node_zero,
      sibling_div_two]
  · rw [eval_ite, if_neg hz]

theorem eval_rootFromOpening (parameter : Digest) (tree leaf κ j : ℕ) (opening : TreeOpening a) :
    eval H (rootFromOpening a parameter tree leaf κ j opening) =
      (List.finRange a).foldl (fun value z =>
        if j / 2 ^ z.val % 2 = 0 then
          eval H (nodeHash a parameter tree leaf κ (z.val + 1) (j / 2 ^ (z.val + 1)) value
            (opening.path z))
        else
          eval H (nodeHash a parameter tree leaf κ (z.val + 1) (j / 2 ^ (z.val + 1))
            (opening.path z) value))
        (eval H (leafHash a parameter tree leaf κ j opening.secret)) := by
  rw [rootFromOpening, eval_bind, eval_foldlM]
  simp only [eval_ite]

/-- **The opening of a leaf reaches the root of its tree.** -/
theorem eval_rootFromOpening_openTree (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ)
    (hj : j < 2 ^ a) :
    eval H (rootFromOpening a parameter tree leaf κ j
        (eval H (openTree a parameter seed tree leaf κ j))) =
      eval H (node a parameter seed tree leaf κ a 0) := by
  rw [eval_rootFromOpening, eval_openTree_secret, ← eval_node_zero,
    foldl_path (fun z i => eval H (node a parameter seed tree leaf κ z i))
      (fun z i left right => eval H (nodeHash a parameter tree leaf κ z i left right)) j a _
      (fun z _ => eval_node_succ H a parameter seed tree leaf κ z _)
      (fun z => eval_openTree_path H a parameter seed tree leaf κ j z),
    Nat.div_eq_of_lt hj]

/-- **A FORS signature reaches the key of its instance.** -/
theorem eval_publicKeyFromSignature_sign (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (selected : Fin k → Fin (2 ^ a)) :
    eval H (publicKeyFromSignature k a parameter tree leaf selected
        (eval H (sign k a parameter seed tree leaf selected))) =
      eval H (publicKey k a parameter seed tree leaf) := by
  rw [publicKeyFromSignature, publicKey, sign]
  simp only [eval_bind, eval_sequenceFin]
  exact congrArg (fun roots => eval H (rootsHash k parameter tree leaf roots))
    (funext fun κ => eval_rootFromOpening_openTree H a parameter seed tree leaf κ.val
      (selected κ).val (selected κ).isLt)

end Sphincs.LeanSphincs.Fors
