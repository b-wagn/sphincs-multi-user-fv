import Sphincs.Proof.Correctness.Path
import Sphincs.Proof.Correctness.WotsC
import Sphincs.Scheme.LeanSphincs.Forest
import Mathlib.Tactic.IntervalCases

/-!
# The forest of WOTS keys under one hash function

An opening walks the chains of a child to their tops, hashes them into its leaf and climbs to the
two nodes of level 2 of its subtree; the two subtrees give the super-child, which climbs to the
two nodes of level 3 of its tree. So a signature reaches the key of its instance.

The lemmas `…_of` hold for every opening with the honest chain values and paths: this is what the
verification of a signature uses, whoever made it.
-/

namespace Sphincs.LeanSphincs.Forest

variable (H : HashFun)

/-- Two sibling nodes numbered 0 and 1, in order. -/
theorem ordered_pair (N : ℕ → Digest) {x : ℕ} (hx : x ≤ 1) :
    ordered (decide (x % 2 = 1)) (N x) (N (Nat.xor x 1)) = (N 0, N 1) := by
  interval_cases x <;> rfl

/-! ## A subtree -/

theorem eval_childLeaf (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) :
    eval H (childLeaf parameter seed tree leaf c s j e) =
      eval H (leafHash parameter tree leaf c s j e fun i =>
        eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 4
          (eval H (secrets parameter seed tree leaf c s j e) i))) := by
  rw [childLeaf]
  simp only [eval_bind, eval_sequenceFin]

theorem eval_subtreeNode_zero (parameter : Digest) (seed : Seed) (tree leaf c s j n : ℕ) :
    eval H (subtreeNode parameter seed tree leaf c s j 0 n) =
      eval H (childLeaf parameter seed tree leaf c s j n) := by
  rw [subtreeNode]

theorem eval_subtreeNode_succ (parameter : Digest) (seed : Seed) (tree leaf c s j z n : ℕ) :
    eval H (subtreeNode parameter seed tree leaf c s j (z + 1) n) =
      eval H (subtreeHash parameter tree leaf c s j (z + 1) n
        (eval H (subtreeNode parameter seed tree leaf c s j z (2 * n)))
        (eval H (subtreeNode parameter seed tree leaf c s j z (2 * n + 1)))) := by
  rw [subtreeNode]
  simp only [eval_bind]

/-- One level up in a subtree, from a node and its sibling. -/
theorem eval_subtreeStep_node (parameter : Digest) (seed : Seed) (tree leaf c s j e z : ℕ) :
    eval H (subtreeStep parameter tree leaf c s j e z
        (eval H (subtreeNode parameter seed tree leaf c s j z (e / 2 ^ z)))
        (eval H (subtreeNode parameter seed tree leaf c s j z (Nat.xor (e / 2 ^ z) 1)))) =
      eval H (subtreeNode parameter seed tree leaf c s j (z + 1) (e / 2 ^ (z + 1))) := by
  rw [subtreeStep, eval_ite, div_two_pow_succ]
  exact path_step (fun i => eval H (subtreeNode parameter seed tree leaf c s j z i))
    (fun i => eval H (subtreeNode parameter seed tree leaf c s j (z + 1) i))
    (fun i left right => eval H (subtreeHash parameter tree leaf c s j (z + 1) i left right))
    (fun i => eval_subtreeNode_succ H parameter seed tree leaf c s j z i) (e / 2 ^ z)

theorem eval_subtreeNodesFromOpening (parameter : Digest) (tree leaf c s j e : ℕ)
    (word : Codeword) (opening : SubtreeOpening) :
    eval H (subtreeNodesFromOpening parameter tree leaf c s j e word opening) =
      ordered (decide (e / 4 % 2 = 1))
        (eval H (subtreeStep parameter tree leaf c s j e 1
          (eval H (subtreeStep parameter tree leaf c s j e 0
            (eval H (leafHash parameter tree leaf c s j e fun i =>
              eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val)
                (4 - (word i).val) (word i).val (opening.chainValues i))))
            (opening.path 0)))
          (opening.path 1)))
        (opening.path 2) := by
  rw [subtreeNodesFromOpening]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

/-- **An opening with the chain values and the path of a child reaches the two nodes of level 2
of its subtree.** -/
theorem eval_subtreeNodesFromOpening_of (parameter : Digest) (seed : Seed)
    (tree leaf c s j e : ℕ) (word : Codeword) (opening : SubtreeOpening) (he : e < 8)
    (hvalues : ∀ i, opening.chainValues i =
      eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 (4 - (word i).val)
        (eval H (secrets parameter seed tree leaf c s j e) i)))
    (hpath : ∀ z : Fin 3, opening.path z =
      eval H (subtreeNode parameter seed tree leaf c s j z.val (Nat.xor (e / 2 ^ z.val) 1))) :
    eval H (subtreeNodesFromOpening parameter tree leaf c s j e word opening) =
      (eval H (subtreeNode parameter seed tree leaf c s j 2 0),
        eval H (subtreeNode parameter seed tree leaf c s j 2 1)) := by
  have htops : (fun i : Fin 6 =>
        eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val)
          (4 - (word i).val) (word i).val (opening.chainValues i))) =
      fun i => eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 4
        (eval H (secrets parameter seed tree leaf c s j e) i)) := by
    funext i
    have hw := (word i).isLt
    have h4 : 4 = (4 - (word i).val) + (word i).val := by omega
    rw [hvalues i]
    conv_rhs => rw [h4, WotsC.eval_chain_add, Nat.zero_add]
  have h0 : opening.path 0 =
      eval H (subtreeNode parameter seed tree leaf c s j 0 (Nat.xor e 1)) := by
    have h := hpath 0
    simp only [Fin.val_zero, pow_zero, Nat.div_one] at h
    exact h
  have h1 : opening.path 1 =
      eval H (subtreeNode parameter seed tree leaf c s j 1 (Nat.xor (e / 2) 1)) := by
    have h := hpath 1
    simp only [Fin.val_one, pow_one] at h
    exact h
  have h2 : opening.path 2 =
      eval H (subtreeNode parameter seed tree leaf c s j 2 (Nat.xor (e / 4) 1)) := hpath 2
  have s0 := eval_subtreeStep_node H parameter seed tree leaf c s j e 0
  have s1 := eval_subtreeStep_node H parameter seed tree leaf c s j e 1
  simp only [pow_zero, Nat.div_one, zero_add, pow_one, Nat.reduceAdd, Nat.reducePow] at s0 s1
  rw [eval_subtreeNodesFromOpening, htops, ← eval_childLeaf, ← eval_subtreeNode_zero, h0, s0, h1,
    s1, h2]
  exact ordered_pair (fun i => eval H (subtreeNode parameter seed tree leaf c s j 2 i))
    (by omega)

/-! ## A tree -/

theorem eval_superChild (parameter : Digest) (seed : Seed) (tree leaf c s : ℕ) :
    eval H (superChild parameter seed tree leaf c s) =
      eval H (superChildHash parameter tree leaf c s fun j =>
        (eval H (subtreeNode parameter seed tree leaf c s j.val 2 0),
          eval H (subtreeNode parameter seed tree leaf c s j.val 2 1))) := by
  rw [superChild]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

theorem eval_treeNode_zero (parameter : Digest) (seed : Seed) (tree leaf c n : ℕ) :
    eval H (treeNode parameter seed tree leaf c 0 n) =
      eval H (superChild parameter seed tree leaf c n) := by
  rw [treeNode]

theorem eval_treeNode_succ (parameter : Digest) (seed : Seed) (tree leaf c z n : ℕ) :
    eval H (treeNode parameter seed tree leaf c (z + 1) n) =
      eval H (treeHash parameter tree leaf c (z + 1) n
        (eval H (treeNode parameter seed tree leaf c z (2 * n)))
        (eval H (treeNode parameter seed tree leaf c z (2 * n + 1)))) := by
  rw [treeNode]
  simp only [eval_bind]

/-- One level up in a tree, from a node and its sibling. -/
theorem eval_treeStep_node (parameter : Digest) (seed : Seed) (tree leaf c s z : ℕ) :
    eval H (treeStep parameter tree leaf c s z
        (eval H (treeNode parameter seed tree leaf c z (s / 2 ^ z)))
        (eval H (treeNode parameter seed tree leaf c z (Nat.xor (s / 2 ^ z) 1)))) =
      eval H (treeNode parameter seed tree leaf c (z + 1) (s / 2 ^ (z + 1))) := by
  rw [treeStep, eval_ite, div_two_pow_succ]
  exact path_step (fun i => eval H (treeNode parameter seed tree leaf c z i))
    (fun i => eval H (treeNode parameter seed tree leaf c (z + 1) i))
    (fun i left right => eval H (treeHash parameter tree leaf c (z + 1) i left right))
    (fun i => eval_treeNode_succ H parameter seed tree leaf c z i) (s / 2 ^ z)

theorem eval_nodesFromOpening (parameter : Digest) (tree leaf c : ℕ) (mark : Mark)
    (opening : TreeOpening) :
    eval H (nodesFromOpening parameter tree leaf c mark opening) =
      ordered (decide (mark.superChild.val / 8 % 2 = 1))
        (eval H (treeStep parameter tree leaf c mark.superChild.val 2
          (eval H (treeStep parameter tree leaf c mark.superChild.val 1
            (eval H (treeStep parameter tree leaf c mark.superChild.val 0
              (eval H (superChildHash parameter tree leaf c mark.superChild.val fun j =>
                eval H (subtreeNodesFromOpening parameter tree leaf c mark.superChild.val j.val
                  (mark.child j).val (lut (mark.word j)) (opening.subtrees j))))
              (opening.path 0)))
            (opening.path 1)))
          (opening.path 2)))
        (opening.path 3) := by
  rw [nodesFromOpening]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

/-- **An opening whose subtrees reach their nodes of level 2 and whose path holds the siblings of
the super-child reaches the two nodes of level 3 of its tree.** -/
theorem eval_nodesFromOpening_of (parameter : Digest) (seed : Seed) (tree leaf c : ℕ)
    (mark : Mark) (opening : TreeOpening)
    (hsub : ∀ j : Fin 2,
      eval H (subtreeNodesFromOpening parameter tree leaf c mark.superChild.val j.val
          (mark.child j).val (lut (mark.word j)) (opening.subtrees j)) =
        (eval H (subtreeNode parameter seed tree leaf c mark.superChild.val j.val 2 0),
          eval H (subtreeNode parameter seed tree leaf c mark.superChild.val j.val 2 1)))
    (hpath : ∀ z : Fin 4, opening.path z =
      eval H (treeNode parameter seed tree leaf c z.val
        (Nat.xor (mark.superChild.val / 2 ^ z.val) 1))) :
    eval H (nodesFromOpening parameter tree leaf c mark opening) =
      (eval H (treeNode parameter seed tree leaf c 3 0),
        eval H (treeNode parameter seed tree leaf c 3 1)) := by
  have hnodes : (fun j : Fin 2 =>
        eval H (subtreeNodesFromOpening parameter tree leaf c mark.superChild.val j.val
          (mark.child j).val (lut (mark.word j)) (opening.subtrees j))) =
      fun j => (eval H (subtreeNode parameter seed tree leaf c mark.superChild.val j.val 2 0),
        eval H (subtreeNode parameter seed tree leaf c mark.superChild.val j.val 2 1)) :=
    funext hsub
  have h0 : opening.path 0 =
      eval H (treeNode parameter seed tree leaf c 0 (Nat.xor mark.superChild.val 1)) := by
    have h := hpath 0
    simp only [Fin.val_zero, pow_zero, Nat.div_one] at h
    exact h
  have h1 : opening.path 1 =
      eval H (treeNode parameter seed tree leaf c 1 (Nat.xor (mark.superChild.val / 2) 1)) := by
    have h := hpath 1
    simp only [Fin.val_one, pow_one] at h
    exact h
  have h2 : opening.path 2 =
      eval H (treeNode parameter seed tree leaf c 2 (Nat.xor (mark.superChild.val / 4) 1)) :=
    hpath 2
  have h3 : opening.path 3 =
      eval H (treeNode parameter seed tree leaf c 3 (Nat.xor (mark.superChild.val / 8) 1)) :=
    hpath 3
  have s0 := eval_treeStep_node H parameter seed tree leaf c mark.superChild.val 0
  have s1 := eval_treeStep_node H parameter seed tree leaf c mark.superChild.val 1
  have s2 := eval_treeStep_node H parameter seed tree leaf c mark.superChild.val 2
  simp only [pow_zero, Nat.div_one, zero_add, pow_one, Nat.reduceAdd, Nat.reducePow] at s0 s1 s2
  rw [eval_nodesFromOpening, hnodes, ← eval_superChild, ← eval_treeNode_zero, h0, s0, h1, s1, h2,
    s2, h3]
  exact ordered_pair (fun i => eval H (treeNode parameter seed tree leaf c 3 i))
    (by have := mark.superChild.isLt; omega)

/-! ## The signature -/

theorem eval_openSubtree_chainValues (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ)
    (word : Codeword) (i : Fin 6) :
    (eval H (openSubtree parameter seed tree leaf c s j e word)).chainValues i =
      eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 (4 - (word i).val)
        (eval H (secrets parameter seed tree leaf c s j e) i)) := by
  rw [openSubtree]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

theorem eval_openSubtree_path (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ)
    (word : Codeword) (z : Fin 3) :
    (eval H (openSubtree parameter seed tree leaf c s j e word)).path z =
      eval H (subtreeNode parameter seed tree leaf c s j z.val (Nat.xor (e / 2 ^ z.val) 1)) := by
  rw [openSubtree]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

theorem eval_openTree_subtrees (parameter : Digest) (seed : Seed) (tree leaf c : ℕ)
    (mark : Mark) (j : Fin 2) :
    (eval H (openTree parameter seed tree leaf c mark)).subtrees j =
      eval H (openSubtree parameter seed tree leaf c mark.superChild.val j.val
        (mark.child j).val (lut (mark.word j))) := by
  rw [openTree]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

theorem eval_openTree_path (parameter : Digest) (seed : Seed) (tree leaf c : ℕ) (mark : Mark)
    (z : Fin 4) :
    (eval H (openTree parameter seed tree leaf c mark)).path z =
      eval H (treeNode parameter seed tree leaf c z.val
        (Nat.xor (mark.superChild.val / 2 ^ z.val) 1)) := by
  rw [openTree]
  simp only [eval_bind, eval_pure, eval_sequenceFin]

/-- The opening of a tree reaches its two nodes of level 3. -/
theorem eval_nodesFromOpening_openTree (parameter : Digest) (seed : Seed) (tree leaf c : ℕ)
    (mark : Mark) :
    eval H (nodesFromOpening parameter tree leaf c mark
        (eval H (openTree parameter seed tree leaf c mark))) =
      (eval H (treeNode parameter seed tree leaf c 3 0),
        eval H (treeNode parameter seed tree leaf c 3 1)) :=
  eval_nodesFromOpening_of H parameter seed tree leaf c mark _
    (fun j => by
      rw [eval_openTree_subtrees]
      exact eval_subtreeNodesFromOpening_of H parameter seed tree leaf c _ j.val _ _ _
        (mark.child j).isLt
        (fun i => eval_openSubtree_chainValues H parameter seed tree leaf c _ j.val _ _ i)
        (fun z => eval_openSubtree_path H parameter seed tree leaf c _ j.val _ _ z))
    (fun z => eval_openTree_path H parameter seed tree leaf c mark z)

/-- **A signature of the forest reaches the key of its instance.** -/
theorem eval_publicKeyFromSignature_sign (T : ℕ) (parameter : Digest) (seed : Seed)
    (tree leaf : ℕ) (selected : Fin T → Mark) :
    eval H (publicKeyFromSignature T parameter tree leaf selected
        (eval H (sign T parameter seed tree leaf selected))) =
      eval H (publicKey T parameter seed tree leaf) := by
  rw [publicKeyFromSignature, publicKey, sign]
  simp only [eval_bind, eval_pure, eval_sequenceFin]
  exact funext fun c => eval_nodesFromOpening_openTree H parameter seed tree leaf c.val (selected c)

end Sphincs.LeanSphincs.Forest
