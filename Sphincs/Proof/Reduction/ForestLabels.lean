import Sphincs.Proof.Reduction.ForestShape

/-!
# The forest under a hash function that answers its nodes by labels

The algorithms of the key and of the signer of the forest return what the labels of its shape
say: the value of a chain, a node of a subtree, a node of a tree is a half of a label, and these
algorithms hash inputs of nodes only.
-/

namespace Sphincs.LeanSphincs.Forest

variable {T trees leaves : ℕ} {hv : Valid T} {hT : T ≠ 1} {htrees : trees ≤ 2 ^ 96}
  {hleaves : leaves ≤ 2 ^ 32} {H : HashFun} {P : Digest} {seed : Seed}
  {lab : Fin trees × Fin leaves × Node T → HashOutput}

/-- The starts of the chains of a child. -/
theorem reads_secrets (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (secrets P seed tree.val leaf.val c.val s.val j.val e.val)
      (fun i => (chainAtom tree leaf c s j e i 0).value lab) := by
  unfold secrets
  refine Reads.bind (Reads.sequenceFin (v := fun t => lab (tree, leaf, .prf c s j e t))
    fun t => Shape.reads_derive hH (tree, leaf, .prf c s j e t) rfl rfl) ?_
  refine (Reads.pure _).congr (funext fun i => ?_)
  exact (halfAt_mod i.val _ _).symm

/-- A walk along a chain of a child, from the value at a position. -/
theorem reads_chain (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8)
    (i : Fin 6) : ∀ (steps start : ℕ), start + steps ≤ 4 →
      Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
        (WotsC.chain P (chainAddress tree.val leaf.val c.val s.val j.val e.val i.val) start steps
          ((chainAtom tree leaf c s j e i start).value lab))
        ((chainAtom tree leaf c s j e i (start + steps)).value lab)
  | 0, start, _ => by
    rw [WotsC.chain]
    exact Reads.pure _
  | steps + 1, start, h => by
    rw [WotsC.chain]
    have hlt : start < 4 := by omega
    refine Reads.bind (Shape.reads_node hH (tree, leaf, .step c s j e i ⟨start, hlt⟩) rfl ?_) ?_
    · change payOf [chainAtom tree leaf c s j e i start] seed lab = _
      rw [payOf_singleton, Atom.eval_of_isValue (isValue_chainAtom tree leaf c s j e i start)]
    · have hval : firstHalf (lab (tree, leaf, .step c s j e i ⟨start, hlt⟩)) =
          (chainAtom tree leaf c s j e i (start + 1)).value lab := by
        simp only [chainAtom, dif_pos hlt, Atom.value_half, halfAt_zero]
      rw [hval]
      have := reads_chain hH tree leaf c s j e i steps (start + 1) (by omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 steps] at this

/-- The leaf of a child. -/
theorem reads_childLeaf (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (childLeaf P seed tree.val leaf.val c.val s.val j.val e.val)
      ((subAtom tree leaf c s j 0 e.val).value lab) := by
  unfold childLeaf
  refine Reads.bind (reads_secrets hH tree leaf c s j e) ?_
  refine Reads.bind (Reads.sequenceFin
    (v := fun i => (chainAtom tree leaf c s j e i 4).value lab) fun i => ?_) ?_
  · have := reads_chain hH tree leaf c s j e i 4 0 (by omega)
    rwa [Nat.zero_add] at this
  · have hval : (subAtom tree leaf c s j 0 e.val).value lab =
        firstHalf (lab (tree, leaf, .leaf c s j e)) := by
      simp only [subAtom, dif_pos e.isLt, Atom.value_half, halfAt_zero]
    rw [hval]
    unfold leafHash
    refine Shape.reads_node hH (tree, leaf, .leaf c s j e) rfl ?_
    change payOf (List.ofFn fun i : Fin 6 => chainAtom tree leaf c s j e i 4) seed lab = _
    unfold payOf
    rw [List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    exact Atom.eval_of_isValue (isValue_chainAtom tree leaf c s j e i 4) seed lab

/-- A node of a subtree. -/
theorem reads_subtreeNode (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) :
    ∀ (z n : ℕ), z ≤ 2 → n < 2 ^ (3 - z) →
      Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
        (subtreeNode P seed tree.val leaf.val c.val s.val j.val z n)
        ((subAtom tree leaf c s j z n).value lab)
  | 0, n, _, hn => by
    rw [subtreeNode]
    exact reads_childLeaf hH tree leaf c s j ⟨n, hn⟩
  | z + 1, n, hz, hn => by
    rw [subtreeNode]
    have hsub : 3 - z = 3 - (z + 1) + 1 := by omega
    have h0 : 2 * n < 2 ^ (3 - z) := by
      rw [hsub, pow_succ]
      omega
    have h1 : 2 * n + 1 < 2 ^ (3 - z) := by
      rw [hsub, pow_succ]
      omega
    refine Reads.bind (reads_subtreeNode hH tree leaf c s j z (2 * n) (by omega) h0) ?_
    refine Reads.bind (reads_subtreeNode hH tree leaf c s j z (2 * n + 1) (by omega) h1) ?_
    have hlive : z < 2 ∧ n < 2 ^ (3 - (z + 1)) := ⟨by omega, hn⟩
    have hval : (subAtom tree leaf c s j (z + 1) n).value lab =
        firstHalf (lab (tree, leaf, .inner c s j ⟨z, hlive.1⟩ ⟨n, hlive.2⟩)) := by
      simp only [subAtom, dif_pos hlive, Atom.value_half, halfAt_zero]
    rw [hval]
    unfold subtreeHash
    refine Shape.reads_node hH (tree, leaf, .inner c s j ⟨z, hlive.1⟩ ⟨n, hlive.2⟩) rfl ?_
    change payOf [subAtom tree leaf c s j z (2 * n), subAtom tree leaf c s j z (2 * n + 1)]
      seed lab = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_subAtom tree leaf c s j z (2 * n)),
      Atom.eval_of_isValue (isValue_subAtom tree leaf c s j z (2 * n + 1))]

/-- A super-child. -/
theorem reads_superChild (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (superChild P seed tree.val leaf.val c.val s.val)
      ((topAtom tree leaf c 0 s.val).value lab) := by
  unfold superChild
  refine Reads.bind (Reads.sequenceFin
    (v := fun j : Fin 2 => ((subAtom tree leaf c s j 2 0).value lab,
      (subAtom tree leaf c s j 2 1).value lab)) fun j => ?_) ?_
  · refine Reads.bind (reads_subtreeNode hH tree leaf c s j 2 0 le_rfl (by norm_num)) ?_
    exact Reads.bind (reads_subtreeNode hH tree leaf c s j 2 1 le_rfl (by norm_num))
      (Reads.pure _)
  · have hval : (topAtom tree leaf c 0 s.val).value lab =
        firstHalf (lab (tree, leaf, .super c s)) := by
      simp only [topAtom, dif_pos s.isLt, Atom.value_half, halfAt_zero]
    rw [hval]
    unfold superChildHash
    refine Shape.reads_node hH (tree, leaf, .super c s) rfl ?_
    change payOf [subAtom tree leaf c s 0 2 0, subAtom tree leaf c s 0 2 1,
      subAtom tree leaf c s 1 2 0, subAtom tree leaf c s 1 2 1] seed lab = _
    rw [payOf_cons, payOf_cons, payOf_pair,
      Atom.eval_of_isValue (isValue_subAtom tree leaf c s 0 2 0),
      Atom.eval_of_isValue (isValue_subAtom tree leaf c s 0 2 1),
      Atom.eval_of_isValue (isValue_subAtom tree leaf c s 1 2 0),
      Atom.eval_of_isValue (isValue_subAtom tree leaf c s 1 2 1)]
    simp only [List.append_assoc]

/-- A node of a tree. -/
theorem reads_treeNode (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) :
    ∀ (z n : ℕ), z ≤ 3 → n < 2 ^ (4 - z) →
      Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
        (treeNode P seed tree.val leaf.val c.val z n) ((topAtom tree leaf c z n).value lab)
  | 0, n, _, hn => by
    rw [treeNode]
    exact reads_superChild hH tree leaf c ⟨n, hn⟩
  | z + 1, n, hz, hn => by
    rw [treeNode]
    have hsub : 4 - z = 4 - (z + 1) + 1 := by omega
    have h0 : 2 * n < 2 ^ (4 - z) := by
      rw [hsub, pow_succ]
      omega
    have h1 : 2 * n + 1 < 2 ^ (4 - z) := by
      rw [hsub, pow_succ]
      omega
    refine Reads.bind (reads_treeNode hH tree leaf c z (2 * n) (by omega) h0) ?_
    refine Reads.bind (reads_treeNode hH tree leaf c z (2 * n + 1) (by omega) h1) ?_
    have hlive : z < 3 ∧ n < 2 ^ (4 - (z + 1)) := ⟨by omega, hn⟩
    have hval : (topAtom tree leaf c (z + 1) n).value lab =
        firstHalf (lab (tree, leaf, .upper c ⟨z, hlive.1⟩ ⟨n, hlive.2⟩)) := by
      simp only [topAtom, dif_pos hlive, Atom.value_half, halfAt_zero]
    rw [hval]
    unfold treeHash
    refine Shape.reads_node hH (tree, leaf, .upper c ⟨z, hlive.1⟩ ⟨n, hlive.2⟩) rfl ?_
    change payOf [topAtom tree leaf c z (2 * n), topAtom tree leaf c z (2 * n + 1)] seed lab = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_topAtom tree leaf c z (2 * n)),
      Atom.eval_of_isValue (isValue_topAtom tree leaf c z (2 * n + 1))]

/-- The key of an instance: the two nodes of level 3 of every tree. -/
theorem reads_publicKey (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (publicKey T P seed tree.val leaf.val)
      (fun c => ((topAtom tree leaf c 3 0).value lab, (topAtom tree leaf c 3 1).value lab)) := by
  unfold publicKey
  refine Reads.sequenceFin fun c => ?_
  refine Reads.bind (reads_treeNode hH tree leaf c 3 0 le_rfl (by norm_num)) ?_
  exact Reads.bind (reads_treeNode hH tree leaf c 3 1 le_rfl (by norm_num)) (Reads.pure _)

/-- The bytes of the key of an instance. -/
theorem reads_key (hH : (shape hv hT htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      ((forest T).publicKey P seed tree.val leaf.val)
      (payOf ((keyHalves T tree leaf).map fun jh => Atom.half jh.1 jh.2) seed lab) := by
  refine Reads.bind (reads_publicKey hH tree leaf) ((Reads.pure _).congr ?_)
  unfold keyHalves keyBytes
  rw [payOf_map_flatMap, List.ofFn_eq_map]
  refine congrArg List.flatten (List.map_congr_left fun c _ => ?_)
  have h0 : (topAtom tree leaf c 3 0).value lab =
      firstHalf (lab (tree, leaf, .upper c ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    simp only [topAtom, dif_pos (show 2 < 3 ∧ 0 < 2 ^ (4 - (2 + 1)) by decide), Atom.value_half,
      halfAt_zero]
  have h1 : (topAtom tree leaf c 3 1).value lab =
      firstHalf (lab (tree, leaf, .upper c ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    simp only [topAtom, dif_pos (show 2 < 3 ∧ 1 < 2 ^ (4 - (2 + 1)) by decide), Atom.value_half,
      halfAt_zero]
  simp only [h0, h1]
  rw [List.map_cons, List.map_singleton, payOf_pair]
  rfl

/-! ## Openings -/

/-- The opening of a subtree at a child under a codeword, from the labels. -/
def subtreeOpening (lab : Fin trees × Fin leaves × Node T → HashOutput) (tree : Fin trees)
    (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (word : Codeword) :
    SubtreeOpening where
  chainValues := fun i => (chainAtom tree leaf c s j e i (4 - (word i).val)).value lab
  path := fun z => (subAtom tree leaf c s j z.val (Nat.xor (e.val / 2 ^ z.val) 1)).value lab

/-- The opening of a tree at a mark, from the labels. -/
def treeOpening (lab : Fin trees × Fin leaves × Node T → HashOutput) (tree : Fin trees)
    (leaf : Fin leaves) (c : Fin T) (mark : Mark) : TreeOpening where
  subtrees := fun j =>
    subtreeOpening lab tree leaf c mark.superChild j (mark.child j) (lut (mark.word j))
  path := fun z =>
    (topAtom tree leaf c z.val (Nat.xor (mark.superChild.val / 2 ^ z.val) 1)).value lab

theorem reads_openSubtree (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8)
    (word : Codeword) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (openSubtree P seed tree.val leaf.val c.val s.val j.val e.val word)
      (subtreeOpening lab tree leaf c s j e word) := by
  unfold openSubtree
  refine Reads.bind (reads_secrets hH tree leaf c s j e) ?_
  refine Reads.bind (Reads.sequenceFin
    (v := (subtreeOpening lab tree leaf c s j e word).chainValues) fun i => ?_) ?_
  · have := reads_chain hH tree leaf c s j e i (4 - (word i).val) 0 (by omega)
    rwa [Nat.zero_add] at this
  · refine Reads.bind (Reads.sequenceFin
      (v := (subtreeOpening lab tree leaf c s j e word).path) fun z => ?_) (Reads.pure _)
    exact reads_subtreeNode hH tree leaf c s j z.val _ (by omega)
      (sibling_lt (a := 3) e.isLt z.isLt)

theorem reads_openTree (hH : (shape hv hT htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (mark : Mark) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (openTree P seed tree.val leaf.val c.val mark) (treeOpening lab tree leaf c mark) := by
  unfold openTree
  refine Reads.bind (Reads.sequenceFin (v := (treeOpening lab tree leaf c mark).subtrees)
    fun j => reads_openSubtree hH tree leaf c mark.superChild j (mark.child j) _) ?_
  refine Reads.bind (Reads.sequenceFin (v := (treeOpening lab tree leaf c mark).path)
    fun z => ?_) (Reads.pure _)
  exact reads_treeNode hH tree leaf c z.val _ (by omega)
    (sibling_lt (a := 4) mark.superChild.isLt z.isLt)

/-- A signature is made of halves of labels. -/
theorem reads_sign (hH : (shape hv hT htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) (selected : Fin T → Mark) :
    Reads H ((shape hv hT htrees hleaves).inputs P seed lab)
      (sign T P seed tree.val leaf.val selected)
      (fun c => treeOpening lab tree leaf c (selected c)) := by
  unfold sign
  exact Reads.sequenceFin fun c => reads_openTree hH tree leaf c (selected c)

end Sphincs.LeanSphincs.Forest
