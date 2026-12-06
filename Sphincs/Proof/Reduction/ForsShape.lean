import Sphincs.Proof.Reduction.ShapeLabels
import Sphincs.Proof.Soundness.Fors

/-!
# The hash structure of FORS

The nodes of the instances of FORS under one key: for every tree of an instance, the derivations
of its secrets, two per hash, and the nodes of the tree with its leaves; and the hash of the
roots, the first half of which is the key of the instance.
-/

namespace Sphincs.LeanSphincs.Fors

/-- The hashes of one instance: the derivation of the secrets of leaves `2 u` and `2 u + 1` of
tree `κ`, node `j` at height `z` of tree `κ`, and the hash of the roots. -/
inductive Node (k a : ℕ) where
  | prf (κ : Fin k) (u : Fin (2 ^ (a - 1)))
  | node (κ : Fin k) (z : Fin (a + 1)) (j : Fin (2 ^ (a - z.val)))
  | roots
deriving DecidableEq, Fintype

variable {k a : ℕ}

theorem half_lt {j : ℕ} (hj : j < 2 ^ a) : j / 2 < 2 ^ (a - 1) := by
  rcases a with _ | a
  · simp only [pow_zero, Nat.lt_one_iff] at hj
    subst hj
    simp
  · rw [Nat.add_sub_cancel]
    rw [pow_succ] at hj
    omega

theorem two_mul_lt {u : ℕ} (hu : u < 2 ^ (a - 1)) : 2 * u < 2 ^ a := by
  rcases a with _ | a
  · simp only [Nat.zero_sub, pow_zero, Nat.lt_one_iff] at hu
    subst hu
    simp
  · rw [Nat.add_sub_cancel] at hu
    rw [pow_succ]
    omega

theorem child_lt {z j : ℕ} (hz : z < a) (hj : j < 2 ^ (a - (z + 1))) (b : ℕ) (hb : b ≤ 1) :
    2 * j + b < 2 ^ (a - z) := by
  have h : a - z = a - (z + 1) + 1 := by omega
  rw [h, pow_succ]
  omega

/-- A number `m c + x` with `x < c` determines `m` and `x`. -/
theorem mul_add_inj {c m m' x y : ℕ} (hx : x < c) (hy : y < c) (h : m * c + x = m' * c + y) :
    m = m' ∧ x = y := by
  have h1 := (Nat.div_mod_unique (lt_of_le_of_lt (Nat.zero_le x) hx)).mpr
    ⟨show x + c * m = m * c + x by ring, hx⟩
  have h2 := (Nat.div_mod_unique (lt_of_le_of_lt (Nat.zero_le x) hx)).mpr
    ⟨show y + c * m' = m * c + x by rw [h]; ring, hy⟩
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- The address of a node of the instance under leaf `leaf` of tree `tree`. -/
def Node.addr (tree leaf : ℕ) : Node k a → Address
  | .prf κ u =>
    { instanceAddress tree leaf .forsPrf with hashOrIndex := nodeNumber a κ.val 0 (2 * u.val) }
  | .node κ z j => nodeAddress a tree leaf κ.val z.val j.val
  | .roots => instanceAddress tree leaf .forsRoots

variable {trees leaves : ℕ}

/-- The parts of the payload of a node. -/
def Node.atoms (tree : Fin trees) (leaf : Fin leaves) :
    Node k a → List (Atom (Fin trees × Fin leaves × Node k a))
  | .prf _ _ => [.seed]
  | .node κ ⟨0, _⟩ j =>
    [.half (tree, leaf, .prf κ ⟨j.val / 2, half_lt j.isLt⟩)
      ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩]
  | .node κ ⟨z + 1, hz⟩ j =>
    [.half (tree, leaf, .node κ ⟨z, by omega⟩
        ⟨2 * j.val, child_lt (by omega) j.isLt 0 (by norm_num)⟩) 0,
      .half (tree, leaf, .node κ ⟨z, by omega⟩
        ⟨2 * j.val + 1, child_lt (by omega) j.isLt 1 le_rfl⟩) 0]
  | .roots => List.ofFn fun κ : Fin k =>
      .half (tree, leaf, .node κ ⟨a, by omega⟩ ⟨0, Nat.two_pow_pos _⟩) 0

/-- The height of a node in the order of the hashes. -/
def Node.rank : Node k a → ℕ
  | .prf _ _ => 0
  | .node _ z _ => z.val + 1
  | .roots => a + 2

theorem Node.addr_fits (hv : Valid k a) {tree leaf : ℕ} (htree : tree < 2 ^ 96)
    (hleaf : leaf < 2 ^ 32) (n : Node k a) : (n.addr tree leaf).Fits := by
  have hk := hv.trees_pos
  have hn := hv.nodes_le
  have ha : a < 2 ^ 32 := by
    have h1 : 2 ^ a ≤ 2 ^ 32 := (Nat.le_mul_of_pos_left _ hk).trans hn
    have h2 : a ≤ 32 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
    omega
  cases n with
  | prf κ u =>
    refine ⟨by simp [Node.addr, instanceAddress], htree, hleaf,
      by simp [Node.addr, instanceAddress], ?_⟩
    have h1 := two_mul_lt u.isLt
    have h2 : (κ.val + 1) * 2 ^ a ≤ k * 2 ^ a := Nat.mul_le_mul_right _ κ.isLt
    simp only [Node.addr, nodeNumber, Nat.sub_zero]
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  | node κ z j =>
    refine ⟨by simp [Node.addr, nodeAddress, instanceAddress], htree, hleaf, ?_, ?_⟩
    · have := z.isLt
      simp only [Node.addr, nodeAddress]
      omega
    · have h1 := j.isLt
      have h2 : (κ.val + 1) * 2 ^ (a - z.val) ≤ k * 2 ^ (a - z.val) :=
        Nat.mul_le_mul_right _ κ.isLt
      have h3 : k * 2 ^ (a - z.val) ≤ k * 2 ^ a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
      simp only [Node.addr, nodeAddress, nodeNumber]
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  | roots =>
    exact ⟨by simp [Node.addr, instanceAddress], htree, hleaf,
      by simp [Node.addr, instanceAddress], by simp [Node.addr, instanceAddress]⟩

theorem Node.addr_injective {tree tree' leaf leaf' : ℕ} {n n' : Node k a}
    (h : n.addr tree leaf = n'.addr tree' leaf') : tree = tree' ∧ leaf = leaf' ∧ n = n' := by
  have htree : tree = tree' := by
    have := congrArg Address.tree h
    cases n <;> cases n' <;> simpa [Node.addr, nodeAddress, instanceAddress] using this
  have hleaf : leaf = leaf' := by
    have := congrArg Address.keyPair h
    cases n <;> cases n' <;> simpa [Node.addr, nodeAddress, instanceAddress] using this
  refine ⟨htree, hleaf, ?_⟩
  have hkind := congrArg Address.kind h
  have hz := congrArg Address.chainOrHeight h
  have hi := congrArg Address.hashOrIndex h
  cases n with
  | prf κ u =>
    cases n' with
    | prf κ' u' =>
      simp only [Node.addr, nodeNumber, Nat.sub_zero] at hi
      obtain ⟨h1, h2⟩ := mul_add_inj (two_mul_lt u.isLt) (two_mul_lt u'.isLt) hi
      obtain rfl : κ = κ' := Fin.ext h1
      obtain rfl : u = u' := Fin.ext (by omega)
      rfl
    | node κ' z' j' => simp [Node.addr, nodeAddress, instanceAddress] at hkind
    | roots => simp [Node.addr, instanceAddress] at hkind
  | node κ z j =>
    cases n' with
    | prf κ' u' => simp [Node.addr, nodeAddress, instanceAddress] at hkind
    | node κ' z' j' =>
      simp only [Node.addr, nodeAddress] at hz
      obtain rfl : z = z' := Fin.ext hz
      simp only [Node.addr, nodeAddress, nodeNumber] at hi
      obtain ⟨h1, h2⟩ := mul_add_inj j.isLt j'.isLt hi
      obtain rfl : κ = κ' := Fin.ext h1
      obtain rfl : j = j' := Fin.ext h2
      rfl
    | roots => simp [Node.addr, nodeAddress, instanceAddress] at hkind
  | roots =>
    cases n' with
    | prf κ' u' => simp [Node.addr, instanceAddress] at hkind
    | node κ' z' j' => simp [Node.addr, nodeAddress, instanceAddress] at hkind
    | roots => rfl

/-! ## The shape -/

/-- **The shape of FORS**: the hashes of its instances under one key. -/
def shape (hv : Valid k a) (htrees : trees ≤ 2 ^ 96) (hleaves : leaves ≤ 2 ^ 32) :
    Shape trees leaves where
  Idx := Fin trees × Fin leaves × Node k a
  addr := fun i => i.2.2.addr i.1.val i.2.1.val
  fits := fun i => Node.addr_fits hv (lt_of_lt_of_le i.1.isLt htrees)
    (lt_of_lt_of_le i.2.1.isLt hleaves) i.2.2
  addr_injective := by
    rintro ⟨tree, leaf, n⟩ ⟨tree', leaf', n'⟩ h
    obtain ⟨h1, h2, h3⟩ := Node.addr_injective h
    obtain rfl : tree = tree' := Fin.ext h1
    obtain rfl : leaf = leaf' := Fin.ext h2
    obtain rfl : n = n' := h3
    rfl
  kind_ne := by
    rintro ⟨tree, leaf, n⟩
    cases n <;> simp [Node.addr, nodeAddress, instanceAddress]
  atoms := fun i => Node.atoms i.1 i.2.1 i.2.2
  rank := fun i => i.2.2.rank
  rankBound := a + 3
  rank_lt := by
    rintro ⟨tree, leaf, n⟩
    cases n with
    | prf κ u => simp [Node.rank]
    | node κ z j =>
      have := z.isLt
      simp only [Node.rank]
      omega
    | roots => simp [Node.rank]
  rank_atoms := by
    rintro ⟨tree, leaf, n⟩ j h hmem
    cases n with
    | prf κ u => simp [Node.atoms] at hmem
    | node κ z i =>
      obtain ⟨z, hz⟩ := z
      cases z with
      | zero =>
        simp only [Node.atoms, List.mem_singleton, Atom.half.injEq] at hmem
        obtain ⟨rfl, -⟩ := hmem
        simp [Node.rank]
      | succ z =>
        simp only [Node.atoms, List.mem_cons, Atom.half.injEq, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Node.rank]
    | roots =>
      simp only [Node.atoms, List.mem_ofFn, Atom.half.injEq] at hmem
      obtain ⟨κ, rfl, -⟩ := hmem
      simp [Node.rank]
  length_ne := by
    rintro ⟨tree, leaf, n⟩
    cases n with
    | prf κ u => simp [Node.atoms, Atom.length]
    | node κ z i =>
      obtain ⟨z, hz⟩ := z
      cases z <;> simp [Node.atoms, Atom.length]
    | roots =>
      have h : atomsLength (Node.atoms tree leaf (Node.roots : Node k a)) = 16 * k := by
        rw [atomsLength_eq_mul (n := 16)]
        · simp [Node.atoms]
        · intro atom hatom
          simp only [Node.atoms, List.mem_ofFn] at hatom
          obtain ⟨κ, rfl⟩ := hatom
          rfl
      change atomsLength (Node.atoms tree leaf (Node.roots : Node k a)) ≠ 36 ∧ _ ≠ 45
      rw [h]
      omega
  keyHalves := fun tree leaf => [((tree, leaf, .roots), 0)]
  keyLength := 16
  length_keyHalves := fun _ _ => rfl
  keyLength_ne := by norm_num
  keyLength_pos := by norm_num
  atoms_half := by
    rintro ⟨tree, leaf, n⟩ hseed
    cases n with
    | prf κ u => exact absurd (by simp [Node.atoms]) hseed
    | node κ z j =>
      obtain ⟨z, hz⟩ := z
      cases z with
      | zero => exact ⟨_, _, List.mem_cons_self⟩
      | succ z => exact ⟨_, _, List.mem_cons_self⟩
    | roots => exact ⟨_, _, List.mem_ofFn.mpr ⟨⟨0, hv.trees_pos⟩, rfl⟩⟩
  aimed := fun _ => True

/-! ## The algorithms under labels -/

section Labels

variable {hv : Valid k a} {htrees : trees ≤ 2 ^ 96} {hleaves : leaves ≤ 2 ^ 32} {H : HashFun}
  {P : Digest} {seed : Seed} {lab : Fin trees × Fin leaves × Node k a → HashOutput}

theorem reads_secretPair (hH : (shape hv htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (κ : Fin k) {u : ℕ} (hu : u < 2 ^ (a - 1)) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      (secretPair a P seed tree.val leaf.val κ.val u) (lab (tree, leaf, .prf κ ⟨u, hu⟩)) := by
  unfold secretPair
  exact Shape.reads_derive hH (tree, leaf, .prf κ ⟨u, hu⟩) rfl rfl

theorem reads_leafHash (hH : (shape hv htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (κ : Fin k) {j u : ℕ} (hj : j < 2 ^ a)
    (hu : u < 2 ^ (a - 1)) (hju : j / 2 = u) {s : Digest}
    (hs : s = half j (lab (tree, leaf, .prf κ ⟨u, hu⟩))) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      (leafHash a P tree.val leaf.val κ.val j s)
      (firstHalf (lab (tree, leaf, .node κ ⟨0, Nat.succ_pos a⟩ ⟨j, hj⟩))) := by
  subst hju hs
  unfold leafHash
  refine Shape.reads_node hH (tree, leaf, .node κ ⟨0, Nat.succ_pos a⟩ ⟨j, hj⟩) rfl ?_
  change payOf (Node.atoms tree leaf (.node κ ⟨0, Nat.succ_pos a⟩ ⟨j, hj⟩)) seed lab = _
  simp only [Node.atoms]
  rw [payOf_singleton]
  exact congrArg (bytes 16) (halfAt_mod j _ _)

theorem reads_nodeHash (hH : (shape hv htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (κ : Fin k) {z j : ℕ} (hz : z < a)
    (hj : j < 2 ^ (a - (z + 1))) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      (nodeHash a P tree.val leaf.val κ.val (z + 1) j
        (firstHalf (lab (tree, leaf, .node κ ⟨z, by omega⟩
          ⟨2 * j, child_lt hz hj 0 (by norm_num)⟩)))
        (firstHalf (lab (tree, leaf, .node κ ⟨z, by omega⟩
          ⟨2 * j + 1, child_lt hz hj 1 le_rfl⟩))))
      (firstHalf (lab (tree, leaf, .node κ ⟨z + 1, by omega⟩ ⟨j, hj⟩))) := by
  unfold nodeHash
  refine Shape.reads_node hH (tree, leaf, .node κ ⟨z + 1, by omega⟩ ⟨j, hj⟩) rfl ?_
  change payOf (Node.atoms tree leaf (.node κ ⟨z + 1, by omega⟩ ⟨j, hj⟩)) seed lab = _
  simp only [Node.atoms]
  rw [payOf_pair]
  rfl

/-- A node of a tree is the first half of its label. -/
theorem reads_node (hH : (shape hv htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) (κ : Fin k) : ∀ (z j : ℕ) (hz : z ≤ a) (hj : j < 2 ^ (a - z)),
      Reads H ((shape hv htrees hleaves).inputs P seed lab)
        (node a P seed tree.val leaf.val κ.val z j)
        (firstHalf (lab (tree, leaf, .node κ ⟨z, Nat.lt_succ_of_le hz⟩ ⟨j, hj⟩)))
  | 0, j, _, hj => by
    rw [node]
    refine Reads.bind (reads_secretPair hH tree leaf κ (half_lt hj)) ?_
    exact reads_leafHash hH tree leaf κ hj (half_lt hj) rfl rfl
  | 1, j, hz, hj => by
    rw [node]
    have hj' : j < 2 ^ (a - 1) := hj
    have h0 : 2 * j < 2 ^ a := two_mul_lt hj'
    have h1 : 2 * j + 1 < 2 ^ a := by
      have := child_lt (a := a) (z := 0) (by omega) hj' 1 le_rfl
      simpa using this
    refine Reads.bind (reads_secretPair hH tree leaf κ hj') ?_
    refine Reads.bind (reads_leafHash hH tree leaf κ h0 hj' (by omega)
      (by unfold half; rw [if_pos (by omega)])) ?_
    refine Reads.bind (reads_leafHash hH tree leaf κ h1 hj' (by omega)
      (by unfold half; rw [if_neg (by omega)])) ?_
    exact reads_nodeHash hH tree leaf κ (z := 0) (by omega) hj
  | z + 2, j, hz, hj => by
    rw [node]
    have hz' : z + 1 < a := by omega
    refine Reads.bind (reads_node hH tree leaf κ (z + 1) (2 * j) (by omega)
      (child_lt hz' hj 0 (by norm_num))) ?_
    refine Reads.bind (reads_node hH tree leaf κ (z + 1) (2 * j + 1) (by omega)
      (child_lt hz' hj 1 le_rfl)) ?_
    exact reads_nodeHash hH tree leaf κ hz' hj

/-- The key of an instance is the first half of the label of its roots. -/
theorem reads_publicKey (hH : (shape hv htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      (publicKey k a P seed tree.val leaf.val) (firstHalf (lab (tree, leaf, .roots))) := by
  unfold publicKey
  refine Reads.bind (Reads.sequenceFin
    (v := fun κ : Fin k => firstHalf (lab (tree, leaf,
      .node κ ⟨a, Nat.lt_succ_self a⟩ ⟨0, Nat.two_pow_pos _⟩))) fun κ => ?_) ?_
  · exact reads_node hH tree leaf κ a 0 le_rfl (Nat.two_pow_pos _)
  · unfold rootsHash
    refine Shape.reads_node hH (tree, leaf, .roots) rfl ?_
    change payOf (Node.atoms tree leaf (Node.roots : Node k a)) seed lab = _
    simp only [Node.atoms]
    unfold payOf
    rw [List.map_ofFn]
    rfl

/-- The opening of tree `κ` at a leaf, from the labels. -/
def treeOpening (lab : Fin trees × Fin leaves × Node k a → HashOutput) (tree : Fin trees)
    (leaf : Fin leaves) (κ : Fin k) (j : Fin (2 ^ a)) : TreeOpening a where
  secret := half j.val (lab (tree, leaf, .prf κ ⟨j.val / 2, half_lt j.isLt⟩))
  path := fun z => firstHalf (lab (tree, leaf, .node κ ⟨z.val, by omega⟩
    ⟨Nat.xor (j.val / 2 ^ z.val) 1, sibling_lt j.isLt z.isLt⟩))

/-- The halves that the opening of a tree is made of. -/
def treeOpened (tree : Fin trees) (leaf : Fin leaves) (κ : Fin k) (j : Fin (2 ^ a)) :
    List ((Fin trees × Fin leaves × Node k a) × Fin 2) :=
  ((tree, leaf, .prf κ ⟨j.val / 2, half_lt j.isLt⟩), ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩) ::
    List.ofFn fun z : Fin a => ((tree, leaf, .node κ ⟨z.val, by omega⟩
      ⟨Nat.xor (j.val / 2 ^ z.val) 1, sibling_lt j.isLt z.isLt⟩), (0 : Fin 2))

theorem treeOpening_congr {lab lab' : Fin trees × Fin leaves × Node k a → HashOutput}
    (tree : Fin trees) (leaf : Fin leaves) (κ : Fin k) (j : Fin (2 ^ a))
    (h : ∀ jh ∈ treeOpened tree leaf κ j, halfAt jh.2 (lab jh.1) = halfAt jh.2 (lab' jh.1)) :
    treeOpening lab tree leaf κ j = treeOpening lab' tree leaf κ j := by
  have hs := h _ List.mem_cons_self
  rw [halfAt_mod, halfAt_mod] at hs
  have hpath : ∀ z : Fin a,
      firstHalf (lab (tree, leaf, .node κ ⟨z.val, by omega⟩
        ⟨Nat.xor (j.val / 2 ^ z.val) 1, sibling_lt j.isLt z.isLt⟩)) =
      firstHalf (lab' (tree, leaf, .node κ ⟨z.val, by omega⟩
        ⟨Nat.xor (j.val / 2 ^ z.val) 1, sibling_lt j.isLt z.isLt⟩)) :=
    fun z => h _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨z, rfl⟩))
  exact congrArg₂ TreeOpening.mk hs (funext hpath)

/-- The opening of a tree is made of halves of labels. -/
theorem reads_openTree (hH : (shape hv htrees hleaves).Labelled H P seed lab)
    (tree : Fin trees) (leaf : Fin leaves) (κ : Fin k) (j : Fin (2 ^ a)) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      (openTree a P seed tree.val leaf.val κ.val j.val) (treeOpening lab tree leaf κ j) := by
  have ha := hv.height_pos
  have hx : Nat.xor j.val 1 < 2 ^ a := by
    have := sibling_lt j.isLt (z := 0) ha
    simpa using this
  unfold openTree
  refine Reads.bind (reads_secretPair hH tree leaf κ (half_lt j.isLt)) ?_
  refine Reads.bind (reads_leafHash hH tree leaf κ hx (half_lt j.isLt)
    (sibling_div_two j.val) rfl) ?_
  refine Reads.bind (Reads.sequenceFin (v := (treeOpening lab tree leaf κ j).path)
    fun z => ?_) (Reads.pure _)
  by_cases hz : z.val = 0
  · rw [if_pos hz]
    refine (Reads.pure _).congr ?_
    obtain ⟨z, hzlt⟩ := z
    simp only at hz
    subst hz
    simp only [treeOpening, pow_zero, Nat.div_one]
  · rw [if_neg hz]
    exact reads_node hH tree leaf κ z.val _ (by omega) (sibling_lt j.isLt z.isLt)

/-- A signature is made of halves of labels. -/
theorem reads_sign (hH : (shape hv htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) (selected : Fin k → Fin (2 ^ a)) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      (sign k a P seed tree.val leaf.val selected)
      (fun κ => treeOpening lab tree leaf κ (selected κ)) := by
  unfold sign
  exact Reads.sequenceFin fun κ => reads_openTree hH tree leaf κ (selected κ)

end Labels

end Sphincs.LeanSphincs.Fors
