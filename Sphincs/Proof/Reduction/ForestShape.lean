import Sphincs.Proof.Reduction.ShapeLabels
import Sphincs.Proof.Soundness.Forest

/-!
# The hash structure of the forest

The nodes of the instances of the forest under one key: for every child the derivations of the
starts of its chains, two per hash, the steps of its chains and its leaf; the nodes of the
subtrees; the super-children; and the nodes of the trees. The key of an instance is the first
halves of the two nodes of level 3 of every tree.
-/

namespace Sphincs.LeanSphincs.Forest

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The hashes of one instance: the derivation of the starts of chains `2 t` and `2 t + 1` of a
child, the step of a chain that leaves a position, the leaf of a child, a node at level `z + 1`
of a subtree, a super-child, and a node at level `z + 1` of a tree. -/
inductive Node (T : ℕ) where
  | prf (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (t : Fin 3)
  | step (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) (position : Fin 4)
  | leaf (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8)
  | inner (c : Fin T) (s : Fin 16) (j : Fin 2) (z : Fin 2) (n : Fin (2 ^ (3 - (z.val + 1))))
  | super (c : Fin T) (s : Fin 16)
  | upper (c : Fin T) (z : Fin 3) (n : Fin (2 ^ (4 - (z.val + 1))))
deriving DecidableEq, Fintype

variable {T : ℕ}

/-- The address of a node of the instance under leaf `leaf` of tree `tree`. -/
def Node.addr (tree leaf : ℕ) : Node T → Address
  | .prf c s j e t =>
    address tree leaf .forestPrf (childSlot c.val s.val j.val e.val + 2048 * t.val)
  | .step c s j e i position =>
    { chainAddress tree leaf c.val s.val j.val e.val i.val with hashOrIndex := position.val }
  | .leaf c s j e => address tree leaf .forestLeaf (childSlot c.val s.val j.val e.val)
  | .inner c s j z n => subtreeAddress tree leaf c.val s.val j.val (z.val + 1) n.val
  | .super c s => address tree leaf .forestSuperChild (c.val + 8 * s.val)
  | .upper c z n => treeAddress tree leaf c.val (z.val + 1) n.val

theorem inner_lt {z : Fin 2} (n : Fin (2 ^ (3 - (z.val + 1)))) : n.val < 4 := by
  have h1 := n.isLt
  have h2 : 2 ^ (3 - (z.val + 1)) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem upper_lt {z : Fin 3} (n : Fin (2 ^ (4 - (z.val + 1)))) : n.val < 8 := by
  have h1 := n.isLt
  have h2 : 2 ^ (4 - (z.val + 1)) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem Node.addr_fits (hT : T ≤ 8) {tree leaf : ℕ} (htree : tree < 2 ^ 96)
    (hleaf : leaf < 2 ^ 32) (n : Node T) : (n.addr tree leaf).Fits := by
  cases n with
  | prf c s j e t =>
    refine ⟨by simp [Node.addr, address, instanceAddress], htree, hleaf, ?_,
      by simp [Node.addr, address, instanceAddress]⟩
    simp only [Node.addr, address, childSlot, subtreeSlot]
    omega
  | step c s j e i position =>
    refine ⟨by simp [Node.addr, chainAddress, address, instanceAddress], htree, hleaf, ?_, ?_⟩
    · simp only [Node.addr, chainAddress, address, childSlot, subtreeSlot]
      omega
    · simp only [Node.addr]
      omega
  | leaf c s j e =>
    refine ⟨by simp [Node.addr, address, instanceAddress], htree, hleaf, ?_,
      by simp [Node.addr, address, instanceAddress]⟩
    simp only [Node.addr, address, childSlot, subtreeSlot]
    omega
  | inner c s j z n =>
    have hn := inner_lt n
    refine ⟨by simp [Node.addr, subtreeAddress, address, instanceAddress], htree, hleaf, ?_,
      by simp [Node.addr, subtreeAddress, address, instanceAddress]⟩
    simp only [Node.addr, subtreeAddress, address, subtreeSlot]
    omega
  | super c s =>
    refine ⟨by simp [Node.addr, address, instanceAddress], htree, hleaf, ?_,
      by simp [Node.addr, address, instanceAddress]⟩
    simp only [Node.addr, address]
    omega
  | upper c z n =>
    have hn := upper_lt n
    refine ⟨by simp [Node.addr, treeAddress, address, instanceAddress], htree, hleaf, ?_,
      by simp [Node.addr, treeAddress, address, instanceAddress]⟩
    simp only [Node.addr, treeAddress, address]
    omega

theorem Node.addr_injective (hT : T ≤ 8) {tree tree' leaf leaf' : ℕ} {n n' : Node T}
    (h : n.addr tree leaf = n'.addr tree' leaf') : tree = tree' ∧ leaf = leaf' ∧ n = n' := by
  have htree : tree = tree' := by
    have := congrArg Address.tree h
    cases n <;> cases n' <;>
      simpa [Node.addr, address, chainAddress, subtreeAddress, treeAddress, instanceAddress]
        using this
  have hleaf : leaf = leaf' := by
    have := congrArg Address.keyPair h
    cases n <;> cases n' <;>
      simpa [Node.addr, address, chainAddress, subtreeAddress, treeAddress, instanceAddress]
        using this
  refine ⟨htree, hleaf, ?_⟩
  have hkind := congrArg Address.kind h
  have hslot := congrArg Address.chainOrHeight h
  have hidx := congrArg Address.hashOrIndex h
  cases n <;> cases n' <;>
    (try (simp [Node.addr, address, chainAddress, subtreeAddress, treeAddress,
      instanceAddress] at hkind; done))
  case prf.prf c s j e t c' s' j' e' t' =>
    simp only [Node.addr, address, childSlot, subtreeSlot] at hslot
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : s = s' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext (by omega)
    obtain rfl : e = e' := Fin.ext (by omega)
    obtain rfl : t = t' := Fin.ext (by omega)
    rfl
  case step.step c s j e i q c' s' j' e' i' q' =>
    simp only [Node.addr, chainAddress, address, childSlot, subtreeSlot] at hslot hidx
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : s = s' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext (by omega)
    obtain rfl : e = e' := Fin.ext (by omega)
    obtain rfl : i = i' := Fin.ext (by omega)
    obtain rfl : q = q' := Fin.ext hidx
    rfl
  case leaf.leaf c s j e c' s' j' e' =>
    simp only [Node.addr, address, childSlot, subtreeSlot] at hslot
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : s = s' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext (by omega)
    obtain rfl : e = e' := Fin.ext (by omega)
    rfl
  case inner.inner c s j z n c' s' j' z' n' =>
    simp only [Node.addr, subtreeAddress, address, subtreeSlot] at hslot
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : s = s' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext (by omega)
    obtain rfl : z = z' := Fin.ext (by omega)
    obtain rfl : n = n' := Fin.ext (by omega)
    rfl
  case super.super c s c' s' =>
    simp only [Node.addr, address] at hslot
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : s = s' := Fin.ext (by omega)
    rfl
  case upper.upper c z n c' z' n' =>
    simp only [Node.addr, treeAddress, address] at hslot
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : z = z' := Fin.ext (by omega)
    obtain rfl : n = n' := Fin.ext (by omega)
    rfl

/-! ## The parts of the payloads -/

variable {trees leaves : ℕ}

theorem Atom.length_of_isValue {Idx : Type} {atom : Atom Idx} (h : atom.IsValue) :
    atom.length = 16 := by
  rcases h with ⟨i, h, rfl⟩ | rfl
  · rfl
  · exact length_bytes 16 0

variable (tree : Fin trees) (leaf : Fin leaves)

/-- The value of chain `i` of a child at a position: a half of the derivation at position 0, the
step that reaches the position above. -/
def chainAtom (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) :
    ℕ → Atom (Fin trees × Fin leaves × Node T)
  | 0 => .half (tree, leaf, .prf c s j e ⟨i.val / 2, by have := i.isLt; omega⟩)
      ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
  | q + 1 =>
    if h : q < 4 then .half (tree, leaf, .step c s j e i ⟨q, h⟩) 0 else .const (bytes 16 0)

/-- Node `n` at level `z` of a subtree: the leaf of a child at level 0. -/
def subAtom (c : Fin T) (s : Fin 16) (j : Fin 2) :
    ℕ → ℕ → Atom (Fin trees × Fin leaves × Node T)
  | 0, n => if h : n < 8 then .half (tree, leaf, .leaf c s j ⟨n, h⟩) 0 else .const (bytes 16 0)
  | z + 1, n =>
    if h : z < 2 ∧ n < 2 ^ (3 - (z + 1)) then
      .half (tree, leaf, .inner c s j ⟨z, h.1⟩ ⟨n, h.2⟩) 0
    else .const (bytes 16 0)

/-- Node `n` at level `z` of a tree: a super-child at level 0. -/
def topAtom (c : Fin T) : ℕ → ℕ → Atom (Fin trees × Fin leaves × Node T)
  | 0, n => if h : n < 16 then .half (tree, leaf, .super c ⟨n, h⟩) 0 else .const (bytes 16 0)
  | z + 1, n =>
    if h : z < 3 ∧ n < 2 ^ (4 - (z + 1)) then
      .half (tree, leaf, .upper c ⟨z, h.1⟩ ⟨n, h.2⟩) 0
    else .const (bytes 16 0)

theorem isValue_chainAtom (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6)
    (position : ℕ) : (chainAtom tree leaf c s j e i position).IsValue := by
  cases position <;> simp only [chainAtom] <;>
    first | exact Or.inl ⟨_, _, rfl⟩ | (split <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr rfl)

theorem isValue_subAtom (c : Fin T) (s : Fin 16) (j : Fin 2) (z n : ℕ) :
    (subAtom tree leaf c s j z n).IsValue := by
  cases z <;> simp only [subAtom] <;> split <;>
    first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr rfl

theorem isValue_topAtom (c : Fin T) (z n : ℕ) : (topAtom tree leaf c z n).IsValue := by
  cases z <;> simp only [topAtom] <;> split <;>
    first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr rfl

theorem chainAtom_eq_half (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6)
    {position : ℕ} (h : position ≤ 4) :
    ∃ b h', chainAtom tree leaf c s j e i position = .half b h' := by
  cases position with
  | zero => exact ⟨_, _, rfl⟩
  | succ q => exact ⟨_, _, dif_pos (show q < 4 by omega)⟩

theorem subAtom_eq_half (c : Fin T) (s : Fin 16) (j : Fin 2) {z n : ℕ} (hz : z ≤ 2)
    (hn : n < 2 ^ (3 - z)) : ∃ b h', subAtom tree leaf c s j z n = .half b h' := by
  cases z with
  | zero => exact ⟨_, _, dif_pos (show n < 8 by simpa using hn)⟩
  | succ z => exact ⟨_, _, dif_pos (show z < 2 ∧ n < 2 ^ (3 - (z + 1)) from ⟨by omega, hn⟩)⟩

theorem topAtom_eq_half (c : Fin T) {z n : ℕ} (hz : z ≤ 3) (hn : n < 2 ^ (4 - z)) :
    ∃ b h', topAtom tree leaf c z n = .half b h' := by
  cases z with
  | zero => exact ⟨_, _, dif_pos (show n < 16 by simpa using hn)⟩
  | succ z => exact ⟨_, _, dif_pos (show z < 3 ∧ n < 2 ^ (4 - (z + 1)) from ⟨by omega, hn⟩)⟩

/-- The parts of the payload of a node. -/
def Node.atoms : Node T → List (Atom (Fin trees × Fin leaves × Node T))
  | .prf _ _ _ _ _ => [.seed]
  | .step c s j e i position => [chainAtom tree leaf c s j e i position.val]
  | .leaf c s j e => List.ofFn fun i : Fin 6 => chainAtom tree leaf c s j e i 4
  | .inner c s j z n =>
    [subAtom tree leaf c s j z.val (2 * n.val), subAtom tree leaf c s j z.val (2 * n.val + 1)]
  | .super c s =>
    [subAtom tree leaf c s 0 2 0, subAtom tree leaf c s 0 2 1, subAtom tree leaf c s 1 2 0,
      subAtom tree leaf c s 1 2 1]
  | .upper c z n => [topAtom tree leaf c z.val (2 * n.val), topAtom tree leaf c z.val (2 * n.val + 1)]

/-- The height of a node in the order of the hashes. -/
def Node.rank : Node T → ℕ
  | .prf _ _ _ _ _ => 0
  | .step _ _ _ _ _ position => position.val + 1
  | .leaf _ _ _ _ => 5
  | .inner _ _ _ z _ => 6 + z.val
  | .super _ _ => 8
  | .upper _ z _ => 9 + z.val

variable {tree leaf}

theorem rank_chainAtom {c : Fin T} {s : Fin 16} {j : Fin 2} {e : Fin 8} {i : Fin 6}
    {position : ℕ} {x : Fin trees × Fin leaves × Node T} {h : Fin 2}
    (hx : chainAtom tree leaf c s j e i position = .half x h) : x.2.2.rank ≤ position := by
  cases position with
  | zero =>
    simp only [chainAtom, Atom.half.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Node.rank]
  | succ q =>
    simp only [chainAtom] at hx
    split at hx
    · simp only [Atom.half.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      simp [Node.rank]
    · exact absurd hx (by simp)

theorem rank_subAtom {c : Fin T} {s : Fin 16} {j : Fin 2} {z n : ℕ}
    {x : Fin trees × Fin leaves × Node T} {h : Fin 2}
    (hx : subAtom tree leaf c s j z n = .half x h) : x.2.2.rank = 5 + z := by
  cases z with
  | zero =>
    simp only [subAtom] at hx
    split at hx
    · simp only [Atom.half.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      simp [Node.rank]
    · exact absurd hx (by simp)
  | succ z =>
    simp only [subAtom] at hx
    split at hx
    · simp only [Atom.half.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      simp only [Node.rank]
      omega
    · exact absurd hx (by simp)

theorem rank_topAtom {c : Fin T} {z n : ℕ} {x : Fin trees × Fin leaves × Node T} {h : Fin 2}
    (hx : topAtom tree leaf c z n = .half x h) : x.2.2.rank = 8 + z := by
  cases z with
  | zero =>
    simp only [topAtom] at hx
    split at hx
    · simp only [Atom.half.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      simp [Node.rank]
    · exact absurd hx (by simp)
  | succ z =>
    simp only [topAtom] at hx
    split at hx
    · simp only [Atom.half.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      simp only [Node.rank]
      omega
    · exact absurd hx (by simp)

/-- The halves of the key of an instance: the two nodes of level 3 of every tree. -/
def keyHalves (T : ℕ) (tree : Fin trees) (leaf : Fin leaves) :
    List ((Fin trees × Fin leaves × Node T) × Fin 2) :=
  (List.finRange T).flatMap fun c =>
    [((tree, leaf, .upper c ⟨2, by decide⟩ ⟨0, by decide⟩), (0 : Fin 2)),
      ((tree, leaf, .upper c ⟨2, by decide⟩ ⟨1, by decide⟩), 0)]

theorem length_flatMap_pair {α β : Type} (l : List α) (a b : α → β) :
    (l.flatMap fun c => [a c, b c]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-! ## The shape -/

/-- **The shape of the forest**: the hashes of its instances under one key. The key of a forest
of one tree is as long as the payload of a call of the message digest, so the forest has two
trees or more. -/
def shape (hv : Valid T) (hT : T ≠ 1) (htrees : trees ≤ 2 ^ 96) (hleaves : leaves ≤ 2 ^ 32) :
    Shape trees leaves where
  Idx := Fin trees × Fin leaves × Node T
  addr := fun i => i.2.2.addr i.1.val i.2.1.val
  fits := fun i => Node.addr_fits hv.trees_le (lt_of_lt_of_le i.1.isLt htrees)
    (lt_of_lt_of_le i.2.1.isLt hleaves) i.2.2
  addr_injective := by
    rintro ⟨tree, leaf, n⟩ ⟨tree', leaf', n'⟩ h
    obtain ⟨h1, h2, h3⟩ := Node.addr_injective hv.trees_le h
    obtain rfl : tree = tree' := Fin.ext h1
    obtain rfl : leaf = leaf' := Fin.ext h2
    obtain rfl : n = n' := h3
    rfl
  kind_ne := by
    rintro ⟨tree, leaf, n⟩
    cases n <;>
      simp [Node.addr, address, chainAddress, subtreeAddress, treeAddress, instanceAddress]
  atoms := fun i => Node.atoms i.1 i.2.1 i.2.2
  rank := fun i => i.2.2.rank
  rankBound := 12
  rank_lt := by
    rintro ⟨tree, leaf, n⟩
    cases n with
    | prf c s j e t => simp [Node.rank]
    | step c s j e i position =>
      have := position.isLt
      simp only [Node.rank]
      omega
    | leaf c s j e => simp [Node.rank]
    | inner c s j z n =>
      have := z.isLt
      simp only [Node.rank]
      omega
    | super c s => simp [Node.rank]
    | upper c z n =>
      have := z.isLt
      simp only [Node.rank]
      omega
  rank_atoms := by
    rintro ⟨tree, leaf, n⟩ x h hmem
    cases n with
    | prf c s j e t => simp [Node.atoms] at hmem
    | step c s j e i position =>
      simp only [Node.atoms, List.mem_singleton] at hmem
      have := rank_chainAtom hmem.symm
      change x.2.2.rank < position.val + 1
      omega
    | leaf c s j e =>
      simp only [Node.atoms, List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      have := rank_chainAtom hi
      change x.2.2.rank < 5
      omega
    | inner c s j z n =>
      simp only [Node.atoms, List.mem_cons, List.not_mem_nil, or_false] at hmem
      change x.2.2.rank < 6 + z.val
      rcases hmem with hmem | hmem <;>
        (have := rank_subAtom hmem.symm
         omega)
    | super c s =>
      simp only [Node.atoms, List.mem_cons, List.not_mem_nil, or_false] at hmem
      change x.2.2.rank < 8
      rcases hmem with hmem | hmem | hmem | hmem <;>
        (have := rank_subAtom hmem.symm
         omega)
    | upper c z n =>
      simp only [Node.atoms, List.mem_cons, List.not_mem_nil, or_false] at hmem
      change x.2.2.rank < 9 + z.val
      rcases hmem with hmem | hmem <;>
        (have := rank_topAtom hmem.symm
         omega)
  length_ne := by
    rintro ⟨tree, leaf, n⟩
    have hc := fun c s j e i q =>
      Atom.length_of_isValue (isValue_chainAtom (T := T) tree leaf c s j e i q)
    have hs := fun c s j z n => Atom.length_of_isValue (isValue_subAtom (T := T) tree leaf c s j z n)
    have ht := fun c z n => Atom.length_of_isValue (isValue_topAtom (T := T) tree leaf c z n)
    cases n with
    | prf c s j e t => simp [Node.atoms, Atom.length]
    | step c s j e i position => simp [Node.atoms, hc]
    | leaf c s j e =>
      have h : atomsLength (Node.atoms tree leaf (Node.leaf c s j e)) = 16 * 6 := by
        rw [atomsLength_eq_mul (n := 16)]
        · simp [Node.atoms]
        · intro atom hatom
          simp only [Node.atoms, List.mem_ofFn] at hatom
          obtain ⟨i, rfl⟩ := hatom
          exact hc c s j e i 4
      change atomsLength (Node.atoms tree leaf (Node.leaf c s j e)) ≠ 36 ∧ _ ≠ 45
      rw [h]
      omega
    | inner c s j z n => simp [Node.atoms, hs]
    | super c s => simp [Node.atoms, hs]
    | upper c z n => simp [Node.atoms, ht]
  keyHalves := keyHalves T
  keyLength := 32 * T
  length_keyHalves := fun tree leaf => by
    unfold keyHalves
    rw [length_flatMap_pair, List.length_finRange]
    omega
  keyLength_ne := by omega
  keyLength_pos := by
    have := hv.trees_pos
    omega
  atoms_half := by
    rintro ⟨tree, leaf, n⟩ hseed
    cases n with
    | prf c s j e t => exact absurd (by simp [Node.atoms]) hseed
    | step c s j e i position =>
      obtain ⟨b, h', hb⟩ := chainAtom_eq_half tree leaf c s j e i
        (position := position.val) (by have := position.isLt; omega)
      exact ⟨b, h', by simp [Node.atoms, hb]⟩
    | leaf c s j e =>
      obtain ⟨b, h', hb⟩ := chainAtom_eq_half tree leaf c s j e 0 (le_refl 4)
      refine ⟨b, h', ?_⟩
      rw [← hb]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
    | inner c s j z n =>
      have hz := z.isLt
      have hn : 2 * n.val < 2 ^ (3 - z.val) := by
        have h1 := n.isLt
        have h2 : 3 - z.val = 3 - (z.val + 1) + 1 := by omega
        rw [h2, pow_succ]
        omega
      obtain ⟨b, h', hb⟩ := subAtom_eq_half tree leaf c s j (z := z.val) (by omega) hn
      exact ⟨b, h', by simp [Node.atoms, hb]⟩
    | super c s =>
      obtain ⟨b, h', hb⟩ := subAtom_eq_half tree leaf c s 0 (z := 2) (n := 0) le_rfl
        (by norm_num)
      exact ⟨b, h', by simp [Node.atoms, hb]⟩
    | upper c z n =>
      have hz := z.isLt
      have hn : 2 * n.val < 2 ^ (4 - z.val) := by
        have h1 := n.isLt
        have h2 : 4 - z.val = 4 - (z.val + 1) + 1 := by omega
        rw [h2, pow_succ]
        omega
      obtain ⟨b, h', hb⟩ := topAtom_eq_half tree leaf c (z := z.val) (by omega) hn
      exact ⟨b, h', by simp [Node.atoms, hb]⟩
  aimed := fun _ => True

end Sphincs.LeanSphincs.Forest
