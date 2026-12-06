import Sphincs.Proof.Reduction.Atoms
import Sphincs.Proof.Correctness.Scheme
import Mathlib.Tactic.DeriveFintype

/-!
# The hash structure of a key

The nodes of one key of leanSphincs, with their addresses and the parts of their payloads:

* for every WOTS+C key of the hypertree, the derivations of its chain starts, the steps of its
  chains, the hash of its chain ends, and its encodings, one per counter;
* the nodes of every tree, the spine above the kept subtree of the top layer, and the
  surrogates;
* the nodes of the instances of the few-time signature, which are a parameter (`Shape`).

The tree of the top layer is described as if nothing were pruned up to the height of the kept
subtree: the key hashes that part at the kept position only, and the rest is never revealed.
-/

namespace Sphincs.LeanSphincs

/-- The tweakable hashes of the instances of a few-time signature under one key whose bottom
layer has `trees` trees of `leaves` leaves. -/
structure Shape (trees leaves : ℕ) where
  /-- The nodes. -/
  Idx : Type
  [fintype : Fintype Idx]
  [decEq : DecidableEq Idx]
  addr : Idx → Address
  fits : ∀ i, (addr i).Fits
  addr_injective : Function.Injective addr
  /-- The addresses are not those of the hypertree. -/
  kind_ne : ∀ i, (addr i).kind ≠ .wotsHash ∧ (addr i).kind ≠ .wotsPk ∧ (addr i).kind ≠ .tree ∧
    (addr i).kind ≠ .wotsPrf ∧ (addr i).kind ≠ .wotsEncoding ∧ (addr i).kind ≠ .surrogate
  /-- The parts of the payload of a node. -/
  atoms : Idx → List (Atom Idx)
  rank : Idx → ℕ
  rankBound : ℕ
  rank_lt : ∀ i, rank i < rankBound
  rank_atoms : ∀ i j h, Atom.half j h ∈ atoms i → rank j < rank i
  length_ne : ∀ i, atomsLength (atoms i) ≠ 36 ∧ atomsLength (atoms i) ≠ 45
  /-- The halves that make the key of the instance under a leaf of a tree. -/
  keyHalves : Fin trees → Fin leaves → List (Idx × Fin 2)
  /-- The length of the key of an instance. -/
  keyLength : ℕ
  length_keyHalves : ∀ tree leaf, 16 * (keyHalves tree leaf).length = keyLength
  /-- With its counter, a key is not as long as the payload of a call of the message digest. -/
  keyLength_ne : keyLength ≠ 32
  keyLength_pos : 0 < keyLength
  /-- A payload without the seed contains a half of a label. -/
  atoms_half : ∀ i, Atom.seed ∉ atoms i → ∃ j h, Atom.half j h ∈ atoms i
  /-- The nodes whose label a fresh answer under their address must not have. -/
  aimed : Idx → Prop

attribute [instance] Shape.fintype Shape.decEq

namespace Params

variable (p : Params)

/-- The bits of the number of a tree of layer `j`. -/
def treeBits (j : ℕ) : ℕ := p.totalHeight - (p.heightBelow j + p.layerHeight j)

/-- The heights up to which the key hashes the nodes of a tree of layer `j` at their addresses:
all of them below the top layer, those of the kept subtree in the top layer. -/
def nodeHeight (j : ℕ) : ℕ := if j + 1 = p.layers then p.keptTopHeight else p.layerHeight j

variable {p}

theorem nodeHeight_top {j : ℕ} (hj : j + 1 = p.layers) : p.nodeHeight j = p.keptTopHeight :=
  if_pos hj

theorem nodeHeight_lower {j : ℕ} (hj : j + 1 ≠ p.layers) : p.nodeHeight j = p.layerHeight j :=
  if_neg hj

theorem Valid.layers_le (hp : p.Valid) : p.layers ≤ 32 := by
  by_cases h : 1 < p.layers
  · have h1 := hp.lowerHeight_pos h
    calc p.layers = 1 * p.layers := (Nat.one_mul _).symm
      _ ≤ p.lowerHeight * p.layers := Nat.mul_le_mul_right _ h1
      _ ≤ p.totalHeight := hp.lower_le
      _ ≤ 32 := hp.totalHeight_le
  · omega

theorem Valid.layerHeight_le (hp : p.Valid) (j : ℕ) : p.layerHeight j ≤ p.totalHeight := by
  unfold layerHeight topHeight
  split
  · exact Nat.sub_le _ _
  · exact (Nat.le_mul_of_pos_right _ hp.layers_pos).trans hp.lower_le

theorem Valid.nodeHeight_le (hp : p.Valid) (j : ℕ) : p.nodeHeight j ≤ p.layerHeight j := by
  unfold nodeHeight layerHeight
  split
  · exact hp.keptTopHeight_le
  · exact le_rfl

theorem Valid.chains_le (hp : p.Valid) : p.chains ≤ 128 := by
  have h := hp.chains_mul
  have hw := hp.winternitzBits_pos
  calc p.chains = p.chains * 1 := (Nat.mul_one _).symm
    _ ≤ p.chains * p.winternitzBits := Nat.mul_le_mul_left _ hw
    _ = 128 := h

theorem Valid.chainLength_le (hp : p.Valid) : p.chainLength ≤ 2 ^ 8 :=
  Nat.pow_le_pow_right (by norm_num) (Nat.le_of_dvd (by norm_num) hp.winternitzBits_dvd)

theorem Valid.chains_pos (hp : p.Valid) : 0 < p.chains := by
  have h := hp.chains_mul
  rcases Nat.eq_zero_or_pos p.chains with h0 | h0
  · rw [h0] at h
    simp at h
  · exact h0

theorem Valid.chains_even (hp : p.Valid) : p.chains % 2 = 0 := by
  have h := hp.chains_mul
  have hd := hp.winternitzBits_dvd
  have hw : p.winternitzBits ≤ 8 := Nat.le_of_dvd (by norm_num) hd
  have hpos := hp.winternitzBits_pos
  generalize p.winternitzBits = w at *
  generalize p.chains = c at *
  interval_cases w <;> omega

/-- The trees of the layer below a layer: one for every leaf of the layer. -/
theorem Valid.treeBits_pred (hp : p.Valid) {l : ℕ} (hl : l < p.layers) (h0 : l ≠ 0) :
    p.treeBits (l - 1) = p.layerHeight l + p.treeBits l := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := hp.lower_le
  have hm : ¬ (m + 1 = p.layers) := by omega
  unfold treeBits heightBelow layerHeight topHeight
  rw [Nat.add_sub_cancel, if_neg hm]
  by_cases htop : m + 1 + 1 = p.layers
  · rw [if_pos htop]
    rw [← htop] at h1 ⊢
    rw [Nat.add_sub_cancel]
    rw [Nat.mul_succ, Nat.mul_succ] at h1
    rw [Nat.mul_succ]
    omega
  · rw [if_neg htop]
    have h2 : p.lowerHeight * (m + 1 + 1) ≤ p.lowerHeight * p.layers :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at h2
    rw [Nat.mul_succ]
    omega

/-- The kept subtree is one of `2^(h - b)` nodes of its height in the top layer. -/
theorem Valid.top_sub_kept (hp : p.Valid) :
    p.topHeight - p.keptTopHeight = p.totalHeight - p.keptHeight := by
  have h1 := hp.below_le_kept
  have h2 := hp.kept_le
  unfold topHeight keptTopHeight
  omega

end Params

variable (p : Params)

/-- A WOTS+C key of the hypertree: a leaf of a tree of a layer. -/
structure KeyAt where
  layer : Fin p.layers
  tree : Fin (2 ^ p.treeBits layer.val)
  leaf : Fin (2 ^ p.layerHeight layer.val)
deriving DecidableEq, Fintype

/-- The nodes of the hypertree of one key. -/
inductive HNode where
  /-- Derivation `t` of the chain starts of a key. -/
  | wprf (key : KeyAt p) (t : Fin (p.chains / 2))
  /-- The step that leaves position `position` of chain `i`. -/
  | step (key : KeyAt p) (i : Fin p.chains) (position : Fin (p.chainLength - 1))
  /-- The hash of the chain ends: the leaf of the key. -/
  | wpk (key : KeyAt p)
  /-- The encoding of the message of the key with a counter. -/
  | enc (key : KeyAt p) (counter : Counter)
  /-- Node `index` at height `z + 1` of a tree. -/
  | node (layer : Fin p.layers) (tree : Fin (2 ^ p.treeBits layer.val))
      (z : Fin (p.nodeHeight layer.val))
      (index : Fin (2 ^ (p.layerHeight layer.val - (z.val + 1))))
  /-- The node `s + 1` levels above the root of the kept subtree. -/
  | spine (s : Fin (p.topHeight - p.keptTopHeight))
  /-- The surrogate at a height of the top layer. -/
  | sur (height : Fin (p.topHeight + 1))
deriving DecidableEq, Fintype

variable {p}

theorem KeyAt.eq_of_val {a b : KeyAt p} (hlayer : a.layer.val = b.layer.val)
    (htree : a.tree.val = b.tree.val) (hleaf : a.leaf.val = b.leaf.val) : a = b := by
  obtain ⟨la, ta, fa⟩ := a
  obtain ⟨lb, tb, fb⟩ := b
  obtain rfl : la = lb := Fin.ext hlayer
  obtain rfl : ta = tb := Fin.ext htree
  obtain rfl : fa = fb := Fin.ext hleaf
  rfl

theorem HNode.node_eq_of_val {la lb : Fin p.layers} {ta : Fin (2 ^ p.treeBits la.val)}
    {tb : Fin (2 ^ p.treeBits lb.val)} {za : Fin (p.nodeHeight la.val)}
    {zb : Fin (p.nodeHeight lb.val)} {ia : Fin (2 ^ (p.layerHeight la.val - (za.val + 1)))}
    {ib : Fin (2 ^ (p.layerHeight lb.val - (zb.val + 1)))} (hlayer : la.val = lb.val)
    (htree : ta.val = tb.val) (hz : za.val = zb.val) (hindex : ia.val = ib.val) :
    HNode.node la ta za ia = HNode.node lb tb zb ib := by
  obtain rfl : la = lb := Fin.ext hlayer
  obtain rfl : ta = tb := Fin.ext htree
  obtain rfl : za = zb := Fin.ext hz
  obtain rfl : ia = ib := Fin.ext hindex
  rfl

/-- The address of a node of the hypertree. -/
def HNode.addr (P : Digest) : HNode p → Address
  | .wprf key t =>
    { WotsC.address key.layer.val key.tree.val key.leaf.val .wotsPrf with
      chainOrHeight := 2 * t.val }
  | .step key i position =>
    { WotsC.address key.layer.val key.tree.val key.leaf.val .wotsHash with
      chainOrHeight := i.val, hashOrIndex := position.val }
  | .wpk key => WotsC.address key.layer.val key.tree.val key.leaf.val .wotsPk
  | .enc key _ => WotsC.address key.layer.val key.tree.val key.leaf.val .wotsEncoding
  | .node layer tree z index => Merkle.nodeAddress layer.val tree.val (z.val + 1) index.val
  | .spine s =>
    Merkle.nodeAddress (p.layers - 1) 0 (p.keptTopHeight + s.val + 1)
      (Merkle.keptPosition p P / 2 ^ s.val / 2)
  | .sur height => { kind := .surrogate, chainOrHeight := height.val }

theorem keptPosition_lt (hp : p.Valid) (P : Digest) : Merkle.keptPosition p P < 2 ^ 32 :=
  (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans hp.totalHeight_le))

theorem HNode.fits (hp : p.Valid) (P : Digest) (b : HNode p) : (b.addr P).Fits := by
  have hlayers := hp.layers_le
  have hchains := hp.chains_le
  have hlength := hp.chainLength_le
  have htotal := hp.totalHeight_le
  have hkey : ∀ key : KeyAt p, key.layer.val < 2 ^ 32 ∧ key.tree.val < 2 ^ 96 ∧
      key.leaf.val < 2 ^ 32 := by
    intro key
    refine ⟨by have := key.layer.isLt; omega, key.tree.isLt.trans_le ?_, key.leaf.isLt.trans_le ?_⟩
    · exact Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans (by omega))
    · exact Nat.pow_le_pow_right (by norm_num) ((hp.layerHeight_le _).trans htotal)
  cases b with
  | wprf key t =>
    obtain ⟨h1, h2, h3⟩ := hkey key
    have := t.isLt
    exact ⟨h1, h2, h3, by simp only [HNode.addr]; omega, by simp [HNode.addr, WotsC.address]⟩
  | step key i position =>
    obtain ⟨h1, h2, h3⟩ := hkey key
    have := i.isLt
    have := position.isLt
    exact ⟨h1, h2, h3, by simp only [HNode.addr]; omega, by simp only [HNode.addr]; omega⟩
  | wpk key =>
    obtain ⟨h1, h2, h3⟩ := hkey key
    exact ⟨h1, h2, h3, by simp [HNode.addr, WotsC.address], by simp [HNode.addr, WotsC.address]⟩
  | enc key counter =>
    obtain ⟨h1, h2, h3⟩ := hkey key
    exact ⟨h1, h2, h3, by simp [HNode.addr, WotsC.address], by simp [HNode.addr, WotsC.address]⟩
  | node layer tree z index =>
    have hz := z.isLt
    have hn := hp.nodeHeight_le layer.val
    have hl := hp.layerHeight_le layer.val
    refine ⟨by have := layer.isLt; simp only [HNode.addr, Merkle.nodeAddress]; omega, ?_,
      by simp [HNode.addr, Merkle.nodeAddress],
      by simp only [HNode.addr, Merkle.nodeAddress]; omega, ?_⟩
    · exact tree.isLt.trans_le
        (Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans (by omega)))
    · exact index.isLt.trans_le
        (Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans (by omega)))
  | spine s =>
    have hs := s.isLt
    have htop : p.topHeight ≤ p.totalHeight := Nat.sub_le _ _
    refine ⟨by simp only [HNode.addr, Merkle.nodeAddress]; omega,
      by simp [HNode.addr, Merkle.nodeAddress], by simp [HNode.addr, Merkle.nodeAddress],
      by simp only [HNode.addr, Merkle.nodeAddress]; omega, ?_⟩
    exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
      (keptPosition_lt hp P)
  | sur height =>
    have hh := height.isLt
    have htop : p.topHeight ≤ p.totalHeight := Nat.sub_le _ _
    exact ⟨by simp [HNode.addr], by simp [HNode.addr], by simp [HNode.addr],
      by simp only [HNode.addr]; omega, by simp [HNode.addr]⟩

/-- Nodes with the same address are the same node, or encodings of the same key. -/
theorem HNode.eq_of_addr_eq {P : Digest} {a b : HNode p} (h : a.addr P = b.addr P) :
    a = b ∨ ∃ key c c', a = .enc key c ∧ b = .enc key c' := by
  have hl := congrArg Address.layer h
  have ht := congrArg Address.tree h
  have hk := congrArg Address.keyPair h
  have hc := congrArg Address.chainOrHeight h
  have hi := congrArg Address.hashOrIndex h
  have hkind := congrArg Address.kind h
  cases a <;> cases b <;>
    try (simp [HNode.addr, WotsC.address, Merkle.nodeAddress] at hkind; done)
  case wprf.wprf key t key' t' =>
    dsimp only [HNode.addr, WotsC.address] at hl ht hk hc
    obtain rfl := KeyAt.eq_of_val hl ht hk
    obtain rfl : t = t' := Fin.ext (by omega)
    exact Or.inl rfl
  case step.step key i position key' i' position' =>
    dsimp only [HNode.addr, WotsC.address] at hl ht hk hc hi
    obtain rfl := KeyAt.eq_of_val hl ht hk
    obtain rfl : i = i' := Fin.ext hc
    obtain rfl : position = position' := Fin.ext hi
    exact Or.inl rfl
  case wpk.wpk key key' =>
    dsimp only [HNode.addr, WotsC.address] at hl ht hk
    obtain rfl := KeyAt.eq_of_val hl ht hk
    exact Or.inl rfl
  case enc.enc key c key' c' =>
    dsimp only [HNode.addr, WotsC.address] at hl ht hk
    obtain rfl := KeyAt.eq_of_val hl ht hk
    exact Or.inr ⟨key, c, c', rfl, rfl⟩
  case node.node layer tree z index layer' tree' z' index' =>
    dsimp only [HNode.addr, Merkle.nodeAddress] at hl ht hc hi
    exact Or.inl (HNode.node_eq_of_val hl ht (by omega) hi)
  case node.spine layer tree z index s =>
    dsimp only [HNode.addr, Merkle.nodeAddress] at hl hc
    exfalso
    have hlt := layer.isLt
    have hz : z.val < p.keptTopHeight :=
      lt_of_lt_of_eq z.isLt (Params.nodeHeight_top (by omega))
    omega
  case spine.node s layer tree z index =>
    dsimp only [HNode.addr, Merkle.nodeAddress] at hl hc
    exfalso
    have hlt := layer.isLt
    have hz : z.val < p.keptTopHeight :=
      lt_of_lt_of_eq z.isLt (Params.nodeHeight_top (by omega))
    omega
  case spine.spine s s' =>
    dsimp only [HNode.addr, Merkle.nodeAddress] at hc
    obtain rfl : s = s' := Fin.ext (by omega)
    exact Or.inl rfl
  case sur.sur height height' =>
    dsimp only [HNode.addr] at hc
    obtain rfl : height = height' := Fin.ext hc
    exact Or.inl rfl

/-! ## The nodes of a key -/

variable (p) in
/-- The nodes of one key: those of the hypertree and those of the instances. -/
abbrev Ix (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)) := HNode p ⊕ S.Idx

variable (p) {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}

/-- The 16 bytes that stand for a value outside the structure. -/
def noAtom : Atom (Ix p S) := .const (bytes 16 0)

/-- The value of chain `i` of a key at a position: a half of a derivation at position 0, the
label of the step below otherwise. -/
def chainAtom (key : KeyAt p) (i : Fin p.chains) : ℕ → Atom (Ix p S)
  | 0 =>
    if h : i.val / 2 < p.chains / 2 then
      .half (.inl (.wprf key ⟨i.val / 2, h⟩)) (if i.val % 2 = 0 then 0 else 1)
    else noAtom p
  | position + 1 =>
    if h : position < p.chainLength - 1 then .half (.inl (.step key i ⟨position, h⟩)) 0
    else noAtom p

/-- The leaf of a key. -/
def leafAtom (layer tree leaf : ℕ) : Atom (Ix p S) :=
  if h : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧ leaf < 2 ^ p.layerHeight layer then
    .half (.inl (.wpk ⟨⟨layer, h.1⟩, ⟨tree, h.2.1⟩, ⟨leaf, h.2.2⟩⟩)) 0
  else noAtom p

/-- Node `index` at a height of a tree. -/
def nodeAtom (layer tree : ℕ) : ℕ → ℕ → Atom (Ix p S)
  | 0, index => leafAtom p layer tree index
  | z + 1, index =>
    if h : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧ z < p.nodeHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) then
      .half (.inl (.node ⟨layer, h.1⟩ ⟨tree, h.2.1⟩ ⟨z, h.2.2.1⟩ ⟨index, h.2.2.2⟩)) 0
    else noAtom p

/-- The surrogate at a height. -/
def surAtom (height : ℕ) : Atom (Ix p S) :=
  if h : height < p.topHeight + 1 then .half (.inl (.sur ⟨height, h⟩)) 0 else noAtom p

/-- The node `steps` levels above the root of the kept subtree. -/
def spineAtom (P : Digest) : ℕ → Atom (Ix p S)
  | 0 => nodeAtom p (p.layers - 1) 0 p.keptTopHeight (Merkle.keptPosition p P)
  | s + 1 =>
    if h : s < p.topHeight - p.keptTopHeight then .half (.inl (.spine ⟨s, h⟩)) 0 else noAtom p

/-- What a key signs: the key of the instance at the bottom layer, the root of the tree below
at a layer above. -/
def messageAtoms (key : KeyAt p) : List (Atom (Ix p S)) :=
  if h : key.layer.val = 0 then
    (S.keyHalves ⟨key.tree.val, key.tree.isLt.trans_eq (congrArg (fun j => 2 ^ p.treeBits j) h)⟩
      ⟨key.leaf.val, key.leaf.isLt.trans_eq (congrArg (fun j => 2 ^ p.layerHeight j) h)⟩).map
      fun jh => .half (.inr jh.1) jh.2
  else
    [nodeAtom p (key.layer.val - 1)
      (2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val)
      (p.layerHeight (key.layer.val - 1)) 0]

/-- The parts of the payload of a node of the hypertree. -/
def HNode.atoms (P : Digest) : HNode p → List (Atom (Ix p S))
  | .wprf _ _ => [.seed]
  | .step key i position => [chainAtom p key i position.val]
  | .wpk key => List.ofFn fun i : Fin p.chains => chainAtom p key i (p.chainLength - 1)
  | .enc key counter => messageAtoms p key ++ [.const (bytesBE 4 counter.toNat)]
  | .node layer tree z index =>
    [nodeAtom p layer.val tree.val z.val (2 * index.val),
      nodeAtom p layer.val tree.val z.val (2 * index.val + 1)]
  | .spine s =>
    if Merkle.keptPosition p P / 2 ^ s.val % 2 = 0 then
      [spineAtom p P s.val, surAtom p (p.keptTopHeight + s.val)]
    else [surAtom p (p.keptTopHeight + s.val), spineAtom p P s.val]
  | .sur _ => [.seed]

variable (S)

/-- The parts of the payload of a node. -/
def ixAtoms (P : Digest) : Ix p S → List (Atom (Ix p S))
  | .inl node => node.atoms p P
  | .inr i => (S.atoms i).map (Atom.map Sum.inr)

/-- The address of a node. -/
def ixAddr (P : Digest) : Ix p S → Address
  | .inl node => node.addr P
  | .inr i => S.addr i

/-- The ranks of the nodes of a layer of the hypertree lie in a block of this size. -/
def rankBlock : ℕ := p.chainLength + (p.keptTopHeight + p.topHeight + p.lowerHeight) + 3

/-- A payload is made of labels of smaller rank. -/
def ixRank : Ix p S → ℕ
  | .inl (.wprf _ _) => 0
  | .inl (.sur _) => 0
  | .inl (.enc key _) => S.rankBound + key.layer.val * rankBlock p
  | .inl (.step key _ position) => S.rankBound + key.layer.val * rankBlock p + 1 + position.val
  | .inl (.wpk key) => S.rankBound + key.layer.val * rankBlock p + p.chainLength + 1
  | .inl (.node layer _ z _) => S.rankBound + layer.val * rankBlock p + p.chainLength + 2 + z.val
  | .inl (.spine s) => S.rankBound + p.layers * rankBlock p + s.val + 1
  | .inr i => S.rank i

/-! ## Lengths -/

variable {S}

theorem length_noAtom : (noAtom p : Atom (Ix p S)).length = 16 := by
  simp [noAtom, Atom.length, length_bytes]

theorem length_chainAtom (key : KeyAt p) (i : Fin p.chains) (position : ℕ) :
    (chainAtom p key i position : Atom (Ix p S)).length = 16 := by
  cases position <;> simp only [chainAtom] <;> split <;> rfl

theorem length_leafAtom (layer tree leaf : ℕ) :
    (leafAtom p layer tree leaf : Atom (Ix p S)).length = 16 := by
  unfold leafAtom
  split <;> rfl

theorem length_nodeAtom (layer tree height index : ℕ) :
    (nodeAtom p layer tree height index : Atom (Ix p S)).length = 16 := by
  cases height with
  | zero => exact length_leafAtom p layer tree index
  | succ z =>
    simp only [nodeAtom]
    split <;> rfl

theorem length_surAtom (height : ℕ) : (surAtom p height : Atom (Ix p S)).length = 16 := by
  unfold surAtom
  split <;> rfl

theorem length_spineAtom (P : Digest) (s : ℕ) :
    (spineAtom p P s : Atom (Ix p S)).length = 16 := by
  cases s with
  | zero => exact length_nodeAtom p _ _ _ _
  | succ s =>
    simp only [spineAtom]
    split <;> rfl

theorem atomsLength_messageAtoms (key : KeyAt p) :
    atomsLength (messageAtoms p key : List (Atom (Ix p S))) =
      if key.layer.val = 0 then S.keyLength else 16 := by
  unfold messageAtoms
  split
  · rw [atomsLength_eq_mul (n := 16), List.length_map, S.length_keyHalves]
    intro atom hatom
    obtain ⟨jh, -, rfl⟩ := List.mem_map.mp hatom
    rfl
  · rw [atomsLength_cons, atomsLength_nil, length_nodeAtom]

variable (S) in
theorem ixAtoms_length_ne (P : Digest) (i : Ix p S) :
    atomsLength (ixAtoms p S P i) ≠ 36 ∧ atomsLength (ixAtoms p S P i) ≠ 45 := by
  rcases i with b | i
  · cases b with
    | wprf key t => simp [ixAtoms, HNode.atoms, Atom.length]
    | step key i position => simp [ixAtoms, HNode.atoms, length_chainAtom]
    | wpk key =>
      have h : atomsLength (ixAtoms p S P (.inl (.wpk key))) = 16 * p.chains := by
        simp only [ixAtoms, HNode.atoms]
        rw [atomsLength_eq_mul (n := 16), List.length_ofFn]
        intro atom hatom
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hatom
        exact length_chainAtom p key i _
      rw [h]
      omega
    | enc key counter =>
      have h : atomsLength (ixAtoms p S P (.inl (.enc key counter))) =
          (if key.layer.val = 0 then S.keyLength else 16) + 4 := by
        simp [ixAtoms, HNode.atoms, atomsLength_messageAtoms, Atom.length, length_bytesBE]
      rw [h]
      have h16 := S.length_keyHalves
      have hne := S.keyLength_ne
      split
      · rename_i h0
        have := h16 ⟨key.tree.val, key.tree.isLt.trans_eq (congrArg (fun j => 2 ^ p.treeBits j) h0)⟩
          ⟨key.leaf.val, key.leaf.isLt.trans_eq (congrArg (fun j => 2 ^ p.layerHeight j) h0)⟩
        omega
      · omega
    | node layer tree z index => simp [ixAtoms, HNode.atoms, length_nodeAtom]
    | spine s =>
      simp only [ixAtoms, HNode.atoms]
      split <;> simp [length_spineAtom, length_surAtom]
    | sur height => simp [ixAtoms, HNode.atoms, Atom.length]
  · simp only [ixAtoms, atomsLength_map]
    exact S.length_ne i

/-! ## Ranks -/

theorem layerHeight_le_add (j : ℕ) : p.layerHeight j ≤ p.topHeight + p.lowerHeight := by
  unfold Params.layerHeight
  split <;> omega

theorem rank_chainAtom {key : KeyAt p} {i : Fin p.chains} {position : ℕ} {j : Ix p S}
    {h : Fin 2} (heq : chainAtom p key i position = Atom.half j h) :
    ixRank p S j < S.rankBound + key.layer.val * rankBlock p + 1 + position := by
  cases position with
  | zero =>
    simp only [chainAtom] at heq
    split at heq
    · obtain ⟨rfl, -⟩ := Atom.half.inj heq
      simp [ixRank]
    · exact absurd heq (by simp [noAtom])
  | succ q =>
    simp only [chainAtom] at heq
    split at heq
    · obtain ⟨rfl, -⟩ := Atom.half.inj heq
      simp only [ixRank]
      omega
    · exact absurd heq (by simp [noAtom])

theorem rank_leafAtom {layer tree leaf : ℕ} {j : Ix p S} {h : Fin 2}
    (heq : leafAtom p layer tree leaf = Atom.half j h) :
    layer < p.layers ∧ ixRank p S j = S.rankBound + layer * rankBlock p + p.chainLength + 1 := by
  unfold leafAtom at heq
  split at heq
  · rename_i hlt
    obtain ⟨rfl, -⟩ := Atom.half.inj heq
    exact ⟨hlt.1, rfl⟩
  · exact absurd heq (by simp [noAtom])

theorem rank_nodeAtom {layer tree height index : ℕ} {j : Ix p S} {h : Fin 2}
    (heq : nodeAtom p layer tree height index = Atom.half j h) :
    layer < p.layers ∧
      ixRank p S j = S.rankBound + layer * rankBlock p + p.chainLength + 1 + height := by
  cases height with
  | zero => exact rank_leafAtom p heq
  | succ z =>
    simp only [nodeAtom] at heq
    split at heq
    · rename_i hlt
      obtain ⟨rfl, -⟩ := Atom.half.inj heq
      refine ⟨hlt.1, ?_⟩
      simp only [ixRank]
      omega
    · exact absurd heq (by simp [noAtom])

theorem rank_surAtom {height : ℕ} {j : Ix p S} {h : Fin 2}
    (heq : surAtom p height = Atom.half j h) : ixRank p S j = 0 := by
  unfold surAtom at heq
  split at heq
  · obtain ⟨rfl, -⟩ := Atom.half.inj heq
    rfl
  · exact absurd heq (by simp [noAtom])

theorem mul_rankBlock {layer : ℕ} (h : layer < p.layers) :
    layer * rankBlock p + rankBlock p ≤ p.layers * rankBlock p := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem rank_spineAtom {P : Digest} {s : ℕ} {j : Ix p S} {h : Fin 2}
    (heq : spineAtom p P s = Atom.half j h) :
    ixRank p S j < S.rankBound + p.layers * rankBlock p + s + 1 := by
  cases s with
  | zero =>
    simp only [spineAtom] at heq
    obtain ⟨hlt, hrank⟩ := rank_nodeAtom p heq
    have := mul_rankBlock p hlt
    have hblock : rankBlock p = p.chainLength + (p.keptTopHeight + p.topHeight + p.lowerHeight) + 3 :=
      rfl
    omega
  | succ s =>
    simp only [spineAtom] at heq
    split at heq
    · obtain ⟨rfl, -⟩ := Atom.half.inj heq
      simp only [ixRank]
      omega
    · exact absurd heq (by simp [noAtom])

theorem rank_messageAtoms {key : KeyAt p} {j : Ix p S} {h : Fin 2}
    (hmem : Atom.half j h ∈ (messageAtoms p key : List (Atom (Ix p S)))) :
    ixRank p S j < S.rankBound + key.layer.val * rankBlock p := by
  unfold messageAtoms at hmem
  split at hmem
  · obtain ⟨jh, -, heq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, -⟩ := Atom.half.inj heq
    exact (S.rank_lt jh.1).trans_le (Nat.le_add_right _ _)
  · rename_i h0
    rw [List.mem_singleton] at hmem
    obtain ⟨hlt, hrank⟩ := rank_nodeAtom p hmem.symm
    have hle := layerHeight_le_add p (key.layer.val - 1)
    have hblock : rankBlock p = p.chainLength + (p.keptTopHeight + p.topHeight + p.lowerHeight) + 3 :=
      rfl
    have hmul : key.layer.val * rankBlock p = (key.layer.val - 1) * rankBlock p + rankBlock p := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega

variable (S) in
theorem ixRank_atoms (P : Digest) (i j : Ix p S) (h : Fin 2)
    (hmem : Atom.half j h ∈ ixAtoms p S P i) : ixRank p S j < ixRank p S i := by
  rcases i with b | i
  · cases b with
    | wprf key t => simp [ixAtoms, HNode.atoms] at hmem
    | step key i position =>
      simp only [ixAtoms, HNode.atoms, List.mem_singleton] at hmem
      have := rank_chainAtom p hmem.symm
      show ixRank p S j < S.rankBound + key.layer.val * rankBlock p + 1 + position.val
      omega
    | wpk key =>
      simp only [ixAtoms, HNode.atoms] at hmem
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
      have := rank_chainAtom p hi
      show ixRank p S j < S.rankBound + key.layer.val * rankBlock p + p.chainLength + 1
      omega
    | enc key counter =>
      simp only [ixAtoms, HNode.atoms, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact rank_messageAtoms p hmem
      · exact absurd hmem (by simp)
    | node layer tree z index =>
      simp only [ixAtoms, HNode.atoms, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem
      · have := (rank_nodeAtom p hmem.symm).2
        show ixRank p S j < S.rankBound + layer.val * rankBlock p + p.chainLength + 2 + z.val
        omega
      · have := (rank_nodeAtom p hmem.symm).2
        show ixRank p S j < S.rankBound + layer.val * rankBlock p + p.chainLength + 2 + z.val
        omega
    | spine s =>
      simp only [ixAtoms, HNode.atoms] at hmem
      have hspine : ∀ {j : Ix p S} {h : Fin 2}, spineAtom p P s.val = Atom.half j h →
          ixRank p S j < ixRank p S (.inl (.spine s)) := fun heq => rank_spineAtom p heq
      have hsur : ∀ {j : Ix p S} {h : Fin 2}, surAtom p (p.keptTopHeight + s.val) = Atom.half j h →
          ixRank p S j < ixRank p S (.inl (.spine s)) := by
        intro j h heq
        rw [rank_surAtom p heq]
        simp [ixRank]
      split at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | hmem
        · exact hspine hmem.symm
        · exact hsur hmem.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | hmem
        · exact hsur hmem.symm
        · exact hspine hmem.symm
    | sur height => simp [ixAtoms, HNode.atoms] at hmem
  · simp only [ixAtoms] at hmem
    obtain ⟨atom, hatom, heq⟩ := List.mem_map.mp hmem
    cases atom with
    | half j' h' =>
      obtain ⟨rfl, rfl⟩ := Atom.half.inj heq
      exact S.rank_atoms i j' h' hatom
    | seed => exact absurd heq (by simp [Atom.map])
    | const value => exact absurd heq (by simp [Atom.map])

/-! ## Nodes are told apart -/

/-- An address of the hypertree is not an address of an instance. -/
theorem HNode.addr_ne (P : Digest) (b : HNode p) (i : S.Idx) : b.addr P ≠ S.addr i := by
  intro h
  have hkind := congrArg Address.kind h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S.kind_ne i
  cases b <;> dsimp only [HNode.addr, WotsC.address, Merkle.nodeAddress] at hkind <;>
    first
    | exact h1 hkind.symm
    | exact h2 hkind.symm
    | exact h3 hkind.symm
    | exact h4 hkind.symm
    | exact h5 hkind.symm
    | exact h6 hkind.symm

variable (S) in
/-- The address and the payload of a node tell it apart. -/
theorem ix_node_inj (P : Digest) (seed seed' : Seed) (lab lab' : Ix p S → HashOutput)
    (i j : Ix p S) (haddr : ixAddr p S P i = ixAddr p S P j)
    (hpay : payOf (ixAtoms p S P i) seed lab = payOf (ixAtoms p S P j) seed' lab') : i = j := by
  rcases i with a | i <;> rcases j with b | j
  · rcases HNode.eq_of_addr_eq haddr with rfl | ⟨key, c, c', rfl, rfl⟩
    · rfl
    · simp only [ixAtoms, HNode.atoms, payOf_append] at hpay
      have hlast := (List.append_inj hpay (by rw [length_payOf, length_payOf])).2
      simp only [payOf_cons, payOf_nil, Atom.eval, List.append_nil] at hlast
      have hnat : c.toNat = c'.toNat := bytesBE_injective 4 c.isLt c'.isLt hlast
      obtain rfl : c = c' := BitVec.eq_of_toNat_eq hnat
      rfl
  · exact absurd haddr (HNode.addr_ne p P a j)
  · exact absurd haddr.symm (HNode.addr_ne p P b i)
  · exact congrArg Sum.inr (S.addr_injective haddr)

/-! ## What a fresh answer must not be -/

variable {p} in
/-- A fresh answer under the address of the node must not have the first half of its label: it
would collide with a hash of the key. At the height of the kept subtree, and for a key whose kept
subtree is one leaf, this holds at the kept position only. -/
def HNode.Collides (P : Digest) : HNode p → Prop
  | .step _ _ _ => True
  | .wpk key => ¬ (key.layer.val + 1 = p.layers ∧ p.keptTopHeight = 0 ∧
      key.leaf.val ≠ Merkle.keptPosition p P)
  | .node layer _ z index => ¬ (layer.val + 1 = p.layers ∧ z.val + 1 = p.keptTopHeight ∧
      index.val ≠ Merkle.keptPosition p P)
  | .spine _ => True
  | _ => False

/-- An address off the spine of the top layer at a height: a hash under it must not be the
surrogate of the height. -/
def OffSpine (P : Digest) (a : Address) (height : ℕ) : Prop :=
  (∃ z i, z + 1 = height ∧ p.keptTopHeight ≤ z + 1 ∧
      i ≠ Merkle.keptPosition p P / 2 ^ (z + 1 - p.keptTopHeight) ∧
      a = Merkle.nodeAddress (p.layers - 1) 0 (z + 1) i) ∨
    (height = 0 ∧ p.keptTopHeight = 0 ∧ ∃ leaf, leaf ≠ Merkle.keptPosition p P ∧
      a = WotsC.address (p.layers - 1) 0 leaf .wotsPk)

variable (S) in
/-- A fresh answer under the address must not have the first half of the label of the node. -/
def Aimed (P : Digest) (a : Address) : Ix p S → Prop
  | .inl b => (b.addr P = a ∧ b.Collides P) ∨
      ∃ height, b = .sur height ∧ OffSpine p P a height.val
  | .inr i => S.addr i = a ∧ S.aimed i

theorem offSpine_height_unique {P : Digest} {a : Address} {height height' : ℕ}
    (h : OffSpine p P a height) (h' : OffSpine p P a height') : height = height' := by
  rcases h with ⟨z, i, rfl, -, -, rfl⟩ | ⟨rfl, -, leaf, -, rfl⟩ <;>
    rcases h' with ⟨z', i', rfl, -, -, h'⟩ | ⟨rfl, -, leaf', -, h'⟩
  · exact congrArg Address.chainOrHeight h'
  · exact absurd (congrArg Address.kind h') (by simp [Merkle.nodeAddress, WotsC.address])
  · exact absurd (congrArg Address.kind h') (by simp [Merkle.nodeAddress, WotsC.address])
  · rfl

/-- The node at an address off the spine does not count for collisions. -/
theorem not_collides_of_offSpine {P : Digest} {a : Address} {height : ℕ} {b : HNode p}
    (hb : b.addr P = a) (hoff : OffSpine p P a height) : ¬ b.Collides P := by
  rcases hoff with ⟨z, i, rfl, hk, hne, rfl⟩ | ⟨rfl, hk0, leaf, hne, rfl⟩
  · have hkind := congrArg Address.kind hb
    have hl := congrArg Address.layer hb
    have hc := congrArg Address.chainOrHeight hb
    have hi := congrArg Address.hashOrIndex hb
    cases b <;> try (simp [HNode.addr, WotsC.address, Merkle.nodeAddress] at hkind; done)
    case node layer tree z' index =>
      dsimp only [HNode.addr, Merkle.nodeAddress] at hl hc hi
      have hlt := layer.isLt
      have hz : z'.val < p.keptTopHeight :=
        lt_of_lt_of_eq z'.isLt (Params.nodeHeight_top (by omega))
      have hsub : z + 1 - p.keptTopHeight = 0 := by omega
      rw [hsub, pow_zero, Nat.div_one] at hne
      intro hcol
      exact hcol ⟨by omega, by omega, by rw [hi]; exact hne⟩
    case spine s =>
      dsimp only [HNode.addr, Merkle.nodeAddress] at hc hi
      have hsub : z + 1 - p.keptTopHeight = s.val + 1 := by omega
      rw [hsub, pow_succ, ← Nat.div_div_eq_div_mul] at hne
      exact absurd hi.symm hne
  · have hkind := congrArg Address.kind hb
    have hl := congrArg Address.layer hb
    have hkp := congrArg Address.keyPair hb
    cases b <;> try (simp [HNode.addr, WotsC.address, Merkle.nodeAddress] at hkind; done)
    case wpk key =>
      dsimp only [HNode.addr, WotsC.address] at hl hkp
      have hlt := key.layer.isLt
      intro hcol
      exact hcol ⟨by omega, hk0, by rw [hkp]; exact hne⟩

variable (S) in
/-- At most one label is aimed at under an address. -/
theorem aimed_unique {P : Digest} {a : Address} {i j : Ix p S} (hi : Aimed p S P a i)
    (hj : Aimed p S P a j) : i = j := by
  rcases i with b | i <;> rcases j with b' | j
  · rcases hi with ⟨hb, hcol⟩ | ⟨height, rfl, hoff⟩ <;>
      rcases hj with ⟨hb', hcol'⟩ | ⟨height', rfl, hoff'⟩
    · rcases HNode.eq_of_addr_eq (hb.trans hb'.symm) with rfl | ⟨key, c, c', rfl, rfl⟩
      · rfl
      · exact absurd hcol (by simp [HNode.Collides])
    · exact absurd hcol (not_collides_of_offSpine p hb hoff')
    · exact absurd hcol' (not_collides_of_offSpine p hb' hoff)
    · obtain rfl : height = height' := Fin.ext (offSpine_height_unique p hoff hoff')
      rfl
  · exfalso
    rcases hi with ⟨hb, -⟩ | ⟨height, rfl, hoff⟩
    · exact HNode.addr_ne p P b j (hb.trans hj.1.symm)
    · obtain ⟨-, h2, h3, -, -, -⟩ := S.kind_ne j
      have hkind := congrArg Address.kind hj.1
      rcases hoff with ⟨z, i, -, -, -, rfl⟩ | ⟨-, -, leaf, -, rfl⟩
      · exact h3 hkind
      · exact h2 hkind
  · exfalso
    rcases hj with ⟨hb, -⟩ | ⟨height, rfl, hoff⟩
    · exact HNode.addr_ne p P b' i (hb.trans hi.1.symm)
    · obtain ⟨-, h2, h3, -, -, -⟩ := S.kind_ne i
      have hkind := congrArg Address.kind hi.1
      rcases hoff with ⟨z, i', -, -, -, rfl⟩ | ⟨-, -, leaf, -, rfl⟩
      · exact h3 hkind
      · exact h2 hkind
  · exact congrArg Sum.inr (S.addr_injective (hi.1.trans hj.1.symm))

open Classical in
variable (S) in
/-- The node whose label a fresh answer under an address must not have. -/
noncomputable def aim (P : Digest) (a : Address) : Option (Ix p S) :=
  if h : ∃ i, Aimed p S P a i then some h.choose else none

theorem aim_eq_some {P : Digest} {a : Address} {i : Ix p S} (h : Aimed p S P a i) :
    aim p S P a = some i := by
  have hex : ∃ i, Aimed p S P a i := ⟨i, h⟩
  rw [aim, dif_pos hex]
  exact congrArg some (aimed_unique p S hex.choose_spec h)

theorem aimed_of_aim {P : Digest} {a : Address} {i : Ix p S} (h : aim p S P a = some i) :
    Aimed p S P a i := by
  unfold aim at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · exact absurd h (by simp)

/-! ## Two users with the same parameter -/

variable (S) in
/-- Whether a node is the encoding of a message. -/
def isEnc : Ix p S → Bool
  | .inl (.enc _ _) => true
  | _ => false

variable (S) in
/-- The halves in which two users with the same parameter are asked to differ: those of the
nodes that are not encodings. -/
def sepSet : Finset (Ix p S × Fin 2) := Finset.univ.filter fun c => isEnc p S c.1 = false

variable {p} in
theorem mem_sepSet {j : Ix p S} {h : Fin 2} (hj : isEnc p S j = false) : (j, h) ∈ sepSet p S :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

variable {p} in
/-- The value of a chain at one of its positions is a half of a label. -/
theorem chainAtom_eq_half (hp : p.Valid) (key : KeyAt p) (i : Fin p.chains) {position : ℕ}
    (hpos : position ≤ p.chainLength - 1) :
    ∃ j h, (chainAtom p key i position : Atom (Ix p S)) = .half j h ∧ isEnc p S j = false := by
  cases position with
  | zero =>
    have heven := hp.chains_even
    have h : i.val / 2 < p.chains / 2 := by
      have := i.isLt
      omega
    exact ⟨.inl (.wprf key ⟨i.val / 2, h⟩), if i.val % 2 = 0 then 0 else 1,
      by simp only [chainAtom, dif_pos h], rfl⟩
  | succ q =>
    have h : q < p.chainLength - 1 := by omega
    exact ⟨.inl (.step key i ⟨q, h⟩), 0, by simp only [chainAtom, dif_pos h], rfl⟩

variable {p} in
/-- A node of a tree is a half of a label. -/
theorem nodeAtom_eq_half {layer tree height index : ℕ} (hlayer : layer < p.layers)
    (htree : tree < 2 ^ p.treeBits layer) (hheight : height ≤ p.nodeHeight layer)
    (hindex : index < 2 ^ (p.layerHeight layer - height)) :
    ∃ j h, (nodeAtom p layer tree height index : Atom (Ix p S)) = .half j h ∧
      isEnc p S j = false := by
  cases height with
  | zero =>
    have h : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧
        index < 2 ^ p.layerHeight layer := ⟨hlayer, htree, by simpa using hindex⟩
    exact ⟨.inl (.wpk ⟨⟨layer, h.1⟩, ⟨tree, h.2.1⟩, ⟨index, h.2.2⟩⟩), 0,
      by simp only [nodeAtom, leafAtom, dif_pos h], rfl⟩
  | succ z =>
    have h : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧ z < p.nodeHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) := ⟨hlayer, htree, by omega, hindex⟩
    exact ⟨.inl (.node ⟨layer, h.1⟩ ⟨tree, h.2.1⟩ ⟨z, h.2.2.1⟩ ⟨index, h.2.2.2⟩), 0,
      by simp only [nodeAtom, dif_pos h], rfl⟩

variable {p} in
/-- **A payload without the seed contains a half of a label of a node that is not an
encoding.** So two users with the same parameter who differ in these halves hash different
inputs at every node. -/
theorem ixAtoms_sep (hp : p.Valid) (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0))
    (P : Digest) (i : Ix p S) (hseed : Atom.seed ∉ ixAtoms p S P i) :
    ∃ j h, Atom.half j h ∈ ixAtoms p S P i ∧ (j, h) ∈ sepSet p S := by
  rcases i with b | i
  · cases b with
    | wprf key t => exact absurd (by simp [ixAtoms, HNode.atoms]) hseed
    | sur height => exact absurd (by simp [ixAtoms, HNode.atoms]) hseed
    | step key i position =>
      obtain ⟨j, h, hj, hne⟩ := chainAtom_eq_half (S := S) hp key i
        (position := position.val) (by have := position.isLt; omega)
      exact ⟨j, h, by simp [ixAtoms, HNode.atoms, hj], mem_sepSet hne⟩
    | wpk key =>
      obtain ⟨j, h, hj, hne⟩ := chainAtom_eq_half (S := S) hp key ⟨0, hp.chains_pos⟩
        (position := p.chainLength - 1) le_rfl
      refine ⟨j, h, ?_, mem_sepSet hne⟩
      rw [← hj]
      exact List.mem_ofFn.mpr ⟨⟨0, hp.chains_pos⟩, rfl⟩
    | enc key counter =>
      by_cases h0 : key.layer.val = 0
      · have hlen := S.length_keyHalves
          ⟨key.tree.val, key.tree.isLt.trans_eq (congrArg (fun j => 2 ^ p.treeBits j) h0)⟩
          ⟨key.leaf.val, key.leaf.isLt.trans_eq (congrArg (fun j => 2 ^ p.layerHeight j) h0)⟩
        have hpos := S.keyLength_pos
        obtain ⟨jh, hjh⟩ := List.exists_mem_of_length_pos (l := S.keyHalves
          ⟨key.tree.val, key.tree.isLt.trans_eq (congrArg (fun j => 2 ^ p.treeBits j) h0)⟩
          ⟨key.leaf.val, key.leaf.isLt.trans_eq (congrArg (fun j => 2 ^ p.layerHeight j) h0)⟩)
          (by omega)
        refine ⟨.inr jh.1, jh.2, ?_, mem_sepSet rfl⟩
        simp only [ixAtoms, HNode.atoms, messageAtoms, dif_pos h0]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨jh, hjh, rfl⟩)
      · have hlayer := key.layer.isLt
        have hbits := hp.treeBits_pred hlayer h0
        have htree : 2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val <
            2 ^ p.treeBits (key.layer.val - 1) := by
          rw [hbits, pow_add]
          have h1 := key.tree.isLt
          have h2 := key.leaf.isLt
          calc 2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val
              < 2 ^ p.layerHeight key.layer.val * key.tree.val +
                2 ^ p.layerHeight key.layer.val := by omega
            _ = 2 ^ p.layerHeight key.layer.val * (key.tree.val + 1) := by ring
            _ ≤ 2 ^ p.layerHeight key.layer.val * 2 ^ p.treeBits key.layer.val :=
              Nat.mul_le_mul_left _ h1
        obtain ⟨j, h, hj, hne⟩ := nodeAtom_eq_half (S := S) (p := p)
          (layer := key.layer.val - 1) (height := p.layerHeight (key.layer.val - 1))
          (index := 0) (by omega) htree
          (le_of_eq (Params.nodeHeight_lower (by omega)).symm) (by simp)
        refine ⟨j, h, ?_, mem_sepSet hne⟩
        simp only [ixAtoms, HNode.atoms, messageAtoms, dif_neg h0, hj]
        simp
    | node layer tree z index =>
      have hz := z.isLt
      have hn := hp.nodeHeight_le layer.val
      have hindex : 2 * index.val < 2 ^ (p.layerHeight layer.val - z.val) := by
        have h1 := index.isLt
        have h2 : p.layerHeight layer.val - z.val =
            p.layerHeight layer.val - (z.val + 1) + 1 := by omega
        rw [h2, pow_succ]
        omega
      obtain ⟨j, h, hj, hne⟩ := nodeAtom_eq_half (S := S) layer.isLt tree.isLt
        (height := z.val) (by omega) hindex
      exact ⟨j, h, by simp [ixAtoms, HNode.atoms, hj], mem_sepSet hne⟩
    | spine s =>
      have hs := s.isLt
      have h : p.keptTopHeight + s.val < p.topHeight + 1 := by omega
      refine ⟨.inl (.sur ⟨p.keptTopHeight + s.val, h⟩), 0, ?_, mem_sepSet rfl⟩
      have hsur : (surAtom p (p.keptTopHeight + s.val) : Atom (Ix p S)) =
          .half (.inl (.sur ⟨p.keptTopHeight + s.val, h⟩)) 0 := by
        simp only [surAtom, dif_pos h]
      simp only [ixAtoms, HNode.atoms]
      split <;> simp [hsur]
  · have hseed' : Atom.seed ∉ S.atoms i := fun hmem =>
      hseed (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    obtain ⟨j, h, hj⟩ := S.atoms_half i hseed'
    exact ⟨.inr j, h, List.mem_map.mpr ⟨_, hj, rfl⟩, mem_sepSet rfl⟩

/-! ## The layout -/

variable {p} in
theorem ixAddr_fits (hp : p.Valid) (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0))
    (P : Digest) (i : Ix p S) : (ixAddr p S P i).Fits := by
  rcases i with b | i
  · exact b.fits hp P
  · exact S.fits i

variable {p} in
/-- The layout of a key of leanSphincs with the few-time signature of a shape. -/
noncomputable def hypertree (hp : p.Valid) (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)) :
    Layout :=
  Layout.ofAtoms (Ix p S) (ixAddr p S) (ixAddr_fits hp S) (ixAtoms p S) (ixRank p S)
    (ixRank_atoms p S) (ix_node_inj p S) (ixAtoms_length_ne p S) (aim p S) (sepSet p S)
    (ixAtoms_sep hp S)

end Sphincs.LeanSphincs
