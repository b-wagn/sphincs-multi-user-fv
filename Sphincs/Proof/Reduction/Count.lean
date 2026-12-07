import Sphincs.Proof.Reduction.ForsShape
import Sphincs.Proof.Reduction.ForestShape

/-!
# The number of hashes of a key

The bound on the tables in which two users with the same parameter are not told apart counts
the hashes of one key. A key has `keyCount` WOTS+C keys, `2^h` under one layer and fewer than
`2^(h+1)` under any number of layers; each has `2^32` encodings, one per counter, and fewer than
`2^15` other hashes. With the hashes of the trees and of the instances of the few-time
signature, a key has at most `Params.hashes` hashes (`count_le`): about `2^(h+32)` under one
layer, and fewer than `2^(h+35)` for every valid key (`Params.Valid.hashes_le`).
-/

namespace Sphincs.LeanSphincs

variable {p : Params}

/-- The powers of two below `2^H` add up to at most `2^H`. -/
theorem sum_pow_sub_le {n H : ℕ} (hn : n ≤ H) : ∑ z : Fin n, 2 ^ (H - (z.val + 1)) ≤ 2 ^ H := by
  rcases Nat.eq_zero_or_pos H with h0 | h0
  · subst h0
    obtain rfl : n = 0 := by omega
    simp
  · calc ∑ z : Fin n, 2 ^ (H - (z.val + 1))
        ≤ ∑ z : Fin n, 2 ^ (H - 1) / 2 ^ z.val := Finset.sum_le_sum fun z _ => by
          rw [Nat.pow_div (by have := z.isLt; omega) (by norm_num)]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = ∑ z ∈ Finset.range n, 2 ^ (H - 1) / 2 ^ z :=
          Fin.sum_univ_eq_sum_range (fun z => 2 ^ (H - 1) / 2 ^ z) n
      _ ≤ 2 ^ (H - 1) * 2 / (2 - 1) := Nat.geom_sum_le (by norm_num) _ _
      _ = 2 ^ H := by
          rw [show 2 - 1 = 1 from rfl, Nat.div_one, ← pow_succ]
          congr 1
          omega

/-! ## The WOTS+C keys -/

/-- The index of a WOTS+C key of layer `l` has at most `h - l` bits. -/
theorem Params.Valid.keyBits_le (hp : p.Valid) {l : ℕ} (hl : l < p.layers) :
    p.treeBits l + p.layerHeight l + l ≤ p.totalHeight := by
  have hlow := hp.lower_le
  have hmul : p.lowerHeight * (l + 1) ≤ p.lowerHeight * p.layers :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hmul
  have hl' : l ≤ p.lowerHeight * l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0]
      exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_left _ (hp.lowerHeight_pos (by omega))
  unfold Params.treeBits Params.heightBelow Params.layerHeight Params.topHeight
  split_ifs with htop
  · have hd : p.layers - 1 = l := by omega
    rw [hd]
    omega
  · omega

/-- The WOTS+C keys of a key, one for every leaf of every layer: `2^h` under one layer. -/
def Params.keyCount (p : Params) : ℕ :=
  ∑ l : Fin p.layers, 2 ^ p.treeBits l * 2 ^ p.layerHeight l

theorem card_keyAt (p : Params) : Fintype.card (KeyAt p) = p.keyCount := by
  unfold instFintypeKeyAt Params.keyCount
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- **A key of total height `h` has at most `2^(h+1)` WOTS+C keys.** -/
theorem card_keyAt_le (hp : p.Valid) : Fintype.card (KeyAt p) ≤ 2 ^ (p.totalHeight + 1) := by
  rw [card_keyAt]
  unfold Params.keyCount
  calc ∑ l : Fin p.layers, 2 ^ p.treeBits l * 2 ^ p.layerHeight l
      ≤ ∑ l : Fin p.layers, 2 ^ p.totalHeight / 2 ^ l.val := Finset.sum_le_sum fun l _ => by
        have hb := hp.keyBits_le l.isLt
        rw [← pow_add, Nat.pow_div (by omega) (by norm_num)]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = ∑ l ∈ Finset.range p.layers, 2 ^ p.totalHeight / 2 ^ l :=
        Fin.sum_univ_eq_sum_range (fun l => 2 ^ p.totalHeight / 2 ^ l) p.layers
    _ ≤ 2 ^ p.totalHeight * 2 / (2 - 1) := Nat.geom_sum_le (by norm_num) _ _
    _ = 2 ^ (p.totalHeight + 1) := by
        rw [show 2 - 1 = 1 from rfl, Nat.div_one, ← pow_succ]

/-! ## The hashes of the hypertree -/

/-- **The hypertree of a key has at most `2^32 + 32706` hashes per WOTS+C key, and 65.** -/
theorem card_hnode_le_keyCount (hp : p.Valid) :
    Fintype.card (HNode p) ≤ p.keyCount * (2 ^ 32 + 32706) + 65 := by
  rw [← card_keyAt]
  have htree : ∑ x : Fin p.layers, 2 ^ p.treeBits x.val *
      ∑ z : Fin (p.nodeHeight x.val), 2 ^ (p.layerHeight x.val - (z.val + 1)) ≤
      Fintype.card (KeyAt p) := by
    rw [card_keyAt]
    unfold Params.keyCount
    exact Finset.sum_le_sum fun x _ =>
      Nat.mul_le_mul_left _ (sum_pow_sub_le (hp.nodeHeight_le x.val))
  have hchains := hp.chains_le
  have hlen := hp.chainLength_le
  have htop : p.topHeight ≤ 32 := by
    have := hp.totalHeight_le
    unfold Params.topHeight
    omega
  have h1 : Fintype.card (KeyAt p) * (p.chains / 2) ≤ Fintype.card (KeyAt p) * 64 :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (KeyAt p) * (p.chains * (p.chainLength - 1)) ≤
      Fintype.card (KeyAt p) * (128 * 255) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hchains (by omega))
  unfold instFintypeHNode
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [show Fintype.card Counter = 2 ^ 32 from Fintype.card_bitVec 32]
  omega

/-! ## The halves that tell two users apart -/

/-- The halves in which two users with the same parameter are asked to differ, and the
encodings: two for every hash of the key. -/
theorem card_sepSet_add_le (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)) :
    (sepSet p S).card + 2 * (Fintype.card (KeyAt p) * 2 ^ 32) ≤ 2 * Fintype.card (Ix p S) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Ix p S × Fin 2))) (fun c => isEnc p S c.1 = false)
  have henc : Fintype.card (KeyAt p × Counter × Fin 2) ≤
      (Finset.univ.filter fun c : Ix p S × Fin 2 => ¬ isEnc p S c.1 = false).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun x => ((Sum.inl (HNode.enc x.1 x.2.1) : Ix p S), x.2.2)) (fun x _ => ?_)
      fun x _ y _ hxy => ?_
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isEnc]⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      have h3 := Sum.inl.inj h1
      injection h3 with h4 h5
      exact Prod.ext h4 (Prod.ext h5 h2)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card Counter = 2 ^ 32 from Fintype.card_bitVec 32] at henc
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
  unfold sepSet
  omega

/-- A bound on the hashes of a key whose few-time signature has at most `nodes` hashes per
instance: `2^32 + 32706` per WOTS+C key, 65, and `nodes` per instance. -/
def Params.hashes (p : Params) (nodes : ℕ) : ℕ :=
  p.keyCount * (2 ^ 32 + 32706) + 65 + 2 ^ p.totalHeight * nodes

/-- **What the bound counts is at most twice the hashes of a key, and 2**: the halves in which
two users are asked to differ, the two halves of every encoding, and the two seeds. -/
theorem count_le (hp : p.Valid) (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)) {nodes : ℕ}
    (hS : Fintype.card S.Idx ≤ 2 ^ p.totalHeight * nodes) :
    2 + (sepSet p S).card + 2 * (Fintype.card (KeyAt p) * 2 ^ 32) ≤ 2 * p.hashes nodes + 2 := by
  have h1 := card_sepSet_add_le (p := p) S
  have h2 := card_hnode_le_keyCount hp
  have h3 : Fintype.card (Ix p S) = Fintype.card (HNode p) + Fintype.card S.Idx :=
    Fintype.card_sum
  unfold Params.hashes
  omega

/-- **Every valid key has fewer than `2^(h+35)` hashes**, for a few-time signature with at most
`3 · 2^32 + 1` hashes per instance. -/
theorem Params.Valid.hashes_le (hp : p.Valid) {nodes : ℕ} (hn : nodes ≤ 3 * 2 ^ 32 + 1) :
    2 * p.hashes nodes + 2 ≤ 2 ^ (p.totalHeight + 36) := by
  have hK := card_keyAt_le hp
  rw [card_keyAt] at hK
  have h3 : p.keyCount * (2 ^ 32 + 32706) ≤ 2 ^ (p.totalHeight + 1) * (2 ^ 32 + 32706) :=
    Nat.mul_le_mul_right _ hK
  have h4 : 2 ^ p.totalHeight * nodes ≤ 2 ^ p.totalHeight * (3 * 2 ^ 32 + 1) :=
    Nat.mul_le_mul_left _ hn
  have e1 : 2 ^ (p.totalHeight + 1) = 2 * 2 ^ p.totalHeight := by rw [pow_succ, mul_comm]
  have e36 : 2 ^ (p.totalHeight + 36) = 2 ^ 36 * 2 ^ p.totalHeight := by rw [pow_add, mul_comm]
  have hpos : 1 ≤ 2 ^ p.totalHeight := Nat.one_le_two_pow
  rw [e1] at h3
  rw [e36]
  unfold Params.hashes
  omega

/-- The instances of a few-time signature under a key: at most `2^h`. -/
theorem Params.Valid.instances_le (hp : p.Valid) :
    2 ^ p.treeBits 0 * 2 ^ p.layerHeight 0 ≤ 2 ^ p.totalHeight := by
  have hbits := hp.keyBits_le hp.layers_pos
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## The hashes of FORS -/

/-- An instance of FORS has at most `3 k 2^a + 1` hashes. -/
theorem Fors.card_node_le (k a : ℕ) : Fintype.card (Fors.Node k a) ≤ 3 * (k * 2 ^ a) + 1 := by
  have hsum : ∑ x : Fin (a + 1), 2 ^ (a - x.val) ≤ 2 ^ (a + 1) := by
    have h := sum_pow_sub_le (n := a + 1) (H := a + 1) le_rfl
    simpa [Nat.add_sub_add_right] using h
  have hhalf : k * 2 ^ (a - 1) ≤ k * 2 ^ a :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfull : k * ∑ x : Fin (a + 1), 2 ^ (a - x.val) ≤ k * 2 ^ (a + 1) :=
    Nat.mul_le_mul_left _ hsum
  have h2 : k * 2 ^ (a + 1) = 2 * (k * 2 ^ a) := by
    rw [pow_succ]
    ring
  unfold Fors.instFintypeNode
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_unit]
  omega

theorem Fors.card_shape_idx_le (hp : p.Valid) {k a : ℕ} (hv : Fors.Valid k a)
    (htrees : 2 ^ p.treeBits 0 ≤ 2 ^ 96) (hleaves : 2 ^ p.layerHeight 0 ≤ 2 ^ 32) :
    Fintype.card (Fors.shape hv htrees hleaves).Idx ≤
      2 ^ p.totalHeight * (3 * (k * 2 ^ a) + 1) := by
  show Fintype.card (Fin (2 ^ p.treeBits 0) × Fin (2 ^ p.layerHeight 0) × Fors.Node k a) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
  exact Nat.mul_le_mul hp.instances_le (Fors.card_node_le k a)

/-! ## The hashes of the forest -/

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
/-- An instance of the forest has at most `59120` hashes. -/
theorem Forest.card_node_le {T : ℕ} (hv : Forest.Valid T) :
    Fintype.card (Forest.Node T) ≤ 59120 := by
  have hT := hv.trees_le
  unfold Forest.instFintypeNode
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num
  omega

theorem Forest.card_shape_idx_le (hp : p.Valid) {T : ℕ} (hv : Forest.Valid T) (hT : T ≠ 1)
    (htrees : 2 ^ p.treeBits 0 ≤ 2 ^ 96) (hleaves : 2 ^ p.layerHeight 0 ≤ 2 ^ 32) :
    Fintype.card (Forest.shape hv hT htrees hleaves).Idx ≤ 2 ^ p.totalHeight * 59120 := by
  show Fintype.card (Fin (2 ^ p.treeBits 0) × Fin (2 ^ p.layerHeight 0) × Forest.Node T) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
  exact Nat.mul_le_mul hp.instances_le (Forest.card_node_le hv)

end Sphincs.LeanSphincs
