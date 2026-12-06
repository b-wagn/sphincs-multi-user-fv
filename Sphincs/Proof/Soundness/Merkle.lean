import Sphincs.Proof.Correctness.Merkle
import Sphincs.Proof.Correctness.Scheme
import Sphincs.Proof.Soundness.Fold

/-!
# A path that reaches the root

A leaf value and a path that fold into the root of a tree are the leaf of the key and its
siblings, or the fold hashed a collision with a node of the tree. In the top layer the leaf then
lies in the kept subtree; the other way to reach the root is a node off the spine whose hash is
the surrogate of its height.
-/

namespace Sphincs.LeanSphincs.Merkle

variable (H : HashFun) (p : Params)

theorem pair_injective {l r l' r' : Digest} (h : pair l r = pair l' r') : l = l' ∧ r = r' := by
  unfold pair at h
  have h' := List.append_inj h (by rw [length_bytes, length_bytes])
  exact ⟨bytes_injective 16 h'.1, bytes_injective 16 h'.2⟩

/-- What a step of the fold hashes: the value it reached and the sibling, in order. -/
def foldPayload (leaf z : ℕ) (value sibling : Digest) : Bytes :=
  if leaf / 2 ^ z % 2 = 0 then pair value sibling else pair sibling value

theorem length_foldPayload (leaf z : ℕ) (value sibling : Digest) :
    (foldPayload leaf z value sibling).length = 32 := by
  unfold foldPayload
  split <;> simp [pair, length_bytes]

/-- The input that the fold hashes at height `z`. -/
def foldInput (parameter : Digest) (layer tree leaf : ℕ) (path : ℕ → Digest) (value : Digest)
    (z : ℕ) : Bytes :=
  Hashing.tweakableInput parameter (nodeAddress layer tree (z + 1) (leaf / 2 ^ (z + 1)))
    (foldPayload leaf z (climb (nodeStep H parameter layer tree) leaf path value z) (path z))

theorem eval_rootFromPath_climb (parameter : Digest) (layer tree leaf : ℕ) {height : ℕ}
    (path : Fin height → Digest) (leafValue : Digest) :
    eval H (rootFromPath parameter layer tree leaf path leafValue) =
      climb (nodeStep H parameter layer tree) leaf (extendPath path) leafValue height := by
  rw [eval_rootFromPath]
  exact foldl_finRange_eq_climb (nodeStep H parameter layer tree) leaf height path leafValue

theorem climb_succ (parameter : Digest) (layer tree leaf : ℕ) (path : ℕ → Digest)
    (value : Digest) (z : ℕ) :
    climb (nodeStep H parameter layer tree) leaf path value (z + 1) =
      firstHalf (H (foldInput H parameter layer tree leaf path value z)) := by
  rw [climb, foldInput, foldPayload]
  split <;> rfl

/-- The fold hashes one input per height. -/
theorem log_rootFromPath (parameter : Digest) (layer tree leaf : ℕ) :
    ∀ {height : ℕ} (path : Fin height → Digest) (leafValue : Digest),
      log H (rootFromPath parameter layer tree leaf path leafValue) =
        (List.range height).map
          (foldInput H parameter layer tree leaf (extendPath path) leafValue)
  | 0, path, leafValue => by
    rw [rootFromPath]
    simp
  | height + 1, path, leafValue => by
    have ih := log_rootFromPath parameter layer tree leaf (fun z => path z.castSucc) leafValue
    have hv := eval_rootFromPath_climb H parameter layer tree leaf (fun z => path z.castSucc)
      leafValue
    have hpath : ∀ y < height,
        extendPath (fun z : Fin height => path z.castSucc) y = extendPath path y := by
      intro y hy
      rw [extendPath, extendPath, dif_pos hy, dif_pos (by omega)]
      rfl
    have hclimb : ∀ z ≤ height,
        climb (nodeStep H parameter layer tree) leaf
            (extendPath fun z : Fin height => path z.castSucc) leafValue z =
          climb (nodeStep H parameter layer tree) leaf (extendPath path) leafValue z :=
      fun z hz => climb_congr _ leaf leafValue z fun y hy => hpath y (by omega)
    have hprefix : ∀ z < height,
        foldInput H parameter layer tree leaf (extendPath fun z : Fin height => path z.castSucc)
            leafValue z =
          foldInput H parameter layer tree leaf (extendPath path) leafValue z := by
      intro z hz
      unfold foldInput
      rw [hclimb z (by omega), hpath z hz]
    unfold rootFromPath at ih hv ⊢
    rw [List.finRange_succ_last, List.foldlM_append, List.foldlM_map, log_bind, List.range_succ,
      List.map_append]
    simp only [Fin.val_castSucc] at ih hv ⊢
    rw [ih, hv, List.map_congr_left fun z hz => hprefix z (List.mem_range.mp hz)]
    congr 1
    rw [List.foldlM_cons, log_bind, log_tweakable, List.foldlM_nil, log_pure, List.append_nil,
      List.map_cons, List.map_nil, hclimb height le_rfl]
    unfold foldInput foldPayload
    simp only [Fin.val_last]
    have hlast : extendPath path height = path (Fin.last height) :=
      extendPath_val path (Fin.last height)
    rw [hlast]

theorem foldInput_mem_log (parameter : Digest) (layer tree leaf : ℕ) {height : ℕ}
    (path : Fin height → Digest) (leafValue : Digest) {z : ℕ} (hz : z < height) :
    foldInput H parameter layer tree leaf (extendPath path) leafValue z ∈
      log H (rootFromPath parameter layer tree leaf path leafValue) := by
  rw [log_rootFromPath]
  exact List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩

/-- A step of the fold that reaches a node from other values than its children is a collision. -/
theorem collision_of_climb (parameter : Digest) (layer tree leaf : ℕ) (path : ℕ → Digest)
    (value : Digest) (inputs : List Bytes) (N : ℕ → Digest) (z : ℕ)
    (hmem : foldInput H parameter layer tree leaf path value z ∈ inputs)
    (hreach : climb (nodeStep H parameter layer tree) leaf path value (z + 1) =
      nodeStep H parameter layer tree (z + 1) (leaf / 2 ^ (z + 1))
        (N (2 * (leaf / 2 ^ (z + 1)))) (N (2 * (leaf / 2 ^ (z + 1)) + 1)))
    (hne : climb (nodeStep H parameter layer tree) leaf path value z ≠ N (leaf / 2 ^ z) ∨
      path z ≠ N (Nat.xor (leaf / 2 ^ z) 1)) :
    ∃ left right, Collision H parameter inputs
      (nodeAddress layer tree (z + 1) (leaf / 2 ^ (z + 1))) (pair left right)
      (pair (N (2 * (leaf / 2 ^ (z + 1)))) (N (2 * (leaf / 2 ^ (z + 1)) + 1))) := by
  rw [climb_succ] at hreach
  unfold foldInput foldPayload at hmem hreach
  have hdiv := div_two_pow_succ leaf z
  by_cases hbit : leaf / 2 ^ z % 2 = 0
  · rw [if_pos hbit] at hmem hreach
    refine ⟨_, _, ⟨fun heq => ?_, hmem, hreach, by simp [pair, length_bytes]⟩⟩
    obtain ⟨h1, h2⟩ := pair_injective heq
    rw [hdiv, (children_of_even N hbit).1] at h1
    rw [hdiv, (children_of_even N hbit).2] at h2
    exact hne.elim (fun h => h h1) (fun h => h h2)
  · rw [if_neg hbit] at hmem hreach
    refine ⟨_, _, ⟨fun heq => ?_, hmem, hreach, by simp [pair, length_bytes]⟩⟩
    obtain ⟨h1, h2⟩ := pair_injective heq
    rw [hdiv, (children_of_odd N hbit).1] at h1
    rw [hdiv, (children_of_odd N hbit).2] at h2
    exact hne.elim (fun h => h h2) (fun h => h h1)

/-- **Below the top layer**, a leaf value and a path that reach the root of a tree are the leaf
of the key and its path, or the fold hashed a collision with a node of the tree. -/
theorem rootFromPath_lower_sound (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (hlayer : layer + 1 ≠ p.layers) (hleaf : leaf < 2 ^ p.layerHeight layer)
    (path : Fin (p.layerHeight layer) → Digest) (leafValue : Digest) {inputs : List Bytes}
    (hinputs : log H (rootFromPath parameter layer tree leaf path leafValue) ⊆ inputs)
    (h : eval H (rootFromPath parameter layer tree leaf path leafValue) =
      eval H (lowerRoot p parameter seed layer tree)) :
    (leafValue = eval H (WotsC.publicKey p parameter seed layer tree leaf) ∧
        path = eval H (Merkle.path p parameter seed layer tree leaf)) ∨
      ∃ z index left right, z < p.layerHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) ∧
        Collision H parameter inputs (nodeAddress layer tree (z + 1) index) (pair left right)
          (pair (eval H (node p parameter seed layer tree z (2 * index)))
            (eval H (node p parameter seed layer tree z (2 * index + 1)))) := by
  rw [eval_rootFromPath_climb, lowerRoot] at h
  rcases climb_sound (fun z i => eval H (node p parameter seed layer tree z i))
      (nodeStep H parameter layer tree) leaf (extendPath path) leafValue (p.layerHeight layer)
      (by rw [h, Nat.div_eq_of_lt hleaf]) with ⟨hclimb, hpath⟩ | ⟨z, hz, hreach, hne⟩
  · refine Or.inl ⟨?_, funext fun z => ?_⟩
    · have h0 := hclimb 0 (Nat.zero_le _)
      rw [pow_zero, Nat.div_one, eval_node_zero] at h0
      exact h0
    · rw [eval_path, if_neg (fun h => hlayer h.1), ← extendPath_val path z]
      exact hpath z.val z.isLt
  · obtain ⟨left, right, hc⟩ := collision_of_climb H parameter layer tree leaf (extendPath path)
      leafValue inputs (fun i => eval H (node p parameter seed layer tree z i)) z
      (hinputs (foldInput_mem_log H parameter layer tree leaf path leafValue hz))
      (by rw [hreach, eval_node_succ]) hne
    exact Or.inr ⟨z, _, left, right, hz, div_two_pow_lt hleaf hz, hc⟩

/-! ## The top layer -/

/-- A node of the top layer is the hash of its children below the root of the kept subtree and on
the spine. -/
theorem topNode_succ (parameter : Digest) (seed : Seed) (z i : ℕ)
    (h : z + 1 < p.keptTopHeight ∨ (p.keptTopHeight ≤ z + 1 ∧
      i = keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight))) :
    topNode H p parameter seed (z + 1) i =
      nodeStep H parameter (p.layers - 1) 0 (z + 1) i (topNode H p parameter seed z (2 * i))
        (topNode H p parameter seed z (2 * i + 1)) := by
  rcases h with h | ⟨hz, hi⟩
  · rw [topNode_below H p parameter seed _ h, topNode_below H p parameter seed _ (by omega),
      topNode_below H p parameter seed _ (by omega), eval_node_succ]
  · by_cases hk : z + 1 = p.keptTopHeight
    · have hi' : i = keptPosition p parameter := by rw [hi, hk, Nat.sub_self, pow_zero, Nat.div_one]
      rw [topNode_spine H p parameter seed hz hi, topNode_below H p parameter seed _ (by omega),
        topNode_below H p parameter seed _ (by omega), hk, Nat.sub_self, eval_spine_zero, ← hk,
        ← hi', eval_node_succ]
    · have hz' : p.keptTopHeight ≤ z := by omega
      have hsub : z + 1 - p.keptTopHeight = z - p.keptTopHeight + 1 := by omega
      have hadd : p.keptTopHeight + (z - p.keptTopHeight) = z := by omega
      have hi' : i = keptPosition p parameter / 2 ^ (z - p.keptTopHeight) / 2 := by
        rw [hi, hsub, div_two_pow_succ]
      rw [topNode_spine H p parameter seed hz hi, hsub, eval_spine_succ, hadd, hi']
      by_cases hbit : keptPosition p parameter / 2 ^ (z - p.keptTopHeight) % 2 = 0
      · rw [if_pos hbit, (children_of_even (topNode H p parameter seed z) hbit).1,
          (children_of_even (topNode H p parameter seed z) hbit).2,
          topNode_spine H p parameter seed hz' rfl,
          topNode_surrogate H p parameter seed hz' (sibling_ne _)]
      · rw [if_neg hbit, (children_of_odd (topNode H p parameter seed z) hbit).1,
          (children_of_odd (topNode H p parameter seed z) hbit).2,
          topNode_spine H p parameter seed hz' rfl,
          topNode_surrogate H p parameter seed hz' (sibling_ne _)]

/-- **In the top layer**, a leaf value and a path that reach the root of the key are a leaf of
the kept subtree and its path; or the fold hashed a collision with a node of the kept subtree or
of the spine; or it reached a node off the spine whose value is the surrogate of its height. -/
theorem rootFromPath_top_sound (hp : p.Valid) (parameter : Digest) (seed : Seed) {layer : ℕ}
    (hlayer : layer + 1 = p.layers) (leaf : ℕ) (hleaf : leaf < 2 ^ p.layerHeight layer)
    (path : Fin (p.layerHeight layer) → Digest) (leafValue : Digest) {inputs : List Bytes}
    (hinputs : log H (rootFromPath parameter layer 0 leaf path leafValue) ⊆ inputs)
    (h : eval H (rootFromPath parameter layer 0 leaf path leafValue) =
      eval H (topRoot p parameter seed)) :
    (leaf / 2 ^ p.keptTopHeight = keptPosition p parameter ∧
        leafValue = eval H (WotsC.publicKey p parameter seed layer 0 leaf) ∧
        path = eval H (Merkle.path p parameter seed layer 0 leaf)) ∨
      (∃ z index left right, z < p.layerHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) ∧
        (z + 1 < p.keptTopHeight ∨ (p.keptTopHeight ≤ z + 1 ∧
          index = keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight))) ∧
        Collision H parameter inputs (nodeAddress layer 0 (z + 1) index) (pair left right)
          (pair (topNode H p parameter seed z (2 * index))
            (topNode H p parameter seed z (2 * index + 1)))) ∨
      (∃ z index payload, z < p.layerHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) ∧ p.keptTopHeight ≤ z + 1 ∧
        index ≠ keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight) ∧
        payload.length = 32 ∧
        Hashing.tweakableInput parameter (nodeAddress layer 0 (z + 1) index) payload ∈ inputs ∧
        firstHalf (H (Hashing.tweakableInput parameter (nodeAddress layer 0 (z + 1) index)
          payload)) = eval H (surrogate parameter seed (z + 1))) ∨
      (p.keptTopHeight = 0 ∧ leaf ≠ keptPosition p parameter ∧
        leafValue = eval H (surrogate parameter seed 0)) := by
  obtain rfl : layer = p.layers - 1 := by omega
  have hheight : p.layerHeight (p.layers - 1) = p.topHeight := by
    rw [Params.layerHeight, if_pos hlayer]
  have hkept := hp.keptTopHeight_le
  have hroot : keptPosition p parameter / 2 ^ (p.topHeight - p.keptTopHeight) = 0 := by
    refine Nat.div_eq_of_lt ?_
    have hlt : keptPosition p parameter < 2 ^ (p.totalHeight - p.keptHeight) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsub : p.topHeight - p.keptTopHeight = p.totalHeight - p.keptHeight := by
      have h1 := hp.below_le_kept
      have h2 := hp.kept_le
      unfold Params.topHeight Params.keptTopHeight
      omega
    rwa [hsub]
  rw [eval_rootFromPath_climb, topRoot] at h
  have hstart : climb (nodeStep H parameter (p.layers - 1) 0) leaf (extendPath path) leafValue
      (p.layerHeight (p.layers - 1)) =
        topNode H p parameter seed (p.layerHeight (p.layers - 1))
          (leaf / 2 ^ p.layerHeight (p.layers - 1)) := by
    rw [h, Nat.div_eq_of_lt hleaf, hheight,
      topNode_spine H p parameter seed hkept hroot.symm]
  rcases climb_sound (topNode H p parameter seed) (nodeStep H parameter (p.layers - 1) 0) leaf
      (extendPath path) leafValue (p.layerHeight (p.layers - 1)) hstart with
    ⟨hclimb, hpath⟩ | ⟨z, hz, hreach, hne⟩
  · have h0 : leafValue = topNode H p parameter seed 0 leaf := by
      have h0 := hclimb 0 (Nat.zero_le _)
      rwa [pow_zero, Nat.div_one] at h0
    by_cases hk : leaf / 2 ^ p.keptTopHeight = keptPosition p parameter
    · have hdiv : ∀ z, p.keptTopHeight ≤ z →
          leaf / 2 ^ z = keptPosition p parameter / 2 ^ (z - p.keptTopHeight) := by
        intro z hz
        rw [← hk, Nat.div_div_eq_div_mul, ← pow_add]
        congr 2
        omega
      refine Or.inl ⟨hk, ?_, funext fun z => ?_⟩
      · rw [h0]
        by_cases hpos : 0 < p.keptTopHeight
        · rw [topNode_below H p parameter seed leaf hpos, eval_node_zero]
        · have hk0 : p.keptTopHeight = 0 := by omega
          have hleaf' : keptPosition p parameter = leaf := by
            rw [← hk, hk0, pow_zero, Nat.div_one]
          rw [topNode_spine H p parameter seed (by omega) (by rw [← hdiv 0 (by omega), pow_zero,
            Nat.div_one]), hk0, Nat.sub_zero, eval_spine_zero, hk0, hleaf', eval_node_zero]
      · rw [eval_path, ← extendPath_val path z, hpath z.val z.isLt]
        by_cases hz : p.keptTopHeight ≤ z.val
        · rw [if_pos ⟨hlayer, hz⟩,
            topNode_surrogate H p parameter seed hz (by rw [← hdiv _ hz]; exact sibling_ne _)]
        · rw [if_neg (fun h => hz h.2), topNode_below H p parameter seed _ (by omega)]
    · by_cases hk0 : p.keptTopHeight = 0
      · refine Or.inr (Or.inr (Or.inr ⟨hk0, ?_, ?_⟩))
        · rwa [hk0, pow_zero, Nat.div_one] at hk
        · rw [h0, topNode_surrogate H p parameter seed (by omega)
            (by rw [hk0, Nat.sub_zero, pow_zero, Nat.div_one]; rwa [hk0, pow_zero, Nat.div_one] at hk)]
      · obtain ⟨z, hzk⟩ : ∃ z, z + 1 = p.keptTopHeight := ⟨p.keptTopHeight - 1, by omega⟩
        have hzlt : z < p.layerHeight (p.layers - 1) := by omega
        have hoff : leaf / 2 ^ (z + 1) ≠
            keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight) := by
          rw [hzk, Nat.sub_self, pow_zero, Nat.div_one]
          exact hk
        have hc := hclimb (z + 1) (by omega)
        rw [climb_succ, topNode_surrogate H p parameter seed (by omega) hoff] at hc
        exact Or.inr (Or.inr (Or.inl ⟨z, _, _, hzlt, div_two_pow_lt hleaf hzlt, by omega, hoff,
          length_foldPayload _ _ _ _,
          hinputs (foldInput_mem_log H parameter (p.layers - 1) 0 leaf path leafValue hzlt), hc⟩))
  · by_cases hrec : z + 1 < p.keptTopHeight ∨ (p.keptTopHeight ≤ z + 1 ∧
        leaf / 2 ^ (z + 1) = keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight))
    · obtain ⟨left, right, hc⟩ := collision_of_climb H parameter (p.layers - 1) 0 leaf
        (extendPath path) leafValue inputs (topNode H p parameter seed z) z
        (hinputs (foldInput_mem_log H parameter (p.layers - 1) 0 leaf path leafValue hz))
        (by rw [hreach, topNode_succ H p parameter seed z _ hrec]) hne
      exact Or.inr (Or.inl ⟨z, _, left, right, hz, div_two_pow_lt hleaf hz, hrec, hc⟩)
    · have hk : p.keptTopHeight ≤ z + 1 := by
        by_contra hlt
        exact hrec (Or.inl (by omega))
      have hoff : leaf / 2 ^ (z + 1) ≠
          keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight) :=
        fun heq => hrec (Or.inr ⟨hk, heq⟩)
      rw [climb_succ, topNode_surrogate H p parameter seed hk hoff] at hreach
      exact Or.inr (Or.inr (Or.inl ⟨z, _, _, hz, div_two_pow_lt hleaf hz, hk, hoff,
        length_foldPayload _ _ _ _,
        hinputs (foldInput_mem_log H parameter (p.layers - 1) 0 leaf path leafValue hz), hreach⟩))

end Sphincs.LeanSphincs.Merkle
