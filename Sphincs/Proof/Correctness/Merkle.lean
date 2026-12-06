import Sphincs.Proof.Correctness.Path
import Sphincs.Proof.Correctness.WotsC

/-!
# The trees of the hypertree under one hash function

The path of a leaf reaches the root of its tree. In the top layer the path of a kept leaf runs
through the kept subtree and then up the spine, next to the surrogates.
-/

namespace Sphincs.LeanSphincs.Merkle

variable (H : HashFun) (p : Params)

/-- The hash of two children at a node of a tree. -/
def nodeStep (parameter : Digest) (layer tree height index : ℕ) (left right : Digest) : Digest :=
  firstHalf (H (Hashing.tweakableInput parameter (nodeAddress layer tree height index)
    (pair left right)))

theorem eval_node_zero (parameter : Digest) (seed : Seed) (layer tree index : ℕ) :
    eval H (node p parameter seed layer tree 0 index) =
      eval H (WotsC.publicKey p parameter seed layer tree index) := by
  rw [node]

theorem eval_node_succ (parameter : Digest) (seed : Seed) (layer tree height index : ℕ) :
    eval H (node p parameter seed layer tree (height + 1) index) =
      nodeStep H parameter layer tree (height + 1) index
        (eval H (node p parameter seed layer tree height (2 * index)))
        (eval H (node p parameter seed layer tree height (2 * index + 1))) := by
  rw [node]
  simp only [eval_bind, eval_tweakable, nodeStep]

theorem eval_rootFromPath (parameter : Digest) (layer tree leaf : ℕ) {height : ℕ}
    (path : Fin height → Digest) (leafValue : Digest) :
    eval H (rootFromPath parameter layer tree leaf path leafValue) =
      (List.finRange height).foldl (fun value z =>
        if leaf / 2 ^ z.val % 2 = 0 then
          nodeStep H parameter layer tree (z.val + 1) (leaf / 2 ^ (z.val + 1)) value (path z)
        else nodeStep H parameter layer tree (z.val + 1) (leaf / 2 ^ (z.val + 1)) (path z) value)
        leafValue := by
  rw [rootFromPath, eval_foldlM]
  refine congrArg (fun f => List.foldl f leafValue (List.finRange height))
    (funext fun value => funext fun z => ?_)
  rw [eval_tweakable]
  by_cases h : leaf / 2 ^ z.val % 2 = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- In a tree without surrogates the siblings on the path of a leaf lead to its ancestors. -/
theorem eval_rootFromPath_node (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    {height : ℕ} (path : Fin height → Digest)
    (hpath : ∀ z : Fin height, path z =
      eval H (node p parameter seed layer tree z.val (Nat.xor (leaf / 2 ^ z.val) 1))) :
    eval H (rootFromPath parameter layer tree leaf path
        (eval H (WotsC.publicKey p parameter seed layer tree leaf))) =
      eval H (node p parameter seed layer tree height (leaf / 2 ^ height)) := by
  rw [eval_rootFromPath, ← eval_node_zero]
  exact foldl_path (fun z i => eval H (node p parameter seed layer tree z i))
    (nodeStep H parameter layer tree) leaf height path
    (fun z _ => eval_node_succ H p parameter seed layer tree z _) hpath

theorem eval_path (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (z : Fin (p.layerHeight layer)) :
    eval H (path p parameter seed layer tree leaf) z =
      if layer + 1 = p.layers ∧ p.keptTopHeight ≤ z.val then
        eval H (surrogate parameter seed z.val)
      else eval H (node p parameter seed layer tree z.val (Nat.xor (leaf / 2 ^ z.val) 1)) := by
  rw [path, eval_sequenceFin]
  exact eval_ite H _ _ _

/-- **Below the top layer the path of a leaf reaches the root of its tree.** -/
theorem eval_rootFromPath_lower (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (hlayer : layer + 1 ≠ p.layers) (hleaf : leaf < 2 ^ p.layerHeight layer) :
    eval H (rootFromPath parameter layer tree leaf (eval H (path p parameter seed layer tree leaf))
        (eval H (WotsC.publicKey p parameter seed layer tree leaf))) =
      eval H (lowerRoot p parameter seed layer tree) := by
  rw [eval_rootFromPath_node H p parameter seed layer tree leaf _
    (fun z => by rw [eval_path, if_neg (fun h => hlayer h.1)]), Nat.div_eq_of_lt hleaf, lowerRoot]

/-! ## The top layer -/

theorem eval_spine_zero (parameter : Digest) (seed : Seed) :
    eval H (spine p parameter seed 0) =
      eval H (node p parameter seed (p.layers - 1) 0 p.keptTopHeight
        (keptPosition p parameter)) := by
  rw [spine]

theorem eval_spine_succ (parameter : Digest) (seed : Seed) (steps : ℕ) :
    eval H (spine p parameter seed (steps + 1)) =
      if keptPosition p parameter / 2 ^ steps % 2 = 0 then
        nodeStep H parameter (p.layers - 1) 0 (p.keptTopHeight + steps + 1)
          (keptPosition p parameter / 2 ^ steps / 2) (eval H (spine p parameter seed steps))
          (eval H (surrogate parameter seed (p.keptTopHeight + steps)))
      else
        nodeStep H parameter (p.layers - 1) 0 (p.keptTopHeight + steps + 1)
          (keptPosition p parameter / 2 ^ steps / 2)
          (eval H (surrogate parameter seed (p.keptTopHeight + steps)))
          (eval H (spine p parameter seed steps)) := by
  rw [spine]
  simp only [eval_bind, eval_tweakable]
  by_cases h : keptPosition p parameter / 2 ^ steps % 2 = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- The nodes on the path of a kept leaf of the top layer and their siblings: the nodes of the
kept subtree below its root; from there on the spine, and a surrogate everywhere else. -/
def topNode (parameter : Digest) (seed : Seed) (z i : ℕ) : Digest :=
  if z < p.keptTopHeight then eval H (node p parameter seed (p.layers - 1) 0 z i)
  else if i = keptPosition p parameter / 2 ^ (z - p.keptTopHeight) then
    eval H (spine p parameter seed (z - p.keptTopHeight))
  else eval H (surrogate parameter seed z)

theorem topNode_below (parameter : Digest) (seed : Seed) {z : ℕ} (i : ℕ)
    (hz : z < p.keptTopHeight) :
    topNode H p parameter seed z i = eval H (node p parameter seed (p.layers - 1) 0 z i) := by
  rw [topNode, if_pos hz]

theorem topNode_spine (parameter : Digest) (seed : Seed) {z i : ℕ} (hz : p.keptTopHeight ≤ z)
    (hi : i = keptPosition p parameter / 2 ^ (z - p.keptTopHeight)) :
    topNode H p parameter seed z i = eval H (spine p parameter seed (z - p.keptTopHeight)) := by
  rw [topNode, if_neg (by omega), if_pos hi]

theorem topNode_surrogate (parameter : Digest) (seed : Seed) {z i : ℕ}
    (hz : p.keptTopHeight ≤ z) (hi : i ≠ keptPosition p parameter / 2 ^ (z - p.keptTopHeight)) :
    topNode H p parameter seed z i = eval H (surrogate parameter seed z) := by
  rw [topNode, if_neg (by omega), if_neg hi]

/-- **In the top layer the path of a kept leaf reaches the root of the key.** -/
theorem eval_rootFromPath_top (parameter : Digest) (seed : Seed) {layer : ℕ}
    (hlayer : layer + 1 = p.layers) (leaf : ℕ) (hkept : p.keptTopHeight ≤ p.topHeight)
    (hleaf : leaf / 2 ^ p.keptTopHeight = keptPosition p parameter) :
    eval H (rootFromPath parameter layer 0 leaf (eval H (path p parameter seed layer 0 leaf))
        (eval H (WotsC.publicKey p parameter seed layer 0 leaf))) =
      eval H (topRoot p parameter seed) := by
  obtain rfl : layer = p.layers - 1 := by omega
  have hheight : p.layerHeight (p.layers - 1) = p.topHeight := by
    rw [Params.layerHeight, if_pos hlayer]
  have hdiv : ∀ z, p.keptTopHeight ≤ z →
      leaf / 2 ^ z = keptPosition p parameter / 2 ^ (z - p.keptTopHeight) := by
    intro z hz
    rw [← hleaf, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    omega
  have hstart : eval H (WotsC.publicKey p parameter seed (p.layers - 1) 0 leaf) =
      topNode H p parameter seed 0 leaf := by
    by_cases hk : 0 < p.keptTopHeight
    · rw [topNode_below H p parameter seed leaf hk, eval_node_zero]
    · have hk0 : p.keptTopHeight = 0 := by omega
      have hpos : keptPosition p parameter = leaf := by rw [← hleaf, hk0, pow_zero, Nat.div_one]
      rw [topNode_spine H p parameter seed (by omega) (by rw [← hdiv 0 (by omega), pow_zero,
        Nat.div_one]), hk0, Nat.sub_zero, eval_spine_zero, hk0, hpos, eval_node_zero]
  rw [eval_rootFromPath, hstart,
    foldl_path (topNode H p parameter seed) (nodeStep H parameter (p.layers - 1) 0) leaf _ _
      ?hN ?hpath]
  case hN =>
    intro z _
    by_cases h1 : z + 1 < p.keptTopHeight
    · rw [topNode_below H p parameter seed _ h1, topNode_below H p parameter seed _ (by omega),
        topNode_below H p parameter seed _ (by omega), eval_node_succ]
    · by_cases h2 : z + 1 = p.keptTopHeight
      · have hpos : keptPosition p parameter = leaf / 2 ^ (z + 1) := by rw [← hleaf, h2]
        rw [topNode_spine H p parameter seed (by omega) (hdiv _ (by omega)),
          topNode_below H p parameter seed _ (by omega),
          topNode_below H p parameter seed _ (by omega), ← h2, Nat.sub_self, eval_spine_zero,
          ← h2, hpos, eval_node_succ]
      · have hz : p.keptTopHeight ≤ z := by omega
        have hsub : z + 1 - p.keptTopHeight = z - p.keptTopHeight + 1 := by omega
        have hadd : p.keptTopHeight + (z - p.keptTopHeight) = z := by omega
        rw [topNode_spine H p parameter seed (by omega) (hdiv _ (by omega)), hsub,
          eval_spine_succ, ← hdiv z hz, hadd, ← div_two_pow_succ]
        rw [div_two_pow_succ]
        by_cases h : leaf / 2 ^ z % 2 = 0
        · rw [if_pos h, (children_of_even (topNode H p parameter seed z) h).1,
            (children_of_even (topNode H p parameter seed z) h).2,
            topNode_spine H p parameter seed hz (hdiv z hz),
            topNode_surrogate H p parameter seed hz (by rw [← hdiv z hz]; exact sibling_ne _)]
        · rw [if_neg h, (children_of_odd (topNode H p parameter seed z) h).1,
            (children_of_odd (topNode H p parameter seed z) h).2,
            topNode_spine H p parameter seed hz (hdiv z hz),
            topNode_surrogate H p parameter seed hz (by rw [← hdiv z hz]; exact sibling_ne _)]
  case hpath =>
    intro z
    rw [eval_path]
    by_cases hz : p.keptTopHeight ≤ z.val
    · rw [if_pos ⟨hlayer, hz⟩,
        topNode_surrogate H p parameter seed hz (by rw [← hdiv _ hz]; exact sibling_ne _)]
    · rw [if_neg (fun h => hz h.2), topNode_below H p parameter seed _ (by omega)]
  rw [hheight, topRoot, topNode_spine H p parameter seed hkept (hdiv _ hkept)]

end Sphincs.LeanSphincs.Merkle
