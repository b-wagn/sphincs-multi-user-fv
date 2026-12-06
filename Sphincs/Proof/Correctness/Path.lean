import Sphincs.Proof.Correctness.Eval
import Mathlib.Data.Nat.Bitwise

/-!
# Folding a path

In a binary tree whose nodes are hashes of their two children, hashing a leaf with the siblings
on its path gives its ancestors. The tree need only satisfy the recurrence along the path.
-/

namespace Sphincs.LeanSphincs

/-- The sibling of an even node is the next one. -/
theorem sibling_of_even {x : ℕ} (h : x % 2 = 0) : Nat.xor x 1 = x + 1 :=
  Nat.xor_one_of_even (Nat.even_iff.mpr h)

/-- The sibling of an odd node is the one before. -/
theorem sibling_of_odd {x : ℕ} (h : x % 2 = 1) : Nat.xor x 1 = x - 1 :=
  Nat.xor_one_of_odd (Nat.odd_iff.mpr h)

theorem sibling_ne (x : ℕ) : Nat.xor x 1 ≠ x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [sibling_of_even h]; omega
  · rw [sibling_of_odd h]; omega

theorem div_two_pow_succ (leaf z : ℕ) : leaf / 2 ^ (z + 1) = leaf / 2 ^ z / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- The two children of the node above `x`, in order, are `x` and its sibling. -/
theorem children_of_even {δ : Type} (N : ℕ → δ) {x : ℕ} (h : x % 2 = 0) :
    N (2 * (x / 2)) = N x ∧ N (2 * (x / 2) + 1) = N (Nat.xor x 1) := by
  rw [sibling_of_even h]
  have h1 : 2 * (x / 2) = x := by omega
  rw [h1]
  exact ⟨rfl, rfl⟩

theorem children_of_odd {δ : Type} (N : ℕ → δ) {x : ℕ} (h : ¬ x % 2 = 0) :
    N (2 * (x / 2)) = N (Nat.xor x 1) ∧ N (2 * (x / 2) + 1) = N x := by
  rw [sibling_of_odd (by omega)]
  have h2 : 2 * (x / 2) + 1 = x := by omega
  have h1 : 2 * (x / 2) = x - 1 := by omega
  rw [h2, h1]
  exact ⟨rfl, rfl⟩

/-- One step up: a node and its sibling hash to their parent. -/
theorem path_step {δ : Type} (N N' : ℕ → δ) (step : ℕ → δ → δ → δ)
    (hN : ∀ i, N' i = step i (N (2 * i)) (N (2 * i + 1))) (x : ℕ) :
    (if x % 2 = 0 then step (x / 2) (N x) (N (Nat.xor x 1))
      else step (x / 2) (N (Nat.xor x 1)) (N x)) = N' (x / 2) := by
  rw [hN]
  by_cases h : x % 2 = 0
  · rw [if_pos h, (children_of_even N h).1, (children_of_even N h).2]
  · rw [if_neg h, (children_of_odd N h).1, (children_of_odd N h).2]

/-- **Folding a path.** `N z i` is node `i` at height `z` and `step` hashes two children. If the
nodes above `leaf` are the hashes of their children and the path holds the siblings, then the
fold from the leaf reaches the ancestor at the height of the path. -/
theorem foldl_path {δ : Type} (N : ℕ → ℕ → δ) (step : ℕ → ℕ → δ → δ → δ) (leaf : ℕ) :
    ∀ (height : ℕ) (path : Fin height → δ),
      (∀ z < height, N (z + 1) (leaf / 2 ^ (z + 1)) = step (z + 1) (leaf / 2 ^ (z + 1))
        (N z (2 * (leaf / 2 ^ (z + 1)))) (N z (2 * (leaf / 2 ^ (z + 1)) + 1))) →
      (∀ z : Fin height, path z = N z.val (Nat.xor (leaf / 2 ^ z.val) 1)) →
      (List.finRange height).foldl (fun value z =>
          if leaf / 2 ^ z.val % 2 = 0 then
            step (z.val + 1) (leaf / 2 ^ (z.val + 1)) value (path z)
          else step (z.val + 1) (leaf / 2 ^ (z.val + 1)) (path z) value) (N 0 leaf) =
        N height (leaf / 2 ^ height)
  | 0, _, _, _ => by simp
  | height + 1, path, hN, hpath => by
    have ih := foldl_path N step leaf height (fun z => path z.castSucc)
      (fun z hz => hN z (by omega)) (fun z => hpath z.castSucc)
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [Fin.val_castSucc] at ih ⊢
    rw [ih, List.foldl_cons, List.foldl_nil, hN height (by omega), hpath (Fin.last height)]
    simp only [Fin.val_last]
    rw [div_two_pow_succ]
    by_cases h : leaf / 2 ^ height % 2 = 0
    · rw [if_pos h, (children_of_even (N height) h).1, (children_of_even (N height) h).2]
    · rw [if_neg h, (children_of_odd (N height) h).1, (children_of_odd (N height) h).2]

end Sphincs.LeanSphincs
