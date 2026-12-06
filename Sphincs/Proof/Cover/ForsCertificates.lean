import Sphincs.Proof.Cover.ForsTable

/-!
# FORS among `N` users: evaluated bounds

`momentBound` at the moments of FORS with 24 trees of height 10 on a key of height 24, for the
full key (`2^24` instances, 293,000,000 signatures) and for the key pruned to `2^8` instances
(7,099 signatures), among `2^ν` users for `ν = 0, 10, 20, 30, 40`. The moments 1 to 4 bound the
bulk and the moments 1 to 8 the excess. Each value is checked by the kernel.
-/

open scoped ENNReal

namespace Sphincs.Cover.Fors

open LeanSphincs.Fors (Covers)

/-- From an evaluated bound to the largest covered fraction. -/
theorem coverMax_le_of_bound_le {h b ν r : ℕ} (θ : ℚ) (σ L : ℕ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hx : r < (L + 2) * 2 ^ b) (hL : L < 171) {q : ℚ}
    (hq : momentBound (tableMoment table_24_10) h b ν r θ σ 4 8 L ≤ q) :
    coverMax (Covers (k := 24) (a := 10)) h b (2 ^ ν) r ≤ ENNReal.ofReal (q : ℝ) :=
  coverMax_le_of_table 24 10 table_24_10 171 8 momentTable_le_table_24_10 h b ν r θ σ 4 8 L hθ hσ
    hx hL (by norm_num) hq

/-! ## The full key: `2^24` instances, 293,000,000 signatures -/

theorem bound_full_users0 :
    momentBound (tableMoment table_24_10) 24 24 0 293000000 (1 / 2 ^ 66) 1 4 8 140 ≤
      644 / 1000 / 2 ^ 127 := by decide +kernel

theorem bound_full_users10 :
    momentBound (tableMoment table_24_10) 24 24 10 293000000 (5 / 2 ^ 107) 429 4 8 140 ≤
      583 / 1000 / 2 ^ 126 := by decide +kernel

theorem bound_full_users20 :
    momentBound (tableMoment table_24_10) 24 24 20 293000000 (1 / 2 ^ 101) 842 4 8 140 ≤
      843 / 1000 / 2 ^ 124 := by decide +kernel

theorem bound_full_users30 :
    momentBound (tableMoment table_24_10) 24 24 30 293000000 (1 / 2 ^ 98) 1239 4 8 140 ≤
      794 / 1000 / 2 ^ 121 := by decide +kernel

theorem bound_full_users40 :
    momentBound (tableMoment table_24_10) 24 24 40 293000000 (7 / 2 ^ 98) 1661 4 8 140 ≤
      613 / 1000 / 2 ^ 118 := by decide +kernel

/-! ## The key pruned to `2^8` instances, 7,099 signatures -/

theorem bound_pruned_users0 :
    momentBound (tableMoment table_24_10) 24 8 0 7099 (3 / 2 ^ 58) 1 4 8 170 ≤
      628 / 1000 / 2 ^ 131 := by decide +kernel

theorem bound_pruned_users10 :
    momentBound (tableMoment table_24_10) 24 8 10 7099 (3 / 2 ^ 104) 435 4 8 170 ≤
      875 / 1000 / 2 ^ 125 := by decide +kernel

theorem bound_pruned_users20 :
    momentBound (tableMoment table_24_10) 24 8 20 7099 (3 / 2 ^ 99) 851 4 8 170 ≤
      679 / 1000 / 2 ^ 120 := by decide +kernel

theorem bound_pruned_users30 :
    momentBound (tableMoment table_24_10) 24 8 30 7099 (5 / 2 ^ 96) 1262 4 8 170 ≤
      523 / 1000 / 2 ^ 116 := by decide +kernel

theorem bound_pruned_users40 :
    momentBound (tableMoment table_24_10) 24 8 40 7099 (3 / 2 ^ 92) 1696 4 8 170 ≤
      518 / 1000 / 2 ^ 113 := by decide +kernel

end Sphincs.Cover.Fors
