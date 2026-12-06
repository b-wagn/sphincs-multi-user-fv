import Sphincs.Proof.Cover.ForestTable

/-!
# The forest of WOTS among `N` users: evaluated bounds

`momentBound` at the moments of the forest with 8 trees on a key of height 24, for the full key
(`2^24` instances, 336,700,000 signatures) and for the key pruned to `2^8` instances
(8,154 signatures), among `2^ν` users for `ν = 0, 10, 20, 30, 40`. The moments 1 to 4 bound the
bulk and the moments 1 to 8 the excess. Each value is checked by the kernel.
-/

open scoped ENNReal

namespace Sphincs.Cover.Forest

open LeanSphincs.Forest (Covers)

/-- From an evaluated bound to the largest covered fraction. -/
theorem coverMax_le_of_bound_le {h b ν r : ℕ} (θ : ℚ) (σ L : ℕ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hx : r < (L + 2) * 2 ^ b) (hL : L < 171) {q : ℚ}
    (hq : momentBound (tableMoment table_8) h b ν r θ σ 4 8 L ≤ q) :
    coverMax (Covers (T := 8)) h b (2 ^ ν) r ≤ ENNReal.ofReal (q : ℝ) :=
  coverMax_le_of_table 8 table_8 171 8 momentTable_le_table_8 h b ν r θ σ 4 8 L hθ hσ hx hL
    (by norm_num) hq

/-! ## The full key: `2^24` instances, 336,700,000 signatures -/

theorem bound_full_users0 :
    momentBound (tableMoment table_8) 24 24 0 336700000 (1 / 2 ^ 66) 1 4 8 140 ≤
      654 / 1000 / 2 ^ 128 := by decide +kernel

theorem bound_full_users10 :
    momentBound (tableMoment table_8) 24 24 10 336700000 (1 / 2 ^ 104) 406 4 8 140 ≤
      618 / 1000 / 2 ^ 126 := by decide +kernel

theorem bound_full_users20 :
    momentBound (tableMoment table_8) 24 24 20 336700000 (7 / 2 ^ 103) 816 4 8 140 ≤
      803 / 1000 / 2 ^ 123 := by decide +kernel

theorem bound_full_users30 :
    momentBound (tableMoment table_8) 24 24 30 336700000 (5 / 2 ^ 99) 1274 4 8 140 ≤
      917 / 1000 / 2 ^ 120 := by decide +kernel

theorem bound_full_users40 :
    momentBound (tableMoment table_8) 24 24 40 336700000 (5 / 2 ^ 96) 1733 4 8 140 ≤
      803 / 1000 / 2 ^ 117 := by decide +kernel

/-! ## The key pruned to `2^8` instances, 8,154 signatures -/

theorem bound_pruned_users0 :
    momentBound (tableMoment table_8) 24 8 0 8154 (3 / 2 ^ 58) 1 4 8 170 ≤
      603 / 1000 / 2 ^ 132 := by decide +kernel

theorem bound_pruned_users10 :
    momentBound (tableMoment table_8) 24 8 10 8154 (3 / 2 ^ 104) 402 4 8 170 ≤
      926 / 1000 / 2 ^ 125 := by decide +kernel

theorem bound_pruned_users20 :
    momentBound (tableMoment table_8) 24 8 20 8154 (7 / 2 ^ 100) 817 4 8 170 ≤
      903 / 1000 / 2 ^ 120 := by decide +kernel

theorem bound_pruned_users30 :
    momentBound (tableMoment table_8) 24 8 30 8154 (1 / 2 ^ 93) 1264 4 8 170 ≤
      828 / 1000 / 2 ^ 116 := by decide +kernel

theorem bound_pruned_users40 :
    momentBound (tableMoment table_8) 24 8 40 8154 (5 / 2 ^ 92) 1704 4 8 170 ≤
      947 / 1000 / 2 ^ 113 := by decide +kernel

end Sphincs.Cover.Forest
