import Sphincs.Proof.Cover.ForsCertificates
import Sphincs.Proof.Cover.ForestCertificates

/-!
# Both few-time signatures at the same number of signatures: evaluated bounds

`ForsCertificates.lean` and `ForestCertificates.lean` evaluate `momentBound` for each few-time
signature at the number of signatures of its own parameter set. Here each is evaluated at the
number of the other one, so that the two can be compared at 293,000,000 and at 336,700,000
signatures on the full key, and at 7,099 and at 8,154 signatures on the pruned key.
-/

namespace Sphincs.Cover

namespace Fors

/-! ## FORS on the full key at 336,700,000 signatures -/

theorem bound_full_forestCount_users0 :
    momentBound (tableMoment table_24_10) 24 24 0 336700000 (1 / 2 ^ 66) 1 4 8 140 ≤
      903 / 1000 / 2 ^ 124 := by decide +kernel

theorem bound_full_forestCount_users10 :
    momentBound (tableMoment table_24_10) 24 24 10 336700000 (1 / 2 ^ 102) 408 4 8 140 ≤
      695 / 1000 / 2 ^ 123 := by decide +kernel

theorem bound_full_forestCount_users20 :
    momentBound (tableMoment table_24_10) 24 24 20 336700000 (7 / 2 ^ 101) 842 4 8 140 ≤
      763 / 1000 / 2 ^ 121 := by decide +kernel

theorem bound_full_forestCount_users30 :
    momentBound (tableMoment table_24_10) 24 24 30 336700000 (7 / 2 ^ 98) 1252 4 8 140 ≤
      637 / 1000 / 2 ^ 118 := by decide +kernel

theorem bound_full_forestCount_users40 :
    momentBound (tableMoment table_24_10) 24 24 40 336700000 (5 / 2 ^ 95) 1639 4 8 140 ≤
      914 / 1000 / 2 ^ 116 := by decide +kernel

/-! ## FORS on the pruned key at 8,154 signatures -/

theorem bound_pruned_forestCount_users0 :
    momentBound (tableMoment table_24_10) 24 8 0 8154 (3 / 2 ^ 58) 1 4 8 170 ≤
      528 / 1000 / 2 ^ 127 := by decide +kernel

theorem bound_pruned_forestCount_users10 :
    momentBound (tableMoment table_24_10) 24 8 10 8154 (1 / 2 ^ 99) 431 4 8 170 ≤
      569 / 1000 / 2 ^ 121 := by decide +kernel

theorem bound_pruned_forestCount_users20 :
    momentBound (tableMoment table_24_10) 24 8 20 8154 (7 / 2 ^ 97) 850 4 8 170 ≤
      763 / 1000 / 2 ^ 117 := by decide +kernel

theorem bound_pruned_forestCount_users30 :
    momentBound (tableMoment table_24_10) 24 8 30 8154 (5 / 2 ^ 93) 1252 4 8 170 ≤
      534 / 1000 / 2 ^ 113 := by decide +kernel

theorem bound_pruned_forestCount_users40 :
    momentBound (tableMoment table_24_10) 24 8 40 8154 (5 / 2 ^ 90) 1663 4 8 170 ≤
      972 / 1000 / 2 ^ 111 := by decide +kernel

end Fors

namespace Forest

/-! ## The forest on the full key at 293,000,000 signatures -/

theorem bound_full_forsCount_users0 :
    momentBound (tableMoment table_8) 24 24 0 293000000 (1 / 2 ^ 66) 1 4 8 140 ≤
      535 / 1000 / 2 ^ 131 := by decide +kernel

theorem bound_full_forsCount_users10 :
    momentBound (tableMoment table_8) 24 24 10 293000000 (5 / 2 ^ 109) 407 4 8 140 ≤
      707 / 1000 / 2 ^ 129 := by decide +kernel

theorem bound_full_forsCount_users20 :
    momentBound (tableMoment table_8) 24 24 20 293000000 (5 / 2 ^ 105) 824 4 8 140 ≤
      548 / 1000 / 2 ^ 125 := by decide +kernel

theorem bound_full_forsCount_users30 :
    momentBound (tableMoment table_8) 24 24 30 293000000 (7 / 2 ^ 102) 1264 4 8 140 ≤
      685 / 1000 / 2 ^ 122 := by decide +kernel

theorem bound_full_forsCount_users40 :
    momentBound (tableMoment table_8) 24 24 40 293000000 (7 / 2 ^ 99) 1708 4 8 140 ≤
      630 / 1000 / 2 ^ 119 := by decide +kernel

/-! ## The forest on the pruned key at 7,099 signatures -/

theorem bound_pruned_forsCount_users0 :
    momentBound (tableMoment table_8) 24 8 0 7099 (3 / 2 ^ 58) 1 4 8 170 ≤
      742 / 1000 / 2 ^ 136 := by decide +kernel

theorem bound_pruned_forsCount_users10 :
    momentBound (tableMoment table_8) 24 8 10 7099 (1 / 2 ^ 106) 390 4 8 170 ≤
      739 / 1000 / 2 ^ 128 := by decide +kernel

theorem bound_pruned_forsCount_users20 :
    momentBound (tableMoment table_8) 24 8 20 7099 (7 / 2 ^ 103) 829 4 8 170 ≤
      837 / 1000 / 2 ^ 123 := by decide +kernel

theorem bound_pruned_forsCount_users30 :
    momentBound (tableMoment table_8) 24 8 30 7099 (1 / 2 ^ 96) 1261 4 8 170 ≤
      857 / 1000 / 2 ^ 119 := by decide +kernel

theorem bound_pruned_forsCount_users40 :
    momentBound (tableMoment table_8) 24 8 40 7099 (3 / 2 ^ 94) 1720 4 8 170 ≤
      534 / 1000 / 2 ^ 115 := by decide +kernel

end Forest

end Sphincs.Cover
