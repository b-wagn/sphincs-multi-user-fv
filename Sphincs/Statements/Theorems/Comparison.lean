import Sphincs.Proof.Cover.ComparisonCertificates
import Sphincs.Statements.Theorems.ForsCover
import Sphincs.Statements.Theorems.ForestCover

/-!
# FORS and the forest of WOTS among `N` users, at the same number of signatures

`Theorems/ForsCover.lean` and `Theorems/ForestCover.lean` bound `coverMax` for each few-time
signature at the number of signatures of its own parameter set. The theorems below bound each at
the number of the other one. Together they give, on a key of height 24, the bounds on the largest
covered fraction of FORS (24 trees of height 10) and of the forest (8 trees) side by side. Every
entry is a theorem, and an upper bound: the tables compare what is proved, not the true values.

Full key, 293,000,000 signatures per user:

| users  | FORS            | forest          |
|--------|-----------------|-----------------|
| 1      | `0.644 / 2^127` | `0.535 / 2^131` |
| `2^10` | `0.583 / 2^126` | `0.707 / 2^129` |
| `2^20` | `0.843 / 2^124` | `0.548 / 2^125` |
| `2^30` | `0.794 / 2^121` | `0.685 / 2^122` |
| `2^40` | `0.613 / 2^118` | `0.630 / 2^119` |

Full key, 336,700,000 signatures per user:

| users  | FORS            | forest          |
|--------|-----------------|-----------------|
| 1      | `0.903 / 2^124` | `0.654 / 2^128` |
| `2^10` | `0.695 / 2^123` | `0.618 / 2^126` |
| `2^20` | `0.763 / 2^121` | `0.803 / 2^123` |
| `2^30` | `0.637 / 2^118` | `0.917 / 2^120` |
| `2^40` | `0.914 / 2^116` | `0.803 / 2^117` |

Key pruned to `2^8` instances, 7,099 signatures per user:

| users  | FORS            | forest          |
|--------|-----------------|-----------------|
| 1      | `0.628 / 2^131` | `0.742 / 2^136` |
| `2^10` | `0.875 / 2^125` | `0.739 / 2^128` |
| `2^20` | `0.679 / 2^120` | `0.837 / 2^123` |
| `2^30` | `0.523 / 2^116` | `0.857 / 2^119` |
| `2^40` | `0.518 / 2^113` | `0.534 / 2^115` |

Key pruned to `2^8` instances, 8,154 signatures per user:

| users  | FORS            | forest          |
|--------|-----------------|-----------------|
| 1      | `0.528 / 2^127` | `0.603 / 2^132` |
| `2^10` | `0.569 / 2^121` | `0.926 / 2^125` |
| `2^20` | `0.763 / 2^117` | `0.903 / 2^120` |
| `2^30` | `0.534 / 2^113` | `0.828 / 2^116` |
| `2^40` | `0.972 / 2^111` | `0.947 / 2^113` |
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

namespace Fors

/-! ## FORS on the full key at 336,700,000 signatures -/

theorem coverMax_full_forestCount_users0 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 0) 336700000 ≤
      ENNReal.ofReal (0.903 / 2 ^ 124) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (1 / 2 ^ 66) 1 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_forestCount_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forestCount_users10 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 10) 336700000 ≤
      ENNReal.ofReal (0.695 / 2 ^ 123) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (1 / 2 ^ 102) 408 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_forestCount_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forestCount_users20 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 20) 336700000 ≤
      ENNReal.ofReal (0.763 / 2 ^ 121) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (7 / 2 ^ 101) 842 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_forestCount_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forestCount_users30 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 30) 336700000 ≤
      ENNReal.ofReal (0.637 / 2 ^ 118) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (7 / 2 ^ 98) 1252 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_forestCount_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forestCount_users40 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 40) 336700000 ≤
      ENNReal.ofReal (0.914 / 2 ^ 116) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (5 / 2 ^ 95) 1639 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_forestCount_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-! ## FORS on the pruned key at 8,154 signatures -/

theorem coverMax_pruned_forestCount_users0 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 0) 8154 ≤
      ENNReal.ofReal (0.528 / 2 ^ 127) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (3 / 2 ^ 58) 1 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_forestCount_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forestCount_users10 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 10) 8154 ≤
      ENNReal.ofReal (0.569 / 2 ^ 121) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (1 / 2 ^ 99) 431 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_forestCount_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forestCount_users20 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 20) 8154 ≤
      ENNReal.ofReal (0.763 / 2 ^ 117) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (7 / 2 ^ 97) 850 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_forestCount_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forestCount_users30 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 30) 8154 ≤
      ENNReal.ofReal (0.534 / 2 ^ 113) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (5 / 2 ^ 93) 1252 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_forestCount_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forestCount_users40 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 40) 8154 ≤
      ENNReal.ofReal (0.972 / 2 ^ 111) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (5 / 2 ^ 90) 1663 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_forestCount_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-- info: 'Sphincs.LeanSphincs.Fors.coverMax_full_forestCount_users30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMax_full_forestCount_users30

end Fors

namespace Forest

/-! ## The forest on the full key at 293,000,000 signatures -/

theorem coverMax_full_forsCount_users0 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 0) 293000000 ≤
      ENNReal.ofReal (0.535 / 2 ^ 131) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (1 / 2 ^ 66) 1 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_forsCount_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forsCount_users10 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 10) 293000000 ≤
      ENNReal.ofReal (0.707 / 2 ^ 129) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (5 / 2 ^ 109) 407 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_forsCount_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forsCount_users20 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 20) 293000000 ≤
      ENNReal.ofReal (0.548 / 2 ^ 125) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (5 / 2 ^ 105) 824 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_forsCount_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forsCount_users30 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 30) 293000000 ≤
      ENNReal.ofReal (0.685 / 2 ^ 122) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (7 / 2 ^ 102) 1264 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_forsCount_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_forsCount_users40 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 40) 293000000 ≤
      ENNReal.ofReal (0.630 / 2 ^ 119) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (7 / 2 ^ 99) 1708 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_forsCount_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-! ## The forest on the pruned key at 7,099 signatures -/

theorem coverMax_pruned_forsCount_users0 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 0) 7099 ≤
      ENNReal.ofReal (0.742 / 2 ^ 136) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (3 / 2 ^ 58) 1 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_forsCount_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forsCount_users10 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 10) 7099 ≤
      ENNReal.ofReal (0.739 / 2 ^ 128) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (1 / 2 ^ 106) 390 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_forsCount_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forsCount_users20 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 20) 7099 ≤
      ENNReal.ofReal (0.837 / 2 ^ 123) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (7 / 2 ^ 103) 829 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_forsCount_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forsCount_users30 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 30) 7099 ≤
      ENNReal.ofReal (0.857 / 2 ^ 119) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (1 / 2 ^ 96) 1261 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_forsCount_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_forsCount_users40 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 40) 7099 ≤
      ENNReal.ofReal (0.534 / 2 ^ 115) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (3 / 2 ^ 94) 1720 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_forsCount_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-- info: 'Sphincs.LeanSphincs.Forest.coverMax_full_forsCount_users30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMax_full_forsCount_users30

end Forest

end Sphincs.LeanSphincs
