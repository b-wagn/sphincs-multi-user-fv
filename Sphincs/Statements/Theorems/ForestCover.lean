import Sphincs.Proof.Cover.ForestCertificates

/-!
# The forest of WOTS among `N` users: the largest covered fraction

`coverMax covers h b N r` is the expected largest fraction of digests that the signatures of one
of `N` keys cover, when every key signs `r` times (`Statements/Cover.lean`). An attempt at a
forgery through a covered digest succeeds with at most this probability.

The forest has 8 trees and the key has height 24. One user is the baseline; the generic bound
for `N` users is `N` times it.

| users  | full key, 336,700,000 signatures | pruned to `2^8` instances, 8,154 signatures |
|--------|----------------------------------|---------------------------------------------|
| 1      | `0.654 / 2^128`                  | `0.603 / 2^132`                             |
| `2^10` | `0.618 / 2^126`                  | `0.926 / 2^125`                             |
| `2^20` | `0.803 / 2^123`                  | `0.903 / 2^120`                             |
| `2^30` | `0.917 / 2^120`                  | `0.828 / 2^116`                             |
| `2^40` | `0.803 / 2^117`                  | `0.947 / 2^113`                             |
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs.Forest

open Sphincs.Cover

/-! ## The full key -/

theorem coverMax_full_users0 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 0) 336700000 ≤
      ENNReal.ofReal (0.654 / 2 ^ 128) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (1 / 2 ^ 66) 1 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users10 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 10) 336700000 ≤
      ENNReal.ofReal (0.618 / 2 ^ 126) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (1 / 2 ^ 104) 406 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users20 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 20) 336700000 ≤
      ENNReal.ofReal (0.803 / 2 ^ 123) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (7 / 2 ^ 103) 816 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users30 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 30) 336700000 ≤
      ENNReal.ofReal (0.917 / 2 ^ 120) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (5 / 2 ^ 99) 1274 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users40 :
    coverMax (Covers (T := 8)) 24 24 (2 ^ 40) 336700000 ≤
      ENNReal.ofReal (0.803 / 2 ^ 117) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (5 / 2 ^ 96) 1733 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_full_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-! ## The key pruned to `2^8` instances -/

theorem coverMax_pruned_users0 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 0) 8154 ≤
      ENNReal.ofReal (0.603 / 2 ^ 132) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (3 / 2 ^ 58) 1 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users10 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 10) 8154 ≤
      ENNReal.ofReal (0.926 / 2 ^ 125) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (3 / 2 ^ 104) 402 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users20 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 20) 8154 ≤
      ENNReal.ofReal (0.903 / 2 ^ 120) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (7 / 2 ^ 100) 817 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users30 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 30) 8154 ≤
      ENNReal.ofReal (0.828 / 2 ^ 116) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (1 / 2 ^ 93) 1264 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users40 :
    coverMax (Covers (T := 8)) 24 8 (2 ^ 40) 8154 ≤
      ENNReal.ofReal (0.947 / 2 ^ 113) := by
  refine (Cover.Forest.coverMax_le_of_bound_le (5 / 2 ^ 92) 1704 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Forest.bound_pruned_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-- info: 'Sphincs.LeanSphincs.Forest.coverMax_full_users30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMax_full_users30

/-- info: 'Sphincs.LeanSphincs.Forest.coverMax_pruned_users30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMax_pruned_users30

end Sphincs.LeanSphincs.Forest
