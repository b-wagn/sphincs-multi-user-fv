import Sphincs.Proof.Cover.ForsCertificates

/-!
# FORS among `N` users: the largest covered fraction

`coverMax covers h b N r` is the expected largest fraction of digests that the signatures of one
of `N` keys cover, when every key signs `r` times (`Statements/Cover.lean`). An attempt at a
forgery through a covered digest succeeds with at most this probability.

FORS has 24 trees of height 10 and the key has height 24. One user is the baseline; the generic
bound for `N` users is `N` times it.

| users  | full key, 293,000,000 signatures | pruned to `2^8` instances, 7,099 signatures |
|--------|----------------------------------|---------------------------------------------|
| 1      | `0.644 / 2^127`                  | `0.628 / 2^131`                             |
| `2^10` | `0.583 / 2^126`                  | `0.875 / 2^125`                             |
| `2^20` | `0.843 / 2^124`                  | `0.679 / 2^120`                             |
| `2^30` | `0.794 / 2^121`                  | `0.523 / 2^116`                             |
| `2^40` | `0.613 / 2^118`                  | `0.518 / 2^113`                             |
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs.Fors

open Sphincs.Cover

/-! ## The full key -/

theorem coverMax_full_users0 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 0) 293000000 ≤
      ENNReal.ofReal (0.644 / 2 ^ 127) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (1 / 2 ^ 66) 1 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users10 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 10) 293000000 ≤
      ENNReal.ofReal (0.583 / 2 ^ 126) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (5 / 2 ^ 107) 429 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users20 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 20) 293000000 ≤
      ENNReal.ofReal (0.843 / 2 ^ 124) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (1 / 2 ^ 101) 842 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users30 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 30) 293000000 ≤
      ENNReal.ofReal (0.794 / 2 ^ 121) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (1 / 2 ^ 98) 1239 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_full_users40 :
    coverMax (Covers (k := 24) (a := 10)) 24 24 (2 ^ 40) 293000000 ≤
      ENNReal.ofReal (0.613 / 2 ^ 118) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (7 / 2 ^ 98) 1661 140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_full_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-! ## The key pruned to `2^8` instances -/

theorem coverMax_pruned_users0 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 0) 7099 ≤
      ENNReal.ofReal (0.628 / 2 ^ 131) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (3 / 2 ^ 58) 1 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_users0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users10 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 10) 7099 ≤
      ENNReal.ofReal (0.875 / 2 ^ 125) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (3 / 2 ^ 104) 435 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_users10).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users20 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 20) 7099 ≤
      ENNReal.ofReal (0.679 / 2 ^ 120) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (3 / 2 ^ 99) 851 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_users20).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users30 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 30) 7099 ≤
      ENNReal.ofReal (0.523 / 2 ^ 116) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (5 / 2 ^ 96) 1262 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_users30).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

theorem coverMax_pruned_users40 :
    coverMax (Covers (k := 24) (a := 10)) 24 8 (2 ^ 40) 7099 ≤
      ENNReal.ofReal (0.518 / 2 ^ 113) := by
  refine (Cover.Fors.coverMax_le_of_bound_le (3 / 2 ^ 92) 1696 170 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Cover.Fors.bound_pruned_users40).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by norm_num)))

/-- info: 'Sphincs.LeanSphincs.Fors.coverMax_full_users30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMax_full_users30

/-- info: 'Sphincs.LeanSphincs.Fors.coverMax_pruned_users30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMax_pruned_users30

end Sphincs.LeanSphincs.Fors
