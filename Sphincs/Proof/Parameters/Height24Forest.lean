import Sphincs.Proof.Parameters.Forest8

/-!
# The forest with 8 trees on a key of height 24: the largest covered fraction

Certificates (`Cover/Certificate.lean`) for the forest with 8 trees, among `2^ν` users for
`ν = 0, 10, 20, 30, 40`: for the full key at 293,000,000 and at 336,700,000 signatures per user,
for the key pruned to `2^8` instances at 7,099 and at 8,154 signatures, and for the key pruned to
`2^12` instances at 101,900 and at 116,600 signatures. These are the limits of sphincs.art for one
user: of each pair the smaller is the limit with FORS, the larger the limit with the forest. The
kernel checks each certificate by evaluation. By `coverMax_le` a certificate with the value `q`
says `coverMax ≤ q`: the expected largest fraction of digests that the signatures of one of the
users cover is at most

| users  | full, 293,000,000 | full, 336,700,000 |
|--------|-------------------|-------------------|
| 1      | `0.535 / 2^131`   | `0.654 / 2^128`   |
| `2^10` | `0.707 / 2^129`   | `0.618 / 2^126`   |
| `2^20` | `0.548 / 2^125`   | `0.803 / 2^123`   |
| `2^30` | `0.685 / 2^122`   | `0.917 / 2^120`   |
| `2^40` | `0.630 / 2^119`   | `0.803 / 2^117`   |

on the full key, and on the pruned keys at most

| users  | `2^8` kept, 7,099 | `2^8` kept, 8,154 | `2^12` kept, 101,900 | `2^12` kept, 116,600 |
|--------|-------------------|-------------------|----------------------|----------------------|
| 1      | `0.742 / 2^136`   | `0.603 / 2^132`   | `0.826 / 2^135`      | `0.579 / 2^131`      |
| `2^10` | `0.739 / 2^128`   | `0.926 / 2^125`   | `0.680 / 2^128`      | `0.711 / 2^125`      |
| `2^20` | `0.837 / 2^123`   | `0.903 / 2^120`   | `0.574 / 2^123`      | `0.529 / 2^120`      |
| `2^30` | `0.857 / 2^119`   | `0.828 / 2^116`   | `0.507 / 2^119`      | `0.847 / 2^117`      |
| `2^40` | `0.534 / 2^115`   | `0.947 / 2^113`   | `0.578 / 2^116`      | `0.893 / 2^114`      |

One user is the baseline: a union bound over `N` users would give `N` times it. The tunings
were found by `Search.certificate` (`Cover/Search.lean`).
-/

open scoped ENNReal

namespace Sphincs.Cover.Forest.Height24

/-! ## The full key, 293,000,000 signatures -/

theorem full_293M_users0 :
    Certificate table_8 (h := 24) (b := 24) (ν := 0) (r := 293000000)
      { θ := 1 / 2 ^ 66, σ := 1, L := 140 } (535 / 1000 / 2 ^ 131) := by
  decide +kernel

theorem full_293M_users10 :
    Certificate table_8 (h := 24) (b := 24) (ν := 10) (r := 293000000)
      { θ := 5 / 2 ^ 109, σ := 407, L := 140 } (707 / 1000 / 2 ^ 129) := by
  decide +kernel

theorem full_293M_users20 :
    Certificate table_8 (h := 24) (b := 24) (ν := 20) (r := 293000000)
      { θ := 5 / 2 ^ 105, σ := 824, L := 140 } (548 / 1000 / 2 ^ 125) := by
  decide +kernel

theorem full_293M_users30 :
    Certificate table_8 (h := 24) (b := 24) (ν := 30) (r := 293000000)
      { θ := 7 / 2 ^ 102, σ := 1264, L := 140 } (685 / 1000 / 2 ^ 122) := by
  decide +kernel

theorem full_293M_users40 :
    Certificate table_8 (h := 24) (b := 24) (ν := 40) (r := 293000000)
      { θ := 7 / 2 ^ 99, σ := 1708, L := 140 } (630 / 1000 / 2 ^ 119) := by
  decide +kernel

/-! ## The full key, 336,700,000 signatures -/

theorem full_336M_users0 :
    Certificate table_8 (h := 24) (b := 24) (ν := 0) (r := 336700000)
      { θ := 1 / 2 ^ 66, σ := 1, L := 140 } (654 / 1000 / 2 ^ 128) := by
  decide +kernel

theorem full_336M_users10 :
    Certificate table_8 (h := 24) (b := 24) (ν := 10) (r := 336700000)
      { θ := 1 / 2 ^ 104, σ := 406, L := 140 } (618 / 1000 / 2 ^ 126) := by
  decide +kernel

theorem full_336M_users20 :
    Certificate table_8 (h := 24) (b := 24) (ν := 20) (r := 336700000)
      { θ := 7 / 2 ^ 103, σ := 816, L := 140 } (803 / 1000 / 2 ^ 123) := by
  decide +kernel

theorem full_336M_users30 :
    Certificate table_8 (h := 24) (b := 24) (ν := 30) (r := 336700000)
      { θ := 5 / 2 ^ 99, σ := 1274, L := 140 } (917 / 1000 / 2 ^ 120) := by
  decide +kernel

theorem full_336M_users40 :
    Certificate table_8 (h := 24) (b := 24) (ν := 40) (r := 336700000)
      { θ := 5 / 2 ^ 96, σ := 1733, L := 140 } (803 / 1000 / 2 ^ 117) := by
  decide +kernel

/-! ## The key pruned to `2^8` instances, 7,099 signatures -/

theorem kept8_7099_users0 :
    Certificate table_8 (h := 24) (b := 8) (ν := 0) (r := 7099)
      { θ := 3 / 2 ^ 58, σ := 1, L := 170 } (742 / 1000 / 2 ^ 136) := by
  decide +kernel

theorem kept8_7099_users10 :
    Certificate table_8 (h := 24) (b := 8) (ν := 10) (r := 7099)
      { θ := 1 / 2 ^ 106, σ := 390, L := 170 } (739 / 1000 / 2 ^ 128) := by
  decide +kernel

theorem kept8_7099_users20 :
    Certificate table_8 (h := 24) (b := 8) (ν := 20) (r := 7099)
      { θ := 7 / 2 ^ 103, σ := 829, L := 170 } (837 / 1000 / 2 ^ 123) := by
  decide +kernel

theorem kept8_7099_users30 :
    Certificate table_8 (h := 24) (b := 8) (ν := 30) (r := 7099)
      { θ := 1 / 2 ^ 96, σ := 1261, L := 170 } (857 / 1000 / 2 ^ 119) := by
  decide +kernel

theorem kept8_7099_users40 :
    Certificate table_8 (h := 24) (b := 8) (ν := 40) (r := 7099)
      { θ := 3 / 2 ^ 94, σ := 1720, L := 170 } (534 / 1000 / 2 ^ 115) := by
  decide +kernel

/-! ## The key pruned to `2^8` instances, 8,154 signatures -/

theorem kept8_8154_users0 :
    Certificate table_8 (h := 24) (b := 8) (ν := 0) (r := 8154)
      { θ := 3 / 2 ^ 58, σ := 1, L := 170 } (603 / 1000 / 2 ^ 132) := by
  decide +kernel

theorem kept8_8154_users10 :
    Certificate table_8 (h := 24) (b := 8) (ν := 10) (r := 8154)
      { θ := 3 / 2 ^ 104, σ := 402, L := 170 } (926 / 1000 / 2 ^ 125) := by
  decide +kernel

theorem kept8_8154_users20 :
    Certificate table_8 (h := 24) (b := 8) (ν := 20) (r := 8154)
      { θ := 7 / 2 ^ 100, σ := 817, L := 170 } (903 / 1000 / 2 ^ 120) := by
  decide +kernel

theorem kept8_8154_users30 :
    Certificate table_8 (h := 24) (b := 8) (ν := 30) (r := 8154)
      { θ := 1 / 2 ^ 93, σ := 1264, L := 170 } (828 / 1000 / 2 ^ 116) := by
  decide +kernel

theorem kept8_8154_users40 :
    Certificate table_8 (h := 24) (b := 8) (ν := 40) (r := 8154)
      { θ := 5 / 2 ^ 92, σ := 1704, L := 170 } (947 / 1000 / 2 ^ 113) := by
  decide +kernel

/-! ## The key pruned to `2^12` instances, 101,900 signatures -/

theorem kept12_101900_users0 :
    Certificate table_8 (h := 24) (b := 12) (ν := 0) (r := 101900)
      { θ := 1 / 2 ^ 256, σ := 1, L := 170 } (826 / 1000 / 2 ^ 135) := by
  decide +kernel

theorem kept12_101900_users10 :
    Certificate table_8 (h := 24) (b := 12) (ν := 10) (r := 101900)
      { θ := 1 / 2 ^ 106, σ := 388, L := 170 } (680 / 1000 / 2 ^ 128) := by
  decide +kernel

theorem kept12_101900_users20 :
    Certificate table_8 (h := 24) (b := 12) (ν := 20) (r := 101900)
      { θ := 5 / 2 ^ 103, σ := 822, L := 170 } (574 / 1000 / 2 ^ 123) := by
  decide +kernel

theorem kept12_101900_users30 :
    Certificate table_8 (h := 24) (b := 12) (ν := 30) (r := 101900)
      { θ := 5 / 2 ^ 99, σ := 1258, L := 170 } (507 / 1000 / 2 ^ 119) := by
  decide +kernel

theorem kept12_101900_users40 :
    Certificate table_8 (h := 24) (b := 12) (ν := 40) (r := 101900)
      { θ := 3 / 2 ^ 95, σ := 1706, L := 170 } (578 / 1000 / 2 ^ 116) := by
  decide +kernel

/-! ## The key pruned to `2^12` instances, 116,600 signatures -/

theorem kept12_116600_users0 :
    Certificate table_8 (h := 24) (b := 12) (ν := 0) (r := 116600)
      { θ := 1 / 2 ^ 256, σ := 1, L := 170 } (579 / 1000 / 2 ^ 131) := by
  decide +kernel

theorem kept12_116600_users10 :
    Certificate table_8 (h := 24) (b := 12) (ν := 10) (r := 116600)
      { θ := 5 / 2 ^ 105, σ := 402, L := 170 } (711 / 1000 / 2 ^ 125) := by
  decide +kernel

theorem kept12_116600_users20 :
    Certificate table_8 (h := 24) (b := 12) (ν := 20) (r := 116600)
      { θ := 5 / 2 ^ 100, σ := 838, L := 170 } (529 / 1000 / 2 ^ 120) := by
  decide +kernel

theorem kept12_116600_users30 :
    Certificate table_8 (h := 24) (b := 12) (ν := 30) (r := 116600)
      { θ := 1 / 2 ^ 94, σ := 1258, L := 170 } (847 / 1000 / 2 ^ 117) := by
  decide +kernel

theorem kept12_116600_users40 :
    Certificate table_8 (h := 24) (b := 12) (ν := 40) (r := 116600)
      { θ := 5 / 2 ^ 93, σ := 1704, L := 170 } (893 / 1000 / 2 ^ 114) := by
  decide +kernel

/-- A certificate as a bound on `coverMax`. -/
example : coverMax (LeanSphincs.Forest.Covers (T := 8)) 24 24 (2 ^ 40) 336700000 ≤
    ENNReal.ofReal ((803 / 1000 / 2 ^ 117 : ℚ) : ℝ) :=
  coverMax_le table_8_above full_336M_users40

end Sphincs.Cover.Forest.Height24
