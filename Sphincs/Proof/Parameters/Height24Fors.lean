import Sphincs.Proof.Parameters.Fors24x10

/-!
# FORS with 24 trees of height 10 on a key of height 24: the largest covered fraction

Certificates (`Cover/Certificate.lean`) for FORS with 24 trees of height 10, among `2^ν` users for
`ν = 0, 10, 20, 30, 40`: for the full key at 293,000,000 and at 336,700,000 signatures per user,
for the key pruned to `2^8` instances at 7,099 and at 8,154 signatures, and for the key pruned to
`2^12` instances at 101,900 and at 116,600 signatures. These are the limits of sphincs.art for one
user: of each pair the smaller is the limit with FORS, the larger the limit with the forest. The
kernel checks each certificate by evaluation. By `coverMax_le` a certificate with the value `q`
says `coverMax ≤ q`: the expected largest fraction of digests that the signatures of one of the
users cover is at most

| users  | full, 293,000,000 | full, 336,700,000 |
|--------|-------------------|-------------------|
| 1      | `0.644 / 2^127`   | `0.903 / 2^124`   |
| `2^10` | `0.583 / 2^126`   | `0.695 / 2^123`   |
| `2^20` | `0.843 / 2^124`   | `0.763 / 2^121`   |
| `2^30` | `0.794 / 2^121`   | `0.637 / 2^118`   |
| `2^40` | `0.613 / 2^118`   | `0.914 / 2^116`   |

on the full key, and on the pruned keys at most

| users  | `2^8` kept, 7,099 | `2^8` kept, 8,154 | `2^12` kept, 101,900 | `2^12` kept, 116,600 |
|--------|-------------------|-------------------|----------------------|----------------------|
| 1      | `0.628 / 2^131`   | `0.528 / 2^127`   | `0.666 / 2^130`      | `0.988 / 2^127`      |
| `2^10` | `0.875 / 2^125`   | `0.569 / 2^121`   | `0.655 / 2^125`      | `0.739 / 2^122`      |
| `2^20` | `0.679 / 2^120`   | `0.763 / 2^117`   | `0.780 / 2^121`      | `0.771 / 2^118`      |
| `2^30` | `0.523 / 2^116`   | `0.534 / 2^113`   | `0.533 / 2^117`      | `0.953 / 2^115`      |
| `2^40` | `0.518 / 2^113`   | `0.972 / 2^111`   | `0.988 / 2^115`      | `0.829 / 2^112`      |

One user is the baseline: a union bound over `N` users would give `N` times it. The tunings
were found by `Search.certificate` (`Cover/Search.lean`).
-/

open scoped ENNReal

namespace Sphincs.Cover.Fors.Height24

/-! ## The full key, 293,000,000 signatures -/

theorem full_293M_users0 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 0) (r := 293000000)
      { θ := 1 / 2 ^ 66, σ := 1, L := 140 } (644 / 1000 / 2 ^ 127) := by
  decide +kernel

theorem full_293M_users10 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 10) (r := 293000000)
      { θ := 5 / 2 ^ 107, σ := 429, L := 140 } (583 / 1000 / 2 ^ 126) := by
  decide +kernel

theorem full_293M_users20 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 20) (r := 293000000)
      { θ := 1 / 2 ^ 101, σ := 842, L := 140 } (843 / 1000 / 2 ^ 124) := by
  decide +kernel

theorem full_293M_users30 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 30) (r := 293000000)
      { θ := 1 / 2 ^ 98, σ := 1239, L := 140 } (794 / 1000 / 2 ^ 121) := by
  decide +kernel

theorem full_293M_users40 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 40) (r := 293000000)
      { θ := 7 / 2 ^ 98, σ := 1661, L := 140 } (613 / 1000 / 2 ^ 118) := by
  decide +kernel

/-! ## The full key, 336,700,000 signatures -/

theorem full_336M_users0 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 0) (r := 336700000)
      { θ := 1 / 2 ^ 66, σ := 1, L := 140 } (903 / 1000 / 2 ^ 124) := by
  decide +kernel

theorem full_336M_users10 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 10) (r := 336700000)
      { θ := 1 / 2 ^ 102, σ := 408, L := 140 } (695 / 1000 / 2 ^ 123) := by
  decide +kernel

theorem full_336M_users20 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 20) (r := 336700000)
      { θ := 7 / 2 ^ 101, σ := 842, L := 140 } (763 / 1000 / 2 ^ 121) := by
  decide +kernel

theorem full_336M_users30 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 30) (r := 336700000)
      { θ := 7 / 2 ^ 98, σ := 1252, L := 140 } (637 / 1000 / 2 ^ 118) := by
  decide +kernel

theorem full_336M_users40 :
    Certificate table_24_10 (h := 24) (b := 24) (ν := 40) (r := 336700000)
      { θ := 5 / 2 ^ 95, σ := 1639, L := 140 } (914 / 1000 / 2 ^ 116) := by
  decide +kernel

/-! ## The key pruned to `2^8` instances, 7,099 signatures -/

theorem kept8_7099_users0 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 0) (r := 7099)
      { θ := 3 / 2 ^ 58, σ := 1, L := 170 } (628 / 1000 / 2 ^ 131) := by
  decide +kernel

theorem kept8_7099_users10 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 10) (r := 7099)
      { θ := 3 / 2 ^ 104, σ := 435, L := 170 } (875 / 1000 / 2 ^ 125) := by
  decide +kernel

theorem kept8_7099_users20 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 20) (r := 7099)
      { θ := 3 / 2 ^ 99, σ := 851, L := 170 } (679 / 1000 / 2 ^ 120) := by
  decide +kernel

theorem kept8_7099_users30 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 30) (r := 7099)
      { θ := 5 / 2 ^ 96, σ := 1262, L := 170 } (523 / 1000 / 2 ^ 116) := by
  decide +kernel

theorem kept8_7099_users40 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 40) (r := 7099)
      { θ := 3 / 2 ^ 92, σ := 1696, L := 170 } (518 / 1000 / 2 ^ 113) := by
  decide +kernel

/-! ## The key pruned to `2^8` instances, 8,154 signatures -/

theorem kept8_8154_users0 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 0) (r := 8154)
      { θ := 3 / 2 ^ 58, σ := 1, L := 170 } (528 / 1000 / 2 ^ 127) := by
  decide +kernel

theorem kept8_8154_users10 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 10) (r := 8154)
      { θ := 1 / 2 ^ 99, σ := 431, L := 170 } (569 / 1000 / 2 ^ 121) := by
  decide +kernel

theorem kept8_8154_users20 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 20) (r := 8154)
      { θ := 7 / 2 ^ 97, σ := 850, L := 170 } (763 / 1000 / 2 ^ 117) := by
  decide +kernel

theorem kept8_8154_users30 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 30) (r := 8154)
      { θ := 5 / 2 ^ 93, σ := 1252, L := 170 } (534 / 1000 / 2 ^ 113) := by
  decide +kernel

theorem kept8_8154_users40 :
    Certificate table_24_10 (h := 24) (b := 8) (ν := 40) (r := 8154)
      { θ := 5 / 2 ^ 90, σ := 1663, L := 170 } (972 / 1000 / 2 ^ 111) := by
  decide +kernel

/-! ## The key pruned to `2^12` instances, 101,900 signatures -/

theorem kept12_101900_users0 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 0) (r := 101900)
      { θ := 1 / 2 ^ 256, σ := 1, L := 170 } (666 / 1000 / 2 ^ 130) := by
  decide +kernel

theorem kept12_101900_users10 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 10) (r := 101900)
      { θ := 5 / 2 ^ 105, σ := 435, L := 170 } (655 / 1000 / 2 ^ 125) := by
  decide +kernel

theorem kept12_101900_users20 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 20) (r := 101900)
      { θ := 7 / 2 ^ 101, σ := 841, L := 170 } (780 / 1000 / 2 ^ 121) := by
  decide +kernel

theorem kept12_101900_users30 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 30) (r := 101900)
      { θ := 3 / 2 ^ 96, σ := 1276, L := 170 } (533 / 1000 / 2 ^ 117) := by
  decide +kernel

theorem kept12_101900_users40 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 40) (r := 101900)
      { θ := 5 / 2 ^ 94, σ := 1650, L := 170 } (988 / 1000 / 2 ^ 115) := by
  decide +kernel

/-! ## The key pruned to `2^12` instances, 116,600 signatures -/

theorem kept12_116600_users0 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 0) (r := 116600)
      { θ := 1 / 2 ^ 256, σ := 1, L := 170 } (988 / 1000 / 2 ^ 127) := by
  decide +kernel

theorem kept12_116600_users10 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 10) (r := 116600)
      { θ := 3 / 2 ^ 101, σ := 437, L := 170 } (739 / 1000 / 2 ^ 122) := by
  decide +kernel

theorem kept12_116600_users20 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 20) (r := 116600)
      { θ := 7 / 2 ^ 98, σ := 841, L := 170 } (771 / 1000 / 2 ^ 118) := by
  decide +kernel

theorem kept12_116600_users30 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 30) (r := 116600)
      { θ := 5 / 2 ^ 94, σ := 1258, L := 170 } (953 / 1000 / 2 ^ 115) := by
  decide +kernel

theorem kept12_116600_users40 :
    Certificate table_24_10 (h := 24) (b := 12) (ν := 40) (r := 116600)
      { θ := 5 / 2 ^ 91, σ := 1677, L := 170 } (829 / 1000 / 2 ^ 112) := by
  decide +kernel

/-- A certificate as a bound on `coverMax`. -/
example : coverMax (LeanSphincs.Fors.Covers (k := 24) (a := 10)) 24 24 (2 ^ 40) 293000000 ≤
    ENNReal.ofReal ((613 / 1000 / 2 ^ 118 : ℚ) : ℝ) :=
  coverMax_le table_24_10_above full_293M_users40

end Sphincs.Cover.Fors.Height24
