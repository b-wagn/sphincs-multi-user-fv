import Sphincs.Proof.Reduction.Bits
import Sphincs.Proof.Parameters.Height24Fors
import Sphincs.Proof.Parameters.Height24Forest

/-!
# Strong unforgeability among `N` users

The game of `Model/MultiUserUnforgeability.lean`: `N` users, no corruption, the random-oracle
model. A scheme has `bits` bits of security among `N` users of whom each signs at most `r` times
(`HasSecurityBits`, `Model/BitSecurity.lean`) if every adversary whose own hash calls and the
verification of whose forgery take at most `q ≥ 1` hash calls wins with probability at most
`q / 2^bits`.

The theorems below give the bits of leanSphincs on a key of height 24, with FORS (24 trees of
height 10) and with the forest of WOTS (8 trees), under the signer-friendly code. An entry
`FORS / forest` of the tables is two theorems, for one number of users and one number of
signatures per user. The full key:

| users  | full, 293,000,000 | full, 336,700,000 |
|--------|-------------------|-------------------|
| 1      | 125 / 125         | 123 / 125         |
| `2^10` | 124 / 125         | 123 / 124         |
| `2^20` | 123 / 124         | 121 / 123         |
| `2^30` | 121 / 122         | 118 / 120         |
| `2^40` | 118 / 118         | 116 / 117         |

The key pruned to `2^8` and to `2^12` instances:

| users  | `2^8` kept, 7,099 | `2^8` kept, 8,154 | `2^12` kept, 101,900 |
|--------|-------------------|-------------------|----------------------|
| 1      | 125 / 125         | 125 / 125         | 125 / 125            |
| `2^10` | 124 / 125         | 121 / 124         | 124 / 125            |
| `2^20` | 120 / 122         | 117 / 120         | 121 / 123            |
| `2^30` | 116 / 119         | 113 / 116         | 117 / 119            |
| `2^40` | 113 / 115         | 111 / 113         | 114 / 116            |

Every entry is a lower bound on the bits: the tables compare what is proved, not the true
values. The generic bound for `N` users takes `log₂ N` bits from the bits of one user, 40 bits at
`2^40` users; here the entries at `2^40` users are between 7 and 14 below those at one user. At
few users the entries are near 125 for both few-time signatures: there the bound is dominated
by `6 / 2^128` per hash call, which does not depend on the few-time signature.

Every theorem is the same one-line proof from a certificate that the kernel checks by
evaluation. The theorem behind them holds for every valid shape of the key and every size of the
few-time signature (`Fors.hasSecurityBits_of_certificate`,
`Forest.hasSecurityBits_of_certificate`, `Proof/Reduction/Bits.lean`); `README.md` says how to
add a parameter set. The forest needs more than one tree: its key is hashed as `32 T` bytes,
which must differ from the 32 bytes of the nodes of the hypertree.
-/

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser

/-! ## FORS: the full key, 293,000,000 signatures -/

theorem fors_full_293M_users0 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 0) 293000000 125 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_293M_users0 (by decide +kernel)

theorem fors_full_293M_users10 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 10) 293000000 124 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_293M_users10 (by decide +kernel)

theorem fors_full_293M_users20 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 20) 293000000 123 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_293M_users20 (by decide +kernel)

theorem fors_full_293M_users30 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 30) 293000000 121 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_293M_users30 (by decide +kernel)

theorem fors_full_293M_users40 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 40) 293000000 118 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_293M_users40 (by decide +kernel)

/-! ## FORS: the full key, 336,700,000 signatures -/

theorem fors_full_336M_users0 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 0) 336700000 123 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_336M_users0 (by decide +kernel)

theorem fors_full_336M_users10 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 10) 336700000 123 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_336M_users10 (by decide +kernel)

theorem fors_full_336M_users20 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 20) 336700000 121 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_336M_users20 (by decide +kernel)

theorem fors_full_336M_users30 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 30) 336700000 118 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_336M_users30 (by decide +kernel)

theorem fors_full_336M_users40 :
    HasSecurityBits (scheme (Params.pruned 24 24) (fors 24 10)) adversaryWork
      (2 ^ 40) 336700000 116 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.full_336M_users40 (by decide +kernel)

/-! ## FORS: the key pruned to `2^8` instances, 7,099 signatures -/

theorem fors_kept8_7099_users0 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 0) 7099 125 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_7099_users0 (by decide +kernel)

theorem fors_kept8_7099_users10 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 10) 7099 124 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_7099_users10 (by decide +kernel)

theorem fors_kept8_7099_users20 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 20) 7099 120 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_7099_users20 (by decide +kernel)

theorem fors_kept8_7099_users30 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 30) 7099 116 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_7099_users30 (by decide +kernel)

theorem fors_kept8_7099_users40 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 40) 7099 113 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_7099_users40 (by decide +kernel)

/-! ## FORS: the key pruned to `2^8` instances, 8,154 signatures -/

theorem fors_kept8_8154_users0 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 0) 8154 125 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_8154_users0 (by decide +kernel)

theorem fors_kept8_8154_users10 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 10) 8154 121 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_8154_users10 (by decide +kernel)

theorem fors_kept8_8154_users20 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 20) 8154 117 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_8154_users20 (by decide +kernel)

theorem fors_kept8_8154_users30 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 30) 8154 113 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_8154_users30 (by decide +kernel)

theorem fors_kept8_8154_users40 :
    HasSecurityBits (scheme (Params.pruned 24 8) (fors 24 10)) adversaryWork
      (2 ^ 40) 8154 111 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept8_8154_users40 (by decide +kernel)

/-! ## FORS: the key pruned to `2^12` instances, 101,900 signatures -/

theorem fors_kept12_101900_users0 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 0) 101900 125 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_101900_users0 (by decide +kernel)

theorem fors_kept12_101900_users10 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 10) 101900 124 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_101900_users10 (by decide +kernel)

theorem fors_kept12_101900_users20 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 20) 101900 121 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_101900_users20 (by decide +kernel)

theorem fors_kept12_101900_users30 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 30) 101900 117 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_101900_users30 (by decide +kernel)

theorem fors_kept12_101900_users40 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 40) 101900 114 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_101900_users40 (by decide +kernel)

/-! ## The forest: the full key, 293,000,000 signatures -/

theorem forest_full_293M_users0 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 0) 293000000 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_293M_users0 (by decide +kernel)

theorem forest_full_293M_users10 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 10) 293000000 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_293M_users10 (by decide +kernel)

theorem forest_full_293M_users20 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 20) 293000000 124 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_293M_users20 (by decide +kernel)

theorem forest_full_293M_users30 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 30) 293000000 122 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_293M_users30 (by decide +kernel)

theorem forest_full_293M_users40 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 40) 293000000 118 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_293M_users40 (by decide +kernel)

/-! ## The forest: the full key, 336,700,000 signatures -/

theorem forest_full_336M_users0 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 0) 336700000 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_336M_users0 (by decide +kernel)

theorem forest_full_336M_users10 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 10) 336700000 124 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_336M_users10 (by decide +kernel)

theorem forest_full_336M_users20 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 20) 336700000 123 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_336M_users20 (by decide +kernel)

theorem forest_full_336M_users30 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 30) 336700000 120 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_336M_users30 (by decide +kernel)

theorem forest_full_336M_users40 :
    HasSecurityBits (scheme (Params.pruned 24 24) (forest 8)) adversaryWork
      (2 ^ 40) 336700000 117 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.full_336M_users40 (by decide +kernel)

/-! ## The forest: the key pruned to `2^8` instances, 7,099 signatures -/

theorem forest_kept8_7099_users0 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 0) 7099 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_7099_users0 (by decide +kernel)

theorem forest_kept8_7099_users10 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 10) 7099 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_7099_users10 (by decide +kernel)

theorem forest_kept8_7099_users20 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 20) 7099 122 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_7099_users20 (by decide +kernel)

theorem forest_kept8_7099_users30 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 30) 7099 119 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_7099_users30 (by decide +kernel)

theorem forest_kept8_7099_users40 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 40) 7099 115 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_7099_users40 (by decide +kernel)

/-! ## The forest: the key pruned to `2^8` instances, 8,154 signatures -/

theorem forest_kept8_8154_users0 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 0) 8154 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_8154_users0 (by decide +kernel)

theorem forest_kept8_8154_users10 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 10) 8154 124 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_8154_users10 (by decide +kernel)

theorem forest_kept8_8154_users20 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 20) 8154 120 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_8154_users20 (by decide +kernel)

theorem forest_kept8_8154_users30 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 30) 8154 116 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_8154_users30 (by decide +kernel)

theorem forest_kept8_8154_users40 :
    HasSecurityBits (scheme (Params.pruned 24 8) (forest 8)) adversaryWork
      (2 ^ 40) 8154 113 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept8_8154_users40 (by decide +kernel)

/-! ## The forest: the key pruned to `2^12` instances, 101,900 signatures -/

theorem forest_kept12_101900_users0 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 0) 101900 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_101900_users0 (by decide +kernel)

theorem forest_kept12_101900_users10 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 10) 101900 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_101900_users10 (by decide +kernel)

theorem forest_kept12_101900_users20 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 20) 101900 123 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_101900_users20 (by decide +kernel)

theorem forest_kept12_101900_users30 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 30) 101900 119 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_101900_users30 (by decide +kernel)

theorem forest_kept12_101900_users40 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 40) 101900 116 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_101900_users40 (by decide +kernel)

/-- info: 'Sphincs.LeanSphincs.fors_full_293M_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_full_293M_users40

/-- info: 'Sphincs.LeanSphincs.fors_kept8_7099_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_kept8_7099_users40

/-- info: 'Sphincs.LeanSphincs.fors_kept12_101900_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_kept12_101900_users40

/-- info: 'Sphincs.LeanSphincs.forest_full_336M_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_full_336M_users40

/-- info: 'Sphincs.LeanSphincs.forest_kept8_8154_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_kept8_8154_users40

/-- info: 'Sphincs.LeanSphincs.forest_kept12_101900_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_kept12_101900_users40

end Sphincs.LeanSphincs
