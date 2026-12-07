import Sphincs.Proof.Reduction.Bits
import Sphincs.Proof.Parameters.Height24Fors
import Sphincs.Proof.Parameters.Height24Forest

/-!
# Strong unforgeability among `N` users

The game of `Model/MultiUserUnforgeability.lean`: `N` users, no corruption, the random-oracle
model. A scheme has `bits` bits of security among at most `N` users of whom each signs at most
`r` times (`HasSecurityBits`, `Model/BitSecurity.lean`) if, for every number of users up to `N`,
every adversary whose work is at most `q ≥ 1` wins with probability at most `q / 2^bits`. The
work (`adversaryWork`) is the number of hash calls of the adversary itself and of the
verification of its forgery. Key generation and signing are not counted.

The theorems below give the bits of leanSphincs with FORS (24 trees of height 10) and with the
forest of WOTS (8 trees). The key is one tree of height 24 under the code of 64 chains of 4
positions (`Params.pruned 24 b`): the full key, and the key pruned to `2^8` and to `2^12`
instances. The numbers of signatures per user are the limits of sphincs.art for one user: of
each pair the smaller is its limit with FORS, the larger its limit with the forest. An entry
`FORS / forest` of the tables is two theorems. The full key:

| users  | full, 293,000,000 | full, 336,700,000 |
|--------|-------------------|-------------------|
| 1      | 125 / 125         | 123 / 125         |
| `2^10` | 124 / 125         | 123 / 124         |
| `2^20` | 123 / 124         | 121 / 123         |
| `2^30` | 121 / 122         | 118 / 120         |
| `2^40` | 118 / 118         | 116 / 117         |

The pruned keys:

| users  | `2^8` kept, 7,099 | `2^8` kept, 8,154 | `2^12` kept, 101,900 | `2^12` kept, 116,600 |
|--------|-------------------|-------------------|----------------------|----------------------|
| 1      | 125 / 125         | 125 / 125         | 125 / 125            | 125 / 125            |
| `2^10` | 124 / 125         | 121 / 124         | 124 / 125            | 122 / 124            |
| `2^20` | 120 / 122         | 117 / 120         | 121 / 123            | 118 / 120            |
| `2^30` | 116 / 119         | 113 / 116         | 117 / 119            | 115 / 117            |
| `2^40` | 113 / 115         | 111 / 113         | 114 / 116            | 112 / 114            |

Every entry is a lower bound on the bits. No attack is formalized: the tables compare what is
proved, not the true values. `README.md` says how to read them: where the entries are capped by
a term that does not depend on the few-time signature, and which two entries are lowered by a
term of the proof that no attack stands behind.

The scheme with FORS follows version 3 of sphincs.art. The scheme with the forest is the forest
of its version 2.1 in the frame of the scheme of version 3, which is not a scheme of sphincs.art
(`Scheme/LeanSphincs/Parameters.lean`).

Every theorem is the same one-line proof from a certificate that the kernel checks by
evaluation. The theorem behind them holds for every valid shape of the key and every size of the
few-time signature (`Fors.hasSecurityBits_of_certificate`,
`Forest.hasSecurityBits_of_certificate`, `Proof/Reduction/Bits.lean`); `README.md` says how to
add a parameter set. The forest needs more than one tree: its key is hashed as `32 T` bytes,
which must differ from the 32 bytes of the nodes of the hypertree. `Proof/Axioms.lean` prints
the axioms of every theorem of this file.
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

/-! ## FORS: the key pruned to `2^12` instances, 116,600 signatures -/

theorem fors_kept12_116600_users0 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 0) 116600 125 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_116600_users0 (by decide +kernel)

theorem fors_kept12_116600_users10 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 10) 116600 122 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_116600_users10 (by decide +kernel)

theorem fors_kept12_116600_users20 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 20) 116600 118 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_116600_users20 (by decide +kernel)

theorem fors_kept12_116600_users30 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 30) 116600 115 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_116600_users30 (by decide +kernel)

theorem fors_kept12_116600_users40 :
    HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
      (2 ^ 40) 116600 112 :=
  Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
    Cover.Fors.Height24.kept12_116600_users40 (by decide +kernel)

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

/-! ## The forest: the key pruned to `2^12` instances, 116,600 signatures -/

theorem forest_kept12_116600_users0 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 0) 116600 125 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_116600_users0 (by decide +kernel)

theorem forest_kept12_116600_users10 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 10) 116600 124 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_116600_users10 (by decide +kernel)

theorem forest_kept12_116600_users20 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 20) 116600 120 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_116600_users20 (by decide +kernel)

theorem forest_kept12_116600_users30 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 30) 116600 117 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_116600_users30 (by decide +kernel)

theorem forest_kept12_116600_users40 :
    HasSecurityBits (scheme (Params.pruned 24 12) (forest 8)) adversaryWork
      (2 ^ 40) 116600 114 :=
  Forest.hasSecurityBits_of_certificate (by decide) (by decide) (by decide)
    Cover.Forest.table_8_above Cover.Forest.Height24.kept12_116600_users40 (by decide +kernel)

/-! ## Axioms -/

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

/-- info: 'Sphincs.LeanSphincs.forest_kept12_116600_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_kept12_116600_users40

end Sphincs.LeanSphincs
