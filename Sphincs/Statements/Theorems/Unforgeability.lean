import Sphincs.Proof.Reduction.Instances
import Sphincs.Statements.Theorems.Comparison

/-!
# Strong unforgeability among `N` users

The advantage in the game of `Model/MultiUserUnforgeability.lean`: `N` users, no corruption, the
random-oracle model; the adversary asks every user for at most `r` signatures, and its own hash
calls and the verification of its forgery take at most `qH` hash calls. For every valid shape
`p` of the key, with FORS or with the forest (`fors_unforgeable`, `forest_unforgeable`):

  `advantage ≤ qH · (coverMax + 6 / 2^128 + 2 N / 2^256)`
  `            + N (N - 1) / 2 · (2^(h + 36) + 4 qH) / 2^256`

(`forgeryBound`, `Statements/Unforgeability.lean`), `h` the total height of the key. The loss is
in the number of hash calls only: the number of users enters through `coverMax`, through the
guesses of a seed, and through the last term. Two users may have the same 128-bit parameter: the
last term is the probability that they do, `N (N - 1) / 2 / 2^128`, times `4 qH / 2^128` for
the hash calls that then meet a hash of both, and times `2^(h + 36) / 2^128` for the hashes of
their keys, in one of which they would then also have to agree. The few-time signature and the
number of signatures enter through `coverMax` only, so FORS and the forest compare as their
`coverMax` does.

For the keys of height 24 with FORS (24 trees of height 10) and with the forest (8 trees), the
theorems below insert the certified bounds on `coverMax` of `Theorems/ForsCover.lean`,
`Theorems/ForestCover.lean` and `Theorems/Comparison.lean`: the advantage is at most
`forgeryBound N qH 24 c` with `c` the entry of the tables there.

The forest needs more than one tree: its key is hashed as `32 T` bytes, which must differ from
the 32 bytes of the nodes of the hypertree.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.Cover

variable {p : Params} {N : ℕ}

/-! ## Every valid key -/

/-- **leanSphincs with FORS is strongly unforgeable among `N` users.** -/
theorem fors_unforgeable (hp : p.Valid) {k a : ℕ} (hv : Fors.Valid k a) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p (fors k a)) N)
    (hH : HasHashBound (scheme p (fors k a)) {.adversary, .verifier} adversary qH)
    (hR : HasRequestBound (scheme p (fors k a)) adversary r) :
    advantage (scheme p (fors k a)) adversary ≤
      forgeryBound N qH p.totalHeight
        (coverMax (Fors.Covers (k := k) (a := a)) p.totalHeight p.keptHeight N r) :=
  Fors.advantage_le_forgeryBound hp hv qH r adversary hH hR le_rfl

/-- **leanSphincs with the forest is strongly unforgeable among `N` users.** -/
theorem forest_unforgeable (hp : p.Valid) {T : ℕ} (hv : Forest.Valid T) (hT : T ≠ 1) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p (forest T)) N)
    (hH : HasHashBound (scheme p (forest T)) {.adversary, .verifier} adversary qH)
    (hR : HasRequestBound (scheme p (forest T)) adversary r) :
    advantage (scheme p (forest T)) adversary ≤
      forgeryBound N qH p.totalHeight
        (coverMax (Forest.Covers (T := T)) p.totalHeight p.keptHeight N r) :=
  Forest.advantage_le_forgeryBound hp hv hT qH r adversary hH hR le_rfl

/-- info: 'Sphincs.LeanSphincs.fors_unforgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_unforgeable

/-- info: 'Sphincs.LeanSphincs.forest_unforgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_unforgeable

/-! ## The keys of height 24 -/

namespace Fors

/-! ## FORS on the full key, 293,000,000 signatures per user -/

theorem advantage_full_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.644 / 2 ^ 127)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_users0

theorem advantage_full_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.583 / 2 ^ 126)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_users10

theorem advantage_full_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.843 / 2 ^ 124)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_users20

theorem advantage_full_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.794 / 2 ^ 121)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_users30

theorem advantage_full_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.613 / 2 ^ 118)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_users40

/-! ## FORS on the key pruned to `2^8` instances, 7,099 signatures per user -/

theorem advantage_pruned_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.628 / 2 ^ 131)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_users0

theorem advantage_pruned_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.875 / 2 ^ 125)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_users10

theorem advantage_pruned_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.679 / 2 ^ 120)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_users20

theorem advantage_pruned_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.523 / 2 ^ 116)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_users30

theorem advantage_pruned_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.518 / 2 ^ 113)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_users40

/-! ## FORS on the full key, 336,700,000 signatures per user -/

theorem advantage_full_forestCount_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.903 / 2 ^ 124)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_forestCount_users0

theorem advantage_full_forestCount_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.695 / 2 ^ 123)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_forestCount_users10

theorem advantage_full_forestCount_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.763 / 2 ^ 121)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_forestCount_users20

theorem advantage_full_forestCount_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.637 / 2 ^ 118)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_forestCount_users30

theorem advantage_full_forestCount_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (fors 24 10)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (fors 24 10)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.914 / 2 ^ 116)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_forestCount_users40

/-! ## FORS on the key pruned to `2^8` instances, 8,154 signatures per user -/

theorem advantage_pruned_forestCount_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.528 / 2 ^ 127)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_forestCount_users0

theorem advantage_pruned_forestCount_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.569 / 2 ^ 121)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_forestCount_users10

theorem advantage_pruned_forestCount_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.763 / 2 ^ 117)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_forestCount_users20

theorem advantage_pruned_forestCount_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.534 / 2 ^ 113)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_forestCount_users30

theorem advantage_pruned_forestCount_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (fors 24 10)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (fors 24 10)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (fors 24 10)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (fors 24 10)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.972 / 2 ^ 111)) :=
  advantage_le_forgeryBound (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_forestCount_users40

/-- info: 'Sphincs.LeanSphincs.Fors.advantage_full_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms advantage_full_users40

end Fors

namespace Forest

/-! ## The forest on the full key, 336,700,000 signatures per user -/

theorem advantage_full_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.654 / 2 ^ 128)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_users0

theorem advantage_full_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.618 / 2 ^ 126)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_users10

theorem advantage_full_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.803 / 2 ^ 123)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_users20

theorem advantage_full_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.917 / 2 ^ 120)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_users30

theorem advantage_full_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 336700000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.803 / 2 ^ 117)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 336700000 adversary hH hR
    coverMax_full_users40

/-! ## The forest on the key pruned to `2^8` instances, 8,154 signatures per user -/

theorem advantage_pruned_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.603 / 2 ^ 132)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_users0

theorem advantage_pruned_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.926 / 2 ^ 125)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_users10

theorem advantage_pruned_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.903 / 2 ^ 120)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_users20

theorem advantage_pruned_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.828 / 2 ^ 116)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_users30

theorem advantage_pruned_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 8154) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.947 / 2 ^ 113)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 8154 adversary hH hR
    coverMax_pruned_users40

/-! ## The forest on the full key, 293,000,000 signatures per user -/

theorem advantage_full_forsCount_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.535 / 2 ^ 131)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_forsCount_users0

theorem advantage_full_forsCount_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.707 / 2 ^ 129)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_forsCount_users10

theorem advantage_full_forsCount_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.548 / 2 ^ 125)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_forsCount_users20

theorem advantage_full_forsCount_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.685 / 2 ^ 122)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_forsCount_users30

theorem advantage_full_forsCount_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 24) (forest 8)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 24) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 24) (forest 8)) adversary 293000000) :
    advantage (scheme (Params.pruned 24 24) (forest 8)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.630 / 2 ^ 119)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 293000000 adversary hH hR
    coverMax_full_forsCount_users40

/-! ## The forest on the key pruned to `2^8` instances, 7,099 signatures per user -/

theorem advantage_pruned_forsCount_users0 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 0))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 0) qH 24 (ENNReal.ofReal (0.742 / 2 ^ 136)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_forsCount_users0

theorem advantage_pruned_forsCount_users10 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 10))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 10) qH 24 (ENNReal.ofReal (0.739 / 2 ^ 128)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_forsCount_users10

theorem advantage_pruned_forsCount_users20 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 20))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 20) qH 24 (ENNReal.ofReal (0.837 / 2 ^ 123)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_forsCount_users20

theorem advantage_pruned_forsCount_users30 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 30))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 30) qH 24 (ENNReal.ofReal (0.857 / 2 ^ 119)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_forsCount_users30

theorem advantage_pruned_forsCount_users40 (qH : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message
      (Signature (Params.pruned 24 8) (forest 8)) (2 ^ 40))
    (hH : HasHashBound (scheme (Params.pruned 24 8) (forest 8)) {.adversary, .verifier}
      adversary qH)
    (hR : HasRequestBound (scheme (Params.pruned 24 8) (forest 8)) adversary 7099) :
    advantage (scheme (Params.pruned 24 8) (forest 8)) adversary ≤
      forgeryBound (2 ^ 40) qH 24 (ENNReal.ofReal (0.534 / 2 ^ 115)) :=
  advantage_le_forgeryBound (by decide) (by decide) (by decide) qH 7099 adversary hH hR
    coverMax_pruned_forsCount_users40

/-- info: 'Sphincs.LeanSphincs.Forest.advantage_full_users40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms advantage_full_users40

end Forest

end Sphincs.LeanSphincs
