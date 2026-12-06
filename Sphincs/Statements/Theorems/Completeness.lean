import Sphincs.Proof.Completeness.Numbers
import Sphincs.Proof.Reduction.ForestGuards

/-!
# The signer does not fail

In the game of `Model/Completeness.lean` the scheme fails if some signing request is answered by
`⊥` or by a signature that does not verify. For every valid shape `p` of the key, with FORS or
with the forest, this happens with probability at most `completenessError`
(`Statements/Completeness.lean`), for every number of users and every adversary, whatever its
numbers of signing requests and of hash calls (`fors_complete`, `forest_complete`).

The reason is a property of the random oracle alone. The signer returns `⊥` only when the walk
of its randomizers or the counters of a WOTS+C key run out of attempts. With probability at
least `1 - completenessError` over the oracle there is no key, message and walk without a
candidate in the kept subtree, and no message of a WOTS+C key without a counter. Then no
adversary can find a request that fails. A signature that the signer returns always verifies
(`Statements/Theorems/Correctness.lean`).

In numbers, under the two codes of sphincs.art: at most `2^-245000` for a key that keeps every
index, and at most `2^-64000` when at most 16 levels are pruned. The bound says nothing for a
key with 23 or more pruned levels: `completenessError` counts every walk, of which there are
`2^768`.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

variable {p : Params}

/-! ## The completeness error -/

/-- **leanSphincs with FORS has completeness error `completenessError p 16`.** -/
theorem fors_complete (hp : p.Valid) (k a : ℕ) :
    Completeness.HasCompletenessError (scheme p (fors k a))
      fun _ _ _ => completenessError p 16 :=
  hasCompletenessError hp (fors_correct k a) (fors_agrees k a)
    fun H parameter seed tree leaf => by
      change (eval H (Fors.publicKey k a parameter seed tree leaf >>=
        fun x => pure (bytes 16 x))).length = 16
      rw [eval_bind, eval_pure, length_bytes]

/-- **leanSphincs with the forest of `T` trees has completeness error
`completenessError p (32 T)`.** -/
theorem forest_complete (hp : p.Valid) (T : ℕ) :
    Completeness.HasCompletenessError (scheme p (forest T))
      fun _ _ _ => completenessError p (32 * T) :=
  hasCompletenessError hp (forest_correct T) (forest_agrees T)
    fun H parameter seed tree leaf => by
      change (eval H (Forest.publicKey T parameter seed tree leaf >>=
        fun x => pure (Forest.keyBytes T x))).length = 32 * T
      rw [eval_bind, eval_pure, Forest.length_keyBytes]

/-! ## In numbers

The two codes of sphincs.art: 64 digits below 4 with sum 128, and 32 digits below 16 with sum
301. A counter encodes with probability `23195210617839120199658819909693679 / 2^128` under the
first and `337423398248302050297170415336696640 / 2^128` under the second
(`encodeProb_signerFriendly`, `encodeProb_compact`). -/

/-- **A key that keeps every index**: completeness error `2^-245000`, with FORS. -/
theorem fors_complete_full (hp : p.Valid)
    (hcode : (p.winternitzBits = 2 ∧ p.chains = 64 ∧ p.targetSum = 128) ∨
      (p.winternitzBits = 4 ∧ p.chains = 32 ∧ p.targetSum = 301))
    (hfull : p.keptHeight = p.totalHeight) (k a : ℕ) :
    Completeness.HasCompletenessError (scheme p (fors k a)) fun _ _ _ => 1 / 2 ^ 245000 :=
  hasCompletenessError_mono (fors_complete hp k a) fun _ _ _ =>
    completenessError_le_of_full hfull (encodeProb_ge hp hcode) (by norm_num)

/-- **A key with at most 16 pruned levels**: completeness error `2^-64000`, with FORS. -/
theorem fors_complete_pruned (hp : p.Valid)
    (hcode : (p.winternitzBits = 2 ∧ p.chains = 64 ∧ p.targetSum = 128) ∨
      (p.winternitzBits = 4 ∧ p.chains = 32 ∧ p.targetSum = 301))
    (hgap : p.totalHeight ≤ p.keptHeight + 16) (k a : ℕ) :
    Completeness.HasCompletenessError (scheme p (fors k a)) fun _ _ _ => 1 / 2 ^ 64000 :=
  hasCompletenessError_mono (fors_complete hp k a) fun _ _ _ =>
    completenessError_le_of_pruned hgap (encodeProb_ge hp hcode) (by norm_num)

/-- **A key that keeps every index**: completeness error `2^-245000`, with the forest. -/
theorem forest_complete_full (hp : p.Valid)
    (hcode : (p.winternitzBits = 2 ∧ p.chains = 64 ∧ p.targetSum = 128) ∨
      (p.winternitzBits = 4 ∧ p.chains = 32 ∧ p.targetSum = 301))
    (hfull : p.keptHeight = p.totalHeight) {T : ℕ} (hT : T ≤ 64) :
    Completeness.HasCompletenessError (scheme p (forest T)) fun _ _ _ => 1 / 2 ^ 245000 :=
  hasCompletenessError_mono (forest_complete hp T) fun _ _ _ =>
    completenessError_le_of_full hfull (encodeProb_ge hp hcode) (by omega)

/-- **A key with at most 16 pruned levels**: completeness error `2^-64000`, with the forest. -/
theorem forest_complete_pruned (hp : p.Valid)
    (hcode : (p.winternitzBits = 2 ∧ p.chains = 64 ∧ p.targetSum = 128) ∨
      (p.winternitzBits = 4 ∧ p.chains = 32 ∧ p.targetSum = 301))
    (hgap : p.totalHeight ≤ p.keptHeight + 16) {T : ℕ} (hT : T ≤ 64) :
    Completeness.HasCompletenessError (scheme p (forest T)) fun _ _ _ => 1 / 2 ^ 64000 :=
  hasCompletenessError_mono (forest_complete hp T) fun _ _ _ =>
    completenessError_le_of_pruned hgap (encodeProb_ge hp hcode) (by omega)

/-! ## The keys of height 24

The shapes of `Statements/Theorems/Unforgeability.lean`: the full key and the key pruned to
`2^8` instances, with FORS (24 trees of height 10) and with the forest (8 trees). -/

theorem Fors.complete_full :
    Completeness.HasCompletenessError (scheme (Params.pruned 24 24) (fors 24 10))
      fun _ _ _ => 1 / 2 ^ 245000 :=
  fors_complete_full (by decide) (Or.inl (by decide)) rfl 24 10

theorem Fors.complete_pruned :
    Completeness.HasCompletenessError (scheme (Params.pruned 24 8) (fors 24 10))
      fun _ _ _ => 1 / 2 ^ 64000 :=
  fors_complete_pruned (by decide) (Or.inl (by decide)) (by decide) 24 10

theorem Forest.complete_full :
    Completeness.HasCompletenessError (scheme (Params.pruned 24 24) (forest 8))
      fun _ _ _ => 1 / 2 ^ 245000 :=
  forest_complete_full (by decide) (Or.inl (by decide)) rfl (by decide)

theorem Forest.complete_pruned :
    Completeness.HasCompletenessError (scheme (Params.pruned 24 8) (forest 8))
      fun _ _ _ => 1 / 2 ^ 64000 :=
  forest_complete_pruned (by decide) (Or.inl (by decide)) (by decide) (by decide)

/-- info: 'Sphincs.LeanSphincs.fors_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_complete

/-- info: 'Sphincs.LeanSphincs.forest_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_complete

/-- info: 'Sphincs.LeanSphincs.Fors.complete_pruned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fors.complete_pruned

/-- info: 'Sphincs.LeanSphincs.Forest.complete_pruned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Forest.complete_pruned

end Sphincs.LeanSphincs
