import Sphincs.Proof.Completeness.Schemes

/-!
# Completeness

In the game of `Model/Completeness.lean` the scheme fails if some signing request is answered by
`⊥` or by a signature that does not verify. For every valid shape `p` of the key under one of
the two codes of sphincs.art, with FORS or with the forest, for every number of users and every
adversary, whatever its numbers of signing requests and of hash calls, this happens with
probability

* at most `2^-245000` for a key that keeps every index (`fors_complete_full`,
  `forest_complete_full`);
* at most `2^-64000` for a key with at most 16 pruned levels (`fors_complete_pruned`,
  `forest_complete_pruned`).

The error comes from `⊥` alone: a signature that the signer returns verifies, under every hash
function (`verify_sign_fors`, `verify_sign_forest`), so in the game no signature of the signing
oracle is rejected (`rejectionProbability_fors`, `rejectionProbability_forest`).

That the signer rarely returns `⊥` is a property of the random oracle alone. The signer returns
`⊥` only when the walk of its randomizers or the counters of a WOTS+C key run out of attempts.
With overwhelming probability over the oracle there is no key, message and walk without a
candidate in the kept subtree, and no message of a WOTS+C key without a counter. Then no
adversary can find a request that fails.

The bound behind the numbers (`completenessError`, `Proof/Completeness/Error.lean`) counts every
walk, of which there are `2^768`. It says nothing for a key with 23 or more pruned levels.

The two codes of sphincs.art: 64 digits below 4 with sum 128, and 32 digits below 16 with sum
301.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

variable {p : Params}

/-! ## The completeness error -/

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

/-! ## A signature that the signer returns verifies -/

/-- Under every hash function, with FORS. -/
theorem verify_sign_fors (hp : p.Valid) (k a : ℕ) (H : HashFun) (seed : Seed) (message : Message)
    {signature : Signature p (fors k a)}
    (h : eval H (sign p (fors k a) (eval H (keygenFromSeed p seed)).2 message) = some signature) :
    eval H (verify p (fors k a) (eval H (keygenFromSeed p seed)).1 message signature) = true :=
  eval_verify_sign_keygenFromSeed H p _ hp (fors_correct k a) seed message h

/-- Under every hash function, with the forest. -/
theorem verify_sign_forest (hp : p.Valid) (T : ℕ) (H : HashFun) (seed : Seed) (message : Message)
    {signature : Signature p (forest T)}
    (h : eval H (sign p (forest T) (eval H (keygenFromSeed p seed)).2 message) = some signature) :
    eval H (verify p (forest T) (eval H (keygenFromSeed p seed)).1 message signature) = true :=
  eval_verify_sign_keygenFromSeed H p _ hp (forest_correct T) seed message h

/-- In the game, no signature of the signing oracle is rejected, with FORS. -/
theorem rejectionProbability_fors (hp : p.Valid) (k a : ℕ) {N : ℕ}
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p (fors k a)) N) :
    Completeness.rejectionProbability (scheme p (fors k a)) adversary = 0 :=
  rejectionProbability_eq_zero p hp (fors_correct k a) (fors_agrees k a) adversary

/-- In the game, no signature of the signing oracle is rejected, with the forest. -/
theorem rejectionProbability_forest (hp : p.Valid) (T : ℕ) {N : ℕ}
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p (forest T)) N) :
    Completeness.rejectionProbability (scheme p (forest T)) adversary = 0 :=
  rejectionProbability_eq_zero p hp (forest_correct T) (forest_agrees T) adversary

/-! ## Axioms -/

/-- info: 'Sphincs.LeanSphincs.fors_complete_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_complete_full

/-- info: 'Sphincs.LeanSphincs.fors_complete_pruned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fors_complete_pruned

/-- info: 'Sphincs.LeanSphincs.forest_complete_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_complete_full

/-- info: 'Sphincs.LeanSphincs.forest_complete_pruned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forest_complete_pruned

/-- info: 'Sphincs.LeanSphincs.verify_sign_fors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_sign_fors

/-- info: 'Sphincs.LeanSphincs.verify_sign_forest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_sign_forest

/-- info: 'Sphincs.LeanSphincs.rejectionProbability_fors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectionProbability_fors

/-- info: 'Sphincs.LeanSphincs.rejectionProbability_forest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectionProbability_forest

end Sphincs.LeanSphincs
