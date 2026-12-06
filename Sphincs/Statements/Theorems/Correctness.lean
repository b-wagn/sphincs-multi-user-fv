import Sphincs.Proof.Completeness.Game

/-!
# The signatures of the signer verify

Unforgeability says nothing about a scheme whose own signatures are rejected. For every valid
shape of the key, with FORS or with the forest:

* under every hash function, a signature that the signer returns for a generated key verifies
  (`verify_sign_fors`, `verify_sign_forest`);
* in the random-oracle game of `Model/Completeness.lean`, with `N` users and an adversary that
  chooses the messages adaptively and calls the hash oracle, no signature that the signing
  oracle returns is rejected (`rejectionProbability_fors`, `rejectionProbability_forest`).

The signer may still return `⊥`, when one of its two searches runs out of attempts. The
probability of that is bounded in `Statements/Theorems/Completeness.lean`.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

variable (p : Params)

/-! ## Under every hash function -/

theorem verify_sign_fors (hp : p.Valid) (k a : ℕ) (H : HashFun) (seed : Seed) (message : Message)
    {signature : Signature p (fors k a)}
    (h : eval H (sign p (fors k a) (eval H (keygenFromSeed p seed)).2 message) = some signature) :
    eval H (verify p (fors k a) (eval H (keygenFromSeed p seed)).1 message signature) = true :=
  eval_verify_sign_keygenFromSeed H p _ hp (fors_correct k a) seed message h

theorem verify_sign_forest (hp : p.Valid) (T : ℕ) (H : HashFun) (seed : Seed) (message : Message)
    {signature : Signature p (forest T)}
    (h : eval H (sign p (forest T) (eval H (keygenFromSeed p seed)).2 message) = some signature) :
    eval H (verify p (forest T) (eval H (keygenFromSeed p seed)).1 message signature) = true :=
  eval_verify_sign_keygenFromSeed H p _ hp (forest_correct T) seed message h

/-! ## In the random-oracle game -/

theorem rejectionProbability_fors (hp : p.Valid) (k a : ℕ) {N : ℕ}
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p (fors k a)) N) :
    Completeness.rejectionProbability (scheme p (fors k a)) adversary = 0 :=
  rejectionProbability_eq_zero p hp (fors_correct k a) (fors_agrees k a) adversary

theorem rejectionProbability_forest (hp : p.Valid) (T : ℕ) {N : ℕ}
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p (forest T)) N) :
    Completeness.rejectionProbability (scheme p (forest T)) adversary = 0 :=
  rejectionProbability_eq_zero p hp (forest_correct T) (forest_agrees T) adversary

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
