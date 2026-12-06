import Sphincs.Model.MultiUserUnforgeability

/-!
# Completeness

`N` users generate their keys. An adversary with all public keys, the hash oracle and a signing
oracle for every user chooses the messages adaptively. The scheme fails if some signing request
is answered by `⊥` or by a signature that does not verify under the key of its user. The two ways
to fail are reported separately.
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.Completeness

open MultiUser

variable {ι : Type} {spec : OracleSpec ι} {PK SK Msg Sig : Type} {N : ℕ}

/-- Given all public keys and oracle access, choose the messages to sign. -/
structure Adversary {ι : Type} (spec : OracleSpec ι) (PK Msg Sig : Type) (N : ℕ) where
  main : (Fin N → PK) → OracleComp (spec + SigningSpec Msg Sig N) Unit

/-- What a run of the experiment reports. -/
structure Outcome where
  /-- Some signing request was answered by `⊥`. -/
  aborted : Bool
  /-- Some signing request was answered by a signature that does not verify. -/
  rejected : Bool
  /-- The signing requests of all users. -/
  requests : ℕ
  /-- The hash calls the adversary made itself. -/
  hashes : ℕ

/-- Some signing request failed. -/
def Outcome.failed (outcome : Outcome) : Bool := outcome.aborted || outcome.rejected

/-- The outcome so far, over the ambient oracles. -/
abbrev Run (spec : OracleSpec ι) : Type → Type := StateT Outcome (OracleComp spec)

/-- The adversary's own queries: each is counted with its cost and forwarded. -/
def ambientOracle (cost : spec.Domain → ℕ) : QueryImpl spec (Run spec) :=
  fun t => do
    modify fun outcome => { outcome with hashes := outcome.hashes + cost t }
    QueryImpl.ofLift spec (Run spec) t

/-- Sign with the requested user's key and verify the answer under that user's public key. Count
the request, and flag `⊥` and a signature that does not verify. -/
def signingOracle (scheme : SignatureScheme spec PK SK Msg Sig) (keys : Fin N → PK × SK) :
    QueryImpl (SigningSpec Msg Sig N) (Run spec) :=
  fun request => do
    let answer ← liftM (scheme.sign (keys request.user).2 request.message)
    let verified ← liftM (match answer with
      | none => (pure true : OracleComp spec Bool)
      | some signature => scheme.verify (keys request.user).1 request.message signature)
    modify fun outcome =>
      { outcome with
        aborted := outcome.aborted || answer.isNone
        rejected := outcome.rejected || !verified
        requests := outcome.requests + 1 }
    return answer

/-- The oracles of the adversary. -/
def adversaryOracles (cost : spec.Domain → ℕ) (scheme : SignatureScheme spec PK SK Msg Sig)
    (keys : Fin N → PK × SK) : QueryImpl (spec + SigningSpec Msg Sig N) (Run spec) :=
  ambientOracle cost + signingOracle scheme keys

/-- Generate `N` key pairs and run the adversary. -/
def experiment (cost : spec.Domain → ℕ) (scheme : SignatureScheme spec PK SK Msg Sig)
    (adversary : Adversary spec PK Msg Sig N) : OracleComp spec Outcome := do
  let keys ← Vector.ofFnM fun _ : Fin N => scheme.keygen
  let (_, outcome) ←
    (simulateQ (adversaryOracles cost scheme fun user => keys[user])
      (adversary.main fun user => keys[user].1)).run
        { aborted := false, rejected := false, requests := 0, hashes := 0 }
  return outcome

variable {Input Output : Type} [DecidableEq Input] [SampleableType Output]

/-- The experiment with one shared random oracle. -/
noncomputable def game
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) :
    ProbComp Outcome :=
  RandomOracleModel.run (experiment (RandomOracleModel.hashCost Input Output) scheme adversary)

/-- The probability that some signing request fails. -/
noncomputable def failureProbability
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) : ℝ≥0∞ :=
  Pr{let outcome ← game scheme adversary}[outcome.failed = true]

/-- The probability that some signing request is answered by a signature that does not verify. -/
noncomputable def rejectionProbability
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) : ℝ≥0∞ :=
  Pr{let outcome ← game scheme adversary}[outcome.rejected = true]

/-- With probability one, the adversary makes at most `q` signing requests. -/
def HasRequestBound
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) (q : ℕ) : Prop :=
  Pr{let outcome ← game scheme adversary}[outcome.requests ≤ q] = 1

/-- With probability one, the adversary makes at most `q` hash calls of its own. -/
def HasHashBound
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) (q : ℕ) : Prop :=
  Pr{let outcome ← game scheme adversary}[outcome.hashes ≤ q] = 1

/-- Completeness error `ε`: with `N` users, an adversary with at most `qS` signing requests and at
most `qH` hash calls of its own makes the scheme fail with probability at most `ε N qS qH`. The
hash budget matters: with the hash oracle an adversary can search for a message on which signing
fails. So does the number of users: it can search for the secret of any of `N` keys. -/
def HasCompletenessError
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (N qS qH : ℕ) (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N),
    HasRequestBound scheme adversary qS → HasHashBound scheme adversary qH →
      failureProbability scheme adversary ≤ ε N qS qH

end Sphincs.Completeness
