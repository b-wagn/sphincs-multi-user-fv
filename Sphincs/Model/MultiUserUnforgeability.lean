import Sphincs.Model.SignatureScheme
import Sphincs.Model.RandomOracleModel
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import VCVio.OracleComp.QueryTracking.CostModel

/-!
# Strong unforgeability with many users (MU-SUF-CMA)

`N` users generate their keys independently. The adversary gets all public keys, the hash oracle
and a signing oracle for every user. No secret key is revealed: there is no corruption. It outputs
a user, a message and a signature, and wins if the signature verifies under that user's key and
was not returned by the signing oracle for that user and message.

Besides the winning bit, the experiment reports the signing requests per user and every hash call
by its source.
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.MultiUser

/-- A signing request: a user and a message. -/
structure SignRequest (Msg : Type) (N : ℕ) where
  user : Fin N
  message : Msg
deriving DecidableEq

/-- A claimed forgery: a user, a message, and a signature. -/
structure Forgery (Msg Sig : Type) (N : ℕ) where
  user : Fin N
  message : Msg
  signature : Sig
deriving DecidableEq

variable {Msg Sig : Type} {N : ℕ}

/-- The request a forgery claims to answer. -/
def Forgery.request (forgery : Forgery Msg Sig N) : SignRequest Msg N :=
  ⟨forgery.user, forgery.message⟩

/-- A signing request returns a signature or `none`. -/
abbrev SigningSpec (Msg Sig : Type) (N : ℕ) : OracleSpec (SignRequest Msg N) :=
  SignRequest Msg N →ₒ Option Sig

/-! ## The signing transcript -/

namespace SigningTranscript

/-- The forgery's user/message/signature triple occurs in the table `Signed`. -/
def Contains [DecidableEq Msg] [DecidableEq Sig] (signed : QueryLog (SigningSpec Msg Sig N))
    (forgery : Forgery Msg Sig N) : Prop :=
  ∃ entry ∈ signed, entry.1 = forgery.request ∧ entry.2 = some forgery.signature

instance [DecidableEq Msg] [DecidableEq Sig] (signed : QueryLog (SigningSpec Msg Sig N))
    (forgery : Forgery Msg Sig N) : Decidable (Contains signed forgery) :=
  inferInstanceAs
    (Decidable (∃ entry ∈ signed, entry.1 = forgery.request ∧ entry.2 = some forgery.signature))

/-- The number of signing requests for `user` in `Signed`. -/
def requests (signed : QueryLog (SigningSpec Msg Sig N)) (user : Fin N) : ℕ :=
  signed.countP fun entry => decide (entry.1.user = user)

end SigningTranscript

/-! ## Counting hash calls -/

/-- Who makes a hash call. -/
inductive HashSource where
  /-- `q_H`: the adversary, directly. -/
  | adversary
  /-- `q_Gen`: key generation, summed over all users. -/
  | keygen
  /-- `q_Sign`: the signer, summed over all signing requests. -/
  | signer
  /-- `q_Verify`: the verification of the forgery. -/
  | verifier
deriving DecidableEq, Repr

instance : Fintype HashSource where
  elems := {.adversary, .keygen, .signer, .verifier}
  complete source := by cases source <;> simp

/-- A count per source of hash calls. -/
abbrev HashCounts := HashSource → ℕ

/-- `n` hash calls by `source`, and none by the others. -/
def HashCounts.single (source : HashSource) (n : ℕ) : HashCounts := Pi.single source n

variable {ι : Type} {spec : OracleSpec ι} {PK SK : Type}

/-- Run a computation, and also return the sum of `cost` over the queries it makes. -/
def countQueries {ω : Type} [AddCommMonoid ω] {α : Type} (cost : spec.Domain → ω)
    (computation : OracleComp spec α) : OracleComp spec (α × ω) :=
  (fun result => (result.1, Multiplicative.toAdd result.2)) <$>
    (simulateQ (addCostOracle cost) computation).run

/-! ## The experiment -/

/-- Given all public keys and oracle access, return a claimed forgery. -/
structure Adversary {ι : Type} (spec : OracleSpec ι) (PK Msg Sig : Type) (N : ℕ) where
  main : (Fin N → PK) → OracleComp (spec + SigningSpec Msg Sig N) (Forgery Msg Sig N)

/-- What a run of the experiment reports. -/
structure Outcome (N : ℕ) where
  /-- The forgery verifies and is fresh. -/
  wins : Bool
  /-- `q_S`: the signing requests per user. -/
  requests : Fin N → ℕ
  /-- The hash calls by source. -/
  hashes : HashCounts

/-- Hash counts and the table `Signed`, over the ambient oracles. -/
abbrev CountedRun (spec : OracleSpec ι) (Msg Sig : Type) (N : ℕ) : Type → Type :=
  AddWriterT HashCounts (StateT (QueryLog (SigningSpec Msg Sig N)) (OracleComp spec))

/-- Sign with the requested user's key, count the signer's hashes, and record the answer. -/
def signingOracle (cost : spec.Domain → ℕ) (scheme : SignatureScheme spec PK SK Msg Sig)
    (sk : Fin N → SK) : QueryImpl (SigningSpec Msg Sig N) (CountedRun spec Msg Sig N) :=
  fun request => do
    let (answer, signerCounts) ← liftM (countQueries
      (fun t => HashCounts.single .signer (cost t)) (scheme.sign (sk request.user) request.message))
    AddWriterT.addTell signerCounts
    liftM (modify (fun signed => signed ++ [⟨request, answer⟩]) :
      StateT (QueryLog (SigningSpec Msg Sig N)) (OracleComp spec) Unit)
    return answer

/-- The adversary's oracles: its own hash calls are counted and forwarded, and its signing requests
are answered by `signingOracle`. -/
def adversaryOracles (cost : spec.Domain → ℕ) (scheme : SignatureScheme spec PK SK Msg Sig)
    (sk : Fin N → SK) : QueryImpl (spec + SigningSpec Msg Sig N) (CountedRun spec Msg Sig N) :=
  (QueryImpl.ofLift spec
      (StateT (QueryLog (SigningSpec Msg Sig N)) (OracleComp spec))).withAddCost
        (fun t => HashCounts.single .adversary (cost t)) +
    signingOracle cost scheme sk

/-- Generate `N` key pairs, run the adversary, and check verification and freshness under the
forgery's user. -/
def experiment [DecidableEq Msg] [DecidableEq Sig] (cost : spec.Domain → ℕ)
    (scheme : SignatureScheme spec PK SK Msg Sig) (adversary : Adversary spec PK Msg Sig N) :
    OracleComp spec (Outcome N) := do
  let (keys, keygenCounts) ← countQueries (fun t => HashCounts.single .keygen (cost t))
    (Vector.ofFnM fun _ : Fin N => scheme.keygen)
  let ((forgery, interactionCounts), signed) ←
    (simulateQ (adversaryOracles cost scheme fun user => keys[user].2)
      (adversary.main fun user => keys[user].1)).run.run []
  let (verified, verifierCounts) ← countQueries (fun t => HashCounts.single .verifier (cost t))
    (scheme.verify keys[forgery.user].1 forgery.message forgery.signature)
  return {
    wins := verified && decide (¬SigningTranscript.Contains signed forgery)
    requests := SigningTranscript.requests signed
    hashes := keygenCounts + Multiplicative.toAdd interactionCounts + verifierCounts }

/-! ## The game in the random-oracle model -/

variable {Input Output : Type} [DecidableEq Input] [SampleableType Output]
  [DecidableEq Msg] [DecidableEq Sig]

/-- The experiment with one shared random oracle and unit cost per hash call. -/
noncomputable def game
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) :
    ProbComp (Outcome N) :=
  RandomOracleModel.run
    (experiment (RandomOracleModel.hashCost Input Output) scheme adversary)

/-- `Adv^{mu-suf-cma}(A)`: the probability that the adversary wins. -/
noncomputable def advantage
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) : ℝ≥0∞ :=
  Pr{let outcome ← game scheme adversary}[outcome.wins = true]

/-- With probability one, every user is asked for at most `r` signatures. -/
def HasRequestBound
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) (r : ℕ) : Prop :=
  Pr{let outcome ← game scheme adversary}[∀ user, outcome.requests user ≤ r] = 1

/-- With probability one, all users together are asked for at most `q` signatures. -/
def HasTotalRequestBound
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) (q : ℕ) : Prop :=
  Pr{let outcome ← game scheme adversary}[∑ user, outcome.requests user ≤ q] = 1

/-- With probability one, the sources in `Z` make at most `q` hash calls in total. -/
def HasHashBound
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (Z : Finset HashSource)
    (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N) (q : ℕ) : Prop :=
  Pr{let outcome ← game scheme adversary}[∑ source ∈ Z, outcome.hashes source ≤ q] = 1

end Sphincs.MultiUser
