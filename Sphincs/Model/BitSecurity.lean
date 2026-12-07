import Sphincs.Model.MultiUserUnforgeability

/-!
# Bit security among `N` users

The work of an adversary is a number of hash calls: those of the sources in a counting mode `Z`.
A scheme has `bits` bits of security among `N` users of whom each signs at most `r` times, if
every adversary with work at most `q ≥ 1` wins the game of `MultiUserUnforgeability.lean` with
probability at most `q / 2^bits`.
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.MultiUser

variable {PK SK Msg Sig : Type} {Input Output : Type} [DecidableEq Input] [SampleableType Output]
  [DecidableEq Msg] [DecidableEq Sig]

/-- The work of the adversary: its own hash calls and those of the verification of its
forgery. -/
def adversaryWork : Finset HashSource := {.adversary, .verifier}

/-- `bits` bits of security among `N` users in counting mode `Z`: every adversary that asks
every user for at most `r` signatures and whose work is at most `q ≥ 1`, both with probability
one, wins with probability at most `q / 2^bits`. -/
def HasSecurityBits
    (scheme : SignatureScheme (RandomOracleModel.World Input Output) PK SK Msg Sig)
    (Z : Finset HashSource) (N r bits : ℕ) : Prop :=
  ∀ (q : ℕ) (adversary : Adversary (RandomOracleModel.World Input Output) PK Msg Sig N), 1 ≤ q →
    HasRequestBound scheme adversary r → HasHashBound scheme Z adversary q →
      advantage scheme adversary ≤ q / 2 ^ bits

end Sphincs.MultiUser
