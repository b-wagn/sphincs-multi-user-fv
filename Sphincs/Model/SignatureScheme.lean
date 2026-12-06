import VCVio.OracleComp.ProbComp

/-!
# Signature schemes

The standard syntax: key generation, signing and verification. The signer keeps no state between
signatures.
-/

open OracleComp OracleSpec

namespace Sphincs

/-- Key generation, signing, and verification over the oracles `spec`. -/
structure SignatureScheme {ι : Type} (spec : OracleSpec ι) (PK SK Msg Sig : Type) where
  /-- `Gen → (pk, sk)`. -/
  keygen : OracleComp spec (PK × SK)
  /-- `Sign(sk, m) → σ ∈ Σ ∪ {⊥}`; `none` is the failure symbol `⊥`. -/
  sign : SK → Msg → OracleComp spec (Option Sig)
  /-- `Verify(pk, m, σ) → {0, 1}`. -/
  verify : PK → Msg → Sig → OracleComp spec Bool

end Sphincs
