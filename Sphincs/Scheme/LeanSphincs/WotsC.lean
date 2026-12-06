import Sphincs.Scheme.LeanSphincs.Hashing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# leanSphincs: WOTS+C

The one-time signature of SPHINCS+C: `v` chains of `2^w` positions and no checksum chains. A
message is hashed together with a counter into `v` digits; the signer searches the counter until
the digits sum to `T`, and reveals chain `i` at the position of digit `i`.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs.WotsC

variable (p : Params)

/-! ## The encoding -/

/-- The bit offset of digit `i`: FIPS 205's `base_2b`, the most significant digit of each byte
first. -/
def digitOffset (i : ℕ) : ℕ :=
  8 * (i / (8 / p.winternitzBits)) + (8 - p.winternitzBits) -
    p.winternitzBits * (i % (8 / p.winternitzBits))

/-- The `v` digits of a 16-byte hash. -/
def digits (digest : Digest) : Fin p.chains → ℕ := fun i =>
  (digest.extractLsb' (digitOffset p i.val) p.winternitzBits).toNat

/-- The address of a key: leaf `leaf` of tree `tree` of layer `layer`. -/
def address (layer tree leaf : ℕ) (kind : AddressType) : Address :=
  { layer, tree, kind, keyPair := leaf }

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- `Enc(P, M, c)`: the digits of `Th(P, ADRS, M ‖ BE32(c))`, if they sum to `T`. -/
def encode (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes) (counter : Counter) :
    m (Option (Fin p.chains → ℕ)) := do
  let digest ← Hashing.tweakable parameter (address layer tree leaf .wotsEncoding)
    (message ++ bytesBE 4 counter.toNat)
  return if ∑ i, digits p digest i = p.targetSum then some (digits p digest) else none

/-! ## Chains -/

/-- `steps` steps of a chain from position `start`; the step that leaves position `j` is hashed
at address `j`. -/
def chain (parameter : Digest) (address : Address) : ℕ → ℕ → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
    let next ← Hashing.tweakable parameter { address with hashOrIndex := start } (bytes 16 value)
    chain parameter address (start + 1) steps next

/-- The starts of the `v` chains, two per derivation: derivation `t` gives chain `2 t` its first
16 bytes and chain `2 t + 1` its last 16. -/
def secrets (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) :
    m (Fin p.chains → Digest) := do
  let outputs ← sequenceFin (p.chains / 2) fun t =>
    Hashing.derive parameter seed
      { address layer tree leaf .wotsPrf with chainOrHeight := 2 * t.val }
  return fun i =>
    if h : i.val / 2 < p.chains / 2 then half i.val (outputs ⟨i.val / 2, h⟩) else 0

/-- `T_v` of the `v` chain ends: the leaf of the layer's tree. -/
def leafHash (parameter : Digest) (layer tree leaf : ℕ) (ends : Fin p.chains → Digest) :
    m Digest :=
  Hashing.tweakable parameter (address layer tree leaf .wotsPk)
    (List.ofFn fun i => bytes 16 (ends i)).flatten

/-- The leaf of a key, from the seed. -/
def publicKey (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) : m Digest := do
  let starts ← secrets p parameter seed layer tree leaf
  let ends ← sequenceFin p.chains fun i =>
    chain parameter { address layer tree leaf .wotsHash with chainOrHeight := i.val }
      0 (p.chainLength - 1) (starts i)
  leafHash p parameter layer tree leaf ends

/-! ## Signing and verification -/

/-- Counters tried per signature. -/
def counterLimit : ℕ := 2 ^ 32

/-- Try the counters from `counter` on; open the chains at the first valid encoding. -/
def signFrom (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) (message : Bytes) :
    ℕ → ℕ → m (Option (Counter × (Fin p.chains → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
    match ← encode p parameter layer tree leaf message (BitVec.ofNat 32 counter) with
    | some digit => do
      let starts ← secrets p parameter seed layer tree leaf
      let values ← sequenceFin p.chains fun i =>
        chain parameter { address layer tree leaf .wotsHash with chainOrHeight := i.val }
          0 (digit i) (starts i)
      return some (BitVec.ofNat 32 counter, values)
    | none => signFrom parameter seed layer tree leaf message attempts (counter + 1)

/-- The least counter with a valid encoding, and the chain values at its digits. -/
def sign (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) (message : Bytes) :
    m (Option (Counter × (Fin p.chains → Digest))) :=
  signFrom p parameter seed layer tree leaf message counterLimit 0

/-- The leaf a signature reaches, or `none` if its counter does not encode the message. -/
def leafFromSignature (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) (values : Fin p.chains → Digest) : m (Option Digest) := do
  let some digit ← encode p parameter layer tree leaf message counter | return none
  let ends ← sequenceFin p.chains fun i =>
    chain parameter { address layer tree leaf .wotsHash with chainOrHeight := i.val }
      (digit i) (p.chainLength - 1 - digit i) (values i)
  return some (← leafHash p parameter layer tree leaf ends)

end Sphincs.LeanSphincs.WotsC
