import Sphincs.Scheme.LeanSphincs.Parameters
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Pi

/-!
# leanSphincs: data

Hash values and keys. A hash output is 32 bytes, of which a node keeps the first 16.
Byte `j` of a value is its bits `8 j .. 8 j + 7`.
-/

namespace Sphincs.LeanSphincs

abbrev Bytes := List UInt8
/-- A node, a secret or a randomizer: 16 bytes. -/
abbrev Digest := BitVec 128
/-- A hash output: 32 bytes. -/
abbrev HashOutput := BitVec 256
abbrev Message := BitVec 256
/-- The master seed `S`. -/
abbrev Seed := BitVec 256
/-- The counter of a WOTS+C signature. -/
abbrev Counter := BitVec 32

/-- The first 16 bytes of a hash output. -/
def firstHalf (output : HashOutput) : Digest := output.extractLsb' 0 128

/-- The last 16 bytes of a hash output. -/
def secondHalf (output : HashOutput) : Digest := output.extractLsb' 128 128

/-- The half of a hash output that belongs to the `n`-th of a pair: the first for even `n`. -/
def half (n : ℕ) (output : HashOutput) : Digest :=
  if n % 2 = 0 then firstHalf output else secondHalf output

/-- A value as bytes, in order. -/
def bytes (byteCount : ℕ) (value : BitVec (8 * byteCount)) : Bytes :=
  List.ofFn fun i : Fin byteCount => UInt8.ofBitVec (value.extractLsb' (8 * i.val) 8)

/-- An integer as bytes, most significant first (FIPS 205's `toByte`). -/
def bytesBE (byteCount : ℕ) (value : ℕ) : Bytes :=
  (bytes byteCount (BitVec.ofNat (8 * byteCount) value)).reverse

/-- The integer of a byte string, most significant first (FIPS 205's `toInt`). -/
def toInt (input : Bytes) : ℕ := input.foldl (fun value byte => 256 * value + byte.toNat) 0

/-- `Fin.cases` by direct matching. Core's goes through `Fin.induction`, which evaluates its
unused argument, so compiled nested uses take exponential time; `@[csimp]` swaps it in. -/
def finCases {n : ℕ} {motive : Fin (n + 1) → Sort _} (zero : motive 0)
    (succ : ∀ i : Fin n, motive i.succ) : ∀ i, motive i
  | ⟨0, hi⟩ => by rwa [Fin.mk_zero]
  | ⟨i + 1, hi⟩ => succ ⟨i, Nat.lt_of_succ_lt_succ hi⟩

@[csimp] theorem fin_cases_eq_finCases : @Fin.cases = @finCases := by
  funext n motive zero succ i
  rcases i with ⟨_ | i, hi⟩ <;> rfl

/-- Run the indexed computations in increasing order. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} :
    (size : ℕ) → (Fin size → m α) → m (Fin size → α)
  | 0, _ => pure Fin.elim0
  | size + 1, f => do
    let first ← f 0
    let rest ← sequenceFin size (fun i => f i.succ)
    return Fin.cases first rest

/-- `pk = (P, root)`: the public parameter and the root of the top layer. -/
structure PublicKey where
  parameter : Digest
  root : Digest
deriving DecidableEq

/-- The seed with what key generation derives from it. -/
structure SecretKey where
  seed : Seed
  /-- `SK.prf`, the key of the randomizer. -/
  prf : HashOutput
  publicKey : PublicKey
deriving DecidableEq

variable (p : Params)

/-- The WOTS+C signature of layer `j` and the path of its leaf. -/
structure LayerSignature (j : Fin p.layers) where
  counter : Counter
  chainValues : Fin p.chains → Digest
  path : Fin (p.layerHeight j) → Digest
deriving DecidableEq

end Sphincs.LeanSphincs
