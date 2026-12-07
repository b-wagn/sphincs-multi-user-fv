import Sphincs.Scheme.LeanSphincs.Hashing

/-!
# leanSphincs: few-time signatures

Under every bottom leaf of the hypertree sits one instance of a few-time signature. The message
digest selects the instance and, inside it, what the signature opens; the WOTS+C key of the leaf
signs the key of the instance. sphincs.art has had two few-time signatures: FORS (`Fors.lean`)
and, in version 2.1, a two-level forest of WOTS keys (`Forest.lean`). `Parameters.lean` says
which version the rest of the scheme follows.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

/-- A few-time signature. An instance is named by the leaf of the bottom layer it sits under:
leaf `leaf` of tree `tree`. -/
structure FewTime where
  /-- What a digest selects inside an instance. -/
  Selection : Type
  /-- What a signature reveals of a selection. -/
  Opening : Type
  [openingEq : DecidableEq Opening]
  /-- The digest bytes that follow the index. -/
  selectionBytes : ℕ
  /-- The selection that these bytes encode. -/
  select : Bytes → Selection
  /-- The key of an instance, from the seed: the bytes that the WOTS+C key of its leaf signs. -/
  publicKey : {m : Type → Type} → [Monad m] → [HasQuery HashSpec m] →
    (parameter : Digest) → (seed : Seed) → (tree leaf : ℕ) → m Bytes
  /-- The opening of a selection, from the seed. -/
  sign : {m : Type → Type} → [Monad m] → [HasQuery HashSpec m] →
    (parameter : Digest) → (seed : Seed) → (tree leaf : ℕ) → Selection → m Opening
  /-- The key that an opening reaches. -/
  publicKeyFromSignature : {m : Type → Type} → [Monad m] → [HasQuery HashSpec m] →
    (parameter : Digest) → (tree leaf : ℕ) → Selection → Opening → m Bytes

instance (F : FewTime) : DecidableEq F.Opening := F.openingEq

/-- The address of the instance under leaf `leaf` of tree `tree`: that of the WOTS+C key which
signs its key, with a type of the few-time signature. -/
def instanceAddress (tree leaf : ℕ) (kind : AddressType) : Address :=
  { layer := 0, tree, kind, keyPair := leaf }

/-- The randomizer, the opening of the few-time signature, and one WOTS+C signature with its path
per layer. -/
structure Signature (p : Params) (F : FewTime) where
  randomizer : Digest
  opening : F.Opening
  layers : (j : Fin p.layers) → LayerSignature p j
deriving DecidableEq

end Sphincs.LeanSphincs
