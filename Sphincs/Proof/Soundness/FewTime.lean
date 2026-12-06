import Sphincs.Proof.Soundness.Collision
import Sphincs.Scheme.LeanSphincs.FewTime

/-!
# Soundness of a few-time signature

An opening that reaches the key of an instance is the opening of the signer, unless its
verification hashed a collision with a hash of the instance. The opening of the signer is
assembled from opened selections if they cover its selection; otherwise its verification hashes
a secret of the instance that no opened selection reveals.
-/

namespace Sphincs.LeanSphincs

/-- The soundness of a few-time signature under every hash function. -/
structure FewTime.Sound (F : FewTime) where
  /-- What the key of an instance hashes: the payload under each address. -/
  Hashed : HashFun → Digest → Seed → ℕ → ℕ → Address → Bytes → Prop
  /-- What the key of an instance hashes and the verification of opened selections does not. -/
  Hidden : HashFun → Digest → Seed → ℕ → ℕ → List F.Selection → Address → Bytes → Prop
  /-- A selection is covered by opened ones. -/
  Covers : List F.Selection → F.Selection → Prop
  /-- An opening that reaches the key of its instance hashed a collision with the instance, or it
  is the opening of the signer; then its selection is covered, or it hashed a hidden input. -/
  sound : ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (selected : F.Selection) (opening : F.Opening) (opened : List F.Selection)
    (inputs : List Bytes),
    log H (F.publicKeyFromSignature parameter tree leaf selected opening) ⊆ inputs →
    eval H (F.publicKeyFromSignature parameter tree leaf selected opening) =
      eval H (F.publicKey parameter seed tree leaf) →
    (∃ address forged honest, Collision H parameter inputs address forged honest ∧
      Hashed H parameter seed tree leaf address honest) ∨
    (opening = eval H (F.sign parameter seed tree leaf selected) ∧
      (Covers opened selected ∨ ∃ address payload,
        Hidden H parameter seed tree leaf opened address payload ∧
        Hashing.tweakableInput parameter address payload ∈ inputs))

end Sphincs.LeanSphincs
