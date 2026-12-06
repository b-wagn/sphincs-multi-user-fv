import Sphincs.Proof.Soundness.Merkle
import Sphincs.Proof.Soundness.WotsC
import Sphincs.Proof.Soundness.FewTime

/-!
# What a forgery does

Under one hash function, a key with the signatures of some messages. The verification of a
forgery can

* hash a collision with a hash of the key (`Hashed`): another payload under the same address
  with the same hash;
* hash a collision with the encoding that a WOTS+C key signed in a signature
  (`EncodingCollision`);
* hash off the spine of the top layer into the surrogate of the height (`SurrogateHit`);
* hash an input of the key that the verification of no signature hashes (`Hidden`): it holds a
  value that the signatures do not reveal.

`Scheme.lean` shows that a forgery does one of these or its digest is new and covered.
-/

namespace Sphincs.LeanSphincs

variable (H : HashFun) (p : Params) (F : FewTime)

/-- The index of the digest of a message with a randomizer. -/
def digestIndex (pk : PublicKey) (message : Message) (randomizer : Digest) : ℕ :=
  MessageDigest.index p (eval H (MessageDigest.digest p F pk message randomizer))

/-- What the digest of a message with a randomizer selects in its instance. -/
def digestSelection (pk : PublicKey) (message : Message) (randomizer : Digest) : F.Selection :=
  MessageDigest.selection p F (eval H (MessageDigest.digest p F pk message randomizer))

/-- The index and the selection of the signature of a message, if the signer returns one. -/
def signedDigest (sk : SecretKey) (message : Message) : Option (ℕ × F.Selection) :=
  (eval H (sign p F sk message)).map fun signature =>
    (digestIndex H p F sk.publicKey message signature.randomizer,
      digestSelection H p F sk.publicKey message signature.randomizer)

/-- The selections that the signatures of the messages open in the instance of an index. -/
def openedAt (sk : SecretKey) (signed : List Message) (index : ℕ) : List F.Selection :=
  signed.filterMap fun message =>
    (signedDigest H p F sk message).bind fun d => if d.1 = index then some d.2 else none

/-- What a key hashes on the path of an index, with the address: the children of the nodes of
its trees, the chain ends and the chain steps of its WOTS+C keys, and the hashes of its
instances. The chain ends of a key of the top layer count only in the kept subtree: elsewhere
the hash of the ends must not be the surrogate (`SurrogateHit`). -/
inductive Hashed (S : F.Sound) (sk : SecretKey) : Address → Bytes → Prop
  | lowerNode (index j z i : ℕ) (hindex : index < 2 ^ p.totalHeight) (hj : j + 1 < p.layers)
      (hz : z < p.layerHeight j) (hi : i < 2 ^ (p.layerHeight j - (z + 1))) :
    Hashed S sk (Merkle.nodeAddress j (treeAt p index j) (z + 1) i)
      (Merkle.pair
        (eval H (Merkle.node p sk.publicKey.parameter sk.seed j (treeAt p index j) z (2 * i)))
        (eval H (Merkle.node p sk.publicKey.parameter sk.seed j (treeAt p index j) z (2 * i + 1))))
  | topNode (j z i : ℕ) (hj : j + 1 = p.layers) (hz : z < p.layerHeight j)
      (hi : i < 2 ^ (p.layerHeight j - (z + 1)))
      (hrec : z + 1 < p.keptTopHeight ∨ (p.keptTopHeight ≤ z + 1 ∧
        i = Merkle.keptPosition p sk.publicKey.parameter / 2 ^ (z + 1 - p.keptTopHeight))) :
    Hashed S sk (Merkle.nodeAddress j 0 (z + 1) i)
      (Merkle.pair (Merkle.topNode H p sk.publicKey.parameter sk.seed z (2 * i))
        (Merkle.topNode H p sk.publicKey.parameter sk.seed z (2 * i + 1)))
  | ends (index : ℕ) (j : Fin p.layers) (hindex : index < 2 ^ p.totalHeight)
      (hkept : j.val + 1 = p.layers → leafAt p index j.val / 2 ^ p.keptTopHeight =
        Merkle.keptPosition p sk.publicKey.parameter) :
    Hashed S sk (WotsC.address j.val (treeAt p index j.val) (leafAt p index j.val) .wotsPk)
      (List.ofFn fun i => bytes 16 (WotsC.chainValue H p sk.publicKey.parameter sk.seed j.val
        (treeAt p index j.val) (leafAt p index j.val) i (p.chainLength - 1))).flatten
  | step (index : ℕ) (j : Fin p.layers) (hindex : index < 2 ^ p.totalHeight) (i : Fin p.chains)
      (position : ℕ) (hposition : position < p.chainLength - 1) :
    Hashed S sk
      { WotsC.address j.val (treeAt p index j.val) (leafAt p index j.val) .wotsHash with
        chainOrHeight := i.val, hashOrIndex := position }
      (bytes 16 (WotsC.chainValue H p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
        (leafAt p index j.val) i position))
  | fewTime (index : ℕ) (hindex : index < 2 ^ p.totalHeight) (address : Address)
      (payload : Bytes)
      (h : S.Hashed H sk.publicKey.parameter sk.seed (treeAt p index 0) (leafAt p index 0)
        address payload) :
    Hashed S sk address payload

/-- What a key hashes and the verification of the signatures of the messages does not: the chain
ends of a WOTS+C key on the path of none of them, the steps of a chain below the position that
its signature opens, and the hidden inputs of an instance. -/
inductive Hidden (S : F.Sound) (sk : SecretKey) (signed : List Message) : Address → Bytes → Prop
  | ends (index : ℕ) (j : Fin p.layers) (hindex : index < 2 ^ p.totalHeight)
      (hunused : ∀ message ∈ signed, ∀ d, signedDigest H p F sk message = some d →
        ¬ (treeAt p d.1 j.val = treeAt p index j.val ∧
          leafAt p d.1 j.val = leafAt p index j.val)) :
    Hidden S sk signed
      (WotsC.address j.val (treeAt p index j.val) (leafAt p index j.val) .wotsPk)
      (List.ofFn fun i => bytes 16 (WotsC.chainValue H p sk.publicKey.parameter sk.seed j.val
        (treeAt p index j.val) (leafAt p index j.val) i (p.chainLength - 1))).flatten
  | step (index : ℕ) (j : Fin p.layers) (hindex : index < 2 ^ p.totalHeight) (i : Fin p.chains)
      (position : ℕ) (counter : Counter) (values : Fin p.chains → Digest)
      (digit : Fin p.chains → ℕ)
      (hsign : eval H (WotsC.sign p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
        (leafAt p index j.val) (eval H (layerMessage p F sk index j.val))) =
        some (counter, values))
      (hdigit : eval H (WotsC.encode p sk.publicKey.parameter j.val (treeAt p index j.val)
        (leafAt p index j.val) (eval H (layerMessage p F sk index j.val)) counter) = some digit)
      (hposition : position < digit i) :
    Hidden S sk signed
      { WotsC.address j.val (treeAt p index j.val) (leafAt p index j.val) .wotsHash with
        chainOrHeight := i.val, hashOrIndex := position }
      (bytes 16 (WotsC.chainValue H p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
        (leafAt p index j.val) i position))
  | fewTime (index : ℕ) (hindex : index < 2 ^ p.totalHeight) (address : Address)
      (payload : Bytes)
      (h : S.Hidden H sk.publicKey.parameter sk.seed (treeAt p index 0) (leafAt p index 0)
        (openedAt H p F sk signed index) address payload) :
    Hidden S sk signed address payload

/-- A hash off the spine of the top layer has the value of the surrogate of its height: a node
above the kept subtree, or the leaf of a WOTS+C key if the kept subtree is one leaf. -/
def SurrogateHit (parameter : Digest) (seed : Seed) (inputs : List Bytes) : Prop :=
  (∃ j z i payload, j + 1 = p.layers ∧ z < p.layerHeight j ∧
      i < 2 ^ (p.layerHeight j - (z + 1)) ∧ p.keptTopHeight ≤ z + 1 ∧
      i ≠ Merkle.keptPosition p parameter / 2 ^ (z + 1 - p.keptTopHeight) ∧
      payload.length = 32 ∧
      Hashing.tweakableInput parameter (Merkle.nodeAddress j 0 (z + 1) i) payload ∈ inputs ∧
      firstHalf (H (Hashing.tweakableInput parameter (Merkle.nodeAddress j 0 (z + 1) i) payload)) =
        eval H (Merkle.surrogate parameter seed (z + 1))) ∨
    (∃ j leaf payload, j + 1 = p.layers ∧ leaf < 2 ^ p.layerHeight j ∧ p.keptTopHeight = 0 ∧
      leaf ≠ Merkle.keptPosition p parameter ∧
      payload.length = p.chains * 16 ∧
      Hashing.tweakableInput parameter (WotsC.address j 0 leaf .wotsPk) payload ∈ inputs ∧
      firstHalf (H (Hashing.tweakableInput parameter (WotsC.address j 0 leaf .wotsPk) payload)) =
        eval H (Merkle.surrogate parameter seed 0))

/-- A WOTS+C key on the path of a signature of one of the messages signed an encoding with a
counter; another payload under the address of its encodings, hashed among `inputs`, has the same
hash. The payload is not 36 bytes long: with the parameter and the address it is not as long as
a call of the message digest. -/
def EncodingCollision (sk : SecretKey) (signed : List Message) (inputs : List Bytes) : Prop :=
  ∃ message ∈ signed, ∃ d, signedDigest H p F sk message = some d ∧
    ∃ (j : Fin p.layers) (counter : Counter) (values : Fin p.chains → Digest) (forged : Bytes),
      eval H (WotsC.sign p sk.publicKey.parameter sk.seed j.val (treeAt p d.1 j.val)
        (leafAt p d.1 j.val) (eval H (layerMessage p F sk d.1 j.val))) = some (counter, values) ∧
      forged.length ≠ 36 ∧
      forged ≠ eval H (layerMessage p F sk d.1 j.val) ++ bytesBE 4 counter.toNat ∧
      Hashing.tweakableInput sk.publicKey.parameter
        (WotsC.address j.val (treeAt p d.1 j.val) (leafAt p d.1 j.val) .wotsEncoding) forged ∈
          inputs ∧
      firstHalf (H (Hashing.tweakableInput sk.publicKey.parameter
        (WotsC.address j.val (treeAt p d.1 j.val) (leafAt p d.1 j.val) .wotsEncoding) forged)) =
      firstHalf (H (Hashing.tweakableInput sk.publicKey.parameter
        (WotsC.address j.val (treeAt p d.1 j.val) (leafAt p d.1 j.val) .wotsEncoding)
        (eval H (layerMessage p F sk d.1 j.val) ++ bytesBE 4 counter.toNat)))

/-- The verification that hashed `inputs` breaks a hash of the key: a collision, a hit of a
surrogate, a hidden input, or a collision with a signed encoding. -/
def Breaks (S : F.Sound) (sk : SecretKey) (signed : List Message) (inputs : List Bytes) : Prop :=
  (∃ address forged honest, Collision H sk.publicKey.parameter inputs address forged honest ∧
      Hashed H p F S sk address honest) ∨
    SurrogateHit H p sk.publicKey.parameter sk.seed inputs ∨
    (∃ address payload, Hidden H p F S sk signed address payload ∧
      Hashing.tweakableInput sk.publicKey.parameter address payload ∈ inputs) ∨
    EncodingCollision H p F sk signed inputs

end Sphincs.LeanSphincs
