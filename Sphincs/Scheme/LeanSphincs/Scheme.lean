import Sphincs.Scheme.LeanSphincs.Merkle
import Sphincs.Scheme.LeanSphincs.FewTime
import Sphincs.Model.SignatureScheme

/-!
# leanSphincs: the signature scheme

A message is hashed with a randomizer into an index and a selection of the few-time signature
`F`. The signature opens this selection in the instance of that index; a WOTS+C key of the bottom
layer signs the key of the instance, and at every layer above a WOTS+C key signs the root of the
tree below.

The signer is deterministic: it derives a start `R_0` and an odd step `δ` from `SK.prf` and the
message, and takes the first of `R_0, R_0 + δ, R_0 + 2 δ, …` whose index lands in the kept
subtree. A key that keeps every index signs with `R_0`.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

variable (p : Params) (F : FewTime)

/-! ## The message digest -/

/-- `DIGEST_BYTES`: the bytes of the index, then those of the selection. -/
def digestBytes : ℕ := p.indexBytes + F.selectionBytes

/-- The hash calls of a message digest, `⌈DIGEST_BYTES / 32⌉`. -/
def digestCalls : ℕ := (digestBytes p F + 31) / 32

namespace MessageDigest

/-- The tree of the bottom layer: the first `TB` bytes, cut to `h - h_0` bits. -/
def tree (digest : Bytes) : ℕ :=
  toInt (digest.take p.treeIndexBytes) % 2 ^ (p.totalHeight - p.bottomHeight)

/-- The leaf of that tree: the next `LB` bytes, cut to `h_0` bits. -/
def leaf (digest : Bytes) : ℕ :=
  toInt ((digest.drop p.treeIndexBytes).take p.leafIndexBytes) % 2 ^ p.bottomHeight

/-- `idx = tree · 2^h_0 + leaf`: the instance of the few-time signature. -/
def index (digest : Bytes) : ℕ := tree p digest * 2 ^ p.bottomHeight + leaf p digest

/-- What the bytes after the index select in the instance. -/
def selection (digest : Bytes) : F.Selection := F.select (digest.drop p.indexBytes)

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- Call `i`: `H(P ‖ root ‖ m ‖ BE32(i) ‖ R)`, 32 bytes. -/
def call (pk : PublicKey) (message : Message) (randomizer : Digest) (i : ℕ) : m Bytes := do
  return bytes 32 (← Hashing.hash (Hashing.digestInput pk message i randomizer))

/-- `H_msg`: the calls, concatenated and cut to `DIGEST_BYTES` bytes. -/
def digest (pk : PublicKey) (message : Message) (randomizer : Digest) : m Bytes := do
  let calls ← sequenceFin (digestCalls p F) fun i => call pk message randomizer i.val
  return (List.ofFn calls).flatten.take (digestBytes p F)

end MessageDigest

/-! ## Key generation -/

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- Derive `P` and `SK.prf` from the seed and build the root of the top layer. -/
def keygenFromSeed (seed : Seed) : m (PublicKey × SecretKey) := do
  let parameter := firstHalf (← Hashing.hash (Hashing.seedInput seed 0))
  let prf ← Hashing.hash (Hashing.seedInput seed 1)
  let root ← Merkle.topRoot p parameter seed
  let pk : PublicKey := { parameter, root }
  return (pk, { seed, prf, publicKey := pk })

/-- `Gen`: a uniform 32-byte seed. -/
noncomputable def keygen : OracleComp OracleWorld (PublicKey × SecretKey) := do
  let seed ← $ᵗ Seed
  keygenFromSeed p seed

/-! ## Signing -/

/-- Randomizers tried per signature. -/
def attemptLimit : ℕ := 2 ^ 32

/-- `R_0` and `δ`: the two halves of `H(SK.prf ‖ P ‖ M')`, the lowest bit of `δ` set. -/
def randomizerWalk (sk : SecretKey) (message : Message) : m (Digest × Digest) := do
  let output ← Hashing.hash (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)
  return (firstHalf output, secondHalf output ||| 1)

/-- The first of `R, R + δ, …` whose index lands in the kept subtree. The index lies in the first
call of the digest, so an attempt is one hash. -/
def grind (sk : SecretKey) (message : Message) (step : Digest) : ℕ → Digest → m (Option Digest)
  | 0, _ => pure none
  | attempts + 1, randomizer => do
    let first ← MessageDigest.call sk.publicKey message randomizer 0
    if Merkle.Landed p sk.publicKey.parameter (MessageDigest.index p first) then
      return some randomizer
    else
      grind sk message step attempts (randomizer + step)

/-- The tree of layer `j` on the path of `index`. -/
def treeAt (index j : ℕ) : ℕ := index / 2 ^ (p.heightBelow j + p.layerHeight j)

/-- The leaf of that tree on the path of `index`. -/
def leafAt (index j : ℕ) : ℕ := index / 2 ^ p.heightBelow j % 2 ^ p.layerHeight j

/-- What the WOTS+C key of layer `j` on the path of `index` signs: the key of the instance at the
bottom layer, the 16 bytes of the root of the tree below at a layer above. -/
def layerMessage (sk : SecretKey) (index j : ℕ) : m Bytes :=
  match j with
  | 0 => F.publicKey sk.publicKey.parameter sk.seed (treeAt p index 0) (leafAt p index 0)
  | j + 1 => do
    return bytes 16 (← Merkle.lowerRoot p sk.publicKey.parameter sk.seed j (treeAt p index j))

/-- The WOTS+C signature of layer `j` and the path of its leaf. -/
def signLayer (sk : SecretKey) (index : ℕ) (j : Fin p.layers) :
    m (Option (LayerSignature p j)) := do
  let message ← layerMessage p F sk index j.val
  let some (counter, chainValues) ← WotsC.sign p sk.publicKey.parameter sk.seed j.val
    (treeAt p index j.val) (leafAt p index j.val) message | return none
  let path ← Merkle.path p sk.publicKey.parameter sk.seed j.val (treeAt p index j.val)
    (leafAt p index j.val)
  return some { counter, chainValues, path }

/-- Run the indexed computations in increasing order, stopping at the first failure. -/
def sequenceOption : {size : ℕ} → {α : Fin size → Type} →
    ((i : Fin size) → m (Option (α i))) → m (Option ((i : Fin size) → α i))
  | 0, _, _ => pure (some fun i => i.elim0)
  | _ + 1, α, f => do
    let some first ← f 0 | return none
    let some rest ← sequenceOption (α := fun i => α i.succ) fun i => f i.succ | return none
    return some (Fin.cases first rest)

/-- `Sign(sk, m)`; `none` if a search runs out of attempts. -/
def sign (sk : SecretKey) (message : Message) : m (Option (Signature p F)) := do
  let (start, step) ← randomizerWalk sk message
  let some randomizer ← grind p sk message step attemptLimit start | return none
  let digest ← MessageDigest.digest p F sk.publicKey message randomizer
  let index := MessageDigest.index p digest
  let opening ← F.sign sk.publicKey.parameter sk.seed (treeAt p index 0) (leafAt p index 0)
    (MessageDigest.selection p F digest)
  let some layers ← sequenceOption fun j => signLayer p F sk index j | return none
  return some { randomizer, opening, layers }

/-! ## Verification -/

/-- Walk the layers from the bottom: recover the leaf of the WOTS+C key that signs `message`,
fold its path into a root, and let the next layer sign that root. -/
def rootFromLayers (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (instanceKey : Bytes) : m (Option Bytes) :=
  (List.finRange p.layers).foldlM (fun message j => do
    let some message := message | return none
    let some leafValue ← WotsC.leafFromSignature p parameter j.val (treeAt p index j.val)
      (leafAt p index j.val) message (signature.layers j).counter
      (signature.layers j).chainValues | return none
    let root ← Merkle.rootFromPath parameter j.val (treeAt p index j.val) (leafAt p index j.val)
      (signature.layers j).path leafValue
    return some (bytes 16 root)) (some instanceKey)

/-- `Verify(pk, m, σ)`: recompute the digest, recover the key of the instance, walk the layers and
compare with the root. The index need not lie in the kept subtree. -/
def verify (pk : PublicKey) (message : Message) (signature : Signature p F) : m Bool := do
  let digest ← MessageDigest.digest p F pk message signature.randomizer
  let index := MessageDigest.index p digest
  let instanceKey ← F.publicKeyFromSignature pk.parameter (treeAt p index 0) (leafAt p index 0)
    (MessageDigest.selection p F digest) signature.opening
  let some root ← rootFromLayers p F pk.parameter index signature instanceKey | return false
  return root == bytes 16 pk.root

/-! ## The scheme -/

/-- leanSphincs of shape `p` with the few-time signature `F`, all hashes one random oracle. -/
noncomputable def scheme :
    SignatureScheme OracleWorld PublicKey SecretKey Message (Signature p F) where
  keygen := keygen p
  sign := fun sk message => sign p F sk message
  verify := fun pk message signature => verify p F pk message signature

end Sphincs.LeanSphincs
