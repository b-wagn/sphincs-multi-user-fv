import Sphincs.Proof.Completeness.Agrees

/-!
# The algorithms of the scheme under one hash function

Every algorithm of the scheme is the same program in the random-oracle world and under one hash
function.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

variable (p : Params)

namespace Hashing

theorem agrees_tweakable (parameter : Digest) (address : Address) (payload : Bytes) :
    Agrees (tweakable parameter address payload) (tweakable parameter address payload) := by
  unfold tweakable
  agrees []

theorem agrees_derive (parameter : Digest) (seed : Seed) (address : Address) :
    Agrees (derive parameter seed address) (derive parameter seed address) :=
  Agrees.hash _

end Hashing

namespace WotsC

theorem agrees_encode (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) :
    Agrees (encode p parameter layer tree leaf message counter)
      (encode p parameter layer tree leaf message counter) := by
  unfold encode
  agrees [Hashing.agrees_tweakable]

theorem agrees_chain (parameter : Digest) (address : Address) (start steps : ℕ) (value : Digest) :
    Agrees (chain parameter address start steps value)
      (chain parameter address start steps value) := by
  induction steps generalizing start value with
  | zero =>
    simp only [chain]
    exact Agrees.pure _
  | succ steps ih =>
    simp only [chain]
    agrees [Hashing.agrees_tweakable, ih]

theorem agrees_secrets (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) :
    Agrees (secrets p parameter seed layer tree leaf)
      (secrets p parameter seed layer tree leaf) := by
  unfold secrets
  agrees [Hashing.agrees_derive]

theorem agrees_leafHash (parameter : Digest) (layer tree leaf : ℕ)
    (ends : Fin p.chains → Digest) :
    Agrees (leafHash p parameter layer tree leaf ends)
      (leafHash p parameter layer tree leaf ends) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_publicKey (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) :
    Agrees (publicKey p parameter seed layer tree leaf)
      (publicKey p parameter seed layer tree leaf) := by
  unfold publicKey
  agrees [agrees_secrets p, agrees_chain, agrees_leafHash p]

theorem agrees_signFrom (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message : Bytes) (attempts start : ℕ) :
    Agrees (signFrom p parameter seed layer tree leaf message attempts start)
      (signFrom p parameter seed layer tree leaf message attempts start) := by
  induction attempts generalizing start with
  | zero =>
    simp only [signFrom]
    exact Agrees.pure _
  | succ attempts ih =>
    simp only [signFrom]
    agrees [agrees_encode p, agrees_secrets p, agrees_chain, ih]

theorem agrees_sign (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) (message : Bytes) :
    Agrees (sign p parameter seed layer tree leaf message)
      (sign p parameter seed layer tree leaf message) := by
  unfold sign
  exact agrees_signFrom p parameter seed layer tree leaf message _ _

theorem agrees_leafFromSignature (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) (values : Fin p.chains → Digest) :
    Agrees (leafFromSignature p parameter layer tree leaf message counter values)
      (leafFromSignature p parameter layer tree leaf message counter values) := by
  unfold leafFromSignature
  agrees [agrees_encode p, agrees_chain, agrees_leafHash p]

end WotsC

namespace Merkle

theorem agrees_node (parameter : Digest) (seed : Seed) (layer tree : ℕ) :
    ∀ height index, Agrees (node p parameter seed layer tree height index)
      (node p parameter seed layer tree height index)
  | 0, index => by
    simp only [node]
    exact WotsC.agrees_publicKey p parameter seed layer tree index
  | height + 1, index => by
    simp only [node]
    agrees [agrees_node parameter seed layer tree height, Hashing.agrees_tweakable]

theorem agrees_surrogate (parameter : Digest) (seed : Seed) (height : ℕ) :
    Agrees (surrogate parameter seed height) (surrogate parameter seed height) := by
  unfold surrogate
  agrees [Hashing.agrees_derive]

theorem agrees_spine (parameter : Digest) (seed : Seed) :
    ∀ steps, Agrees (spine p parameter seed steps) (spine p parameter seed steps)
  | 0 => by
    simp only [spine]
    exact agrees_node p parameter seed _ _ _ _
  | steps + 1 => by
    simp only [spine]
    agrees [agrees_spine parameter seed steps, agrees_surrogate, Hashing.agrees_tweakable]

theorem agrees_topRoot (parameter : Digest) (seed : Seed) :
    Agrees (topRoot p parameter seed) (topRoot p parameter seed) :=
  agrees_spine p parameter seed _

theorem agrees_lowerRoot (parameter : Digest) (seed : Seed) (layer tree : ℕ) :
    Agrees (lowerRoot p parameter seed layer tree) (lowerRoot p parameter seed layer tree) :=
  agrees_node p parameter seed layer tree _ _

theorem agrees_path (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) :
    Agrees (path p parameter seed layer tree leaf) (path p parameter seed layer tree leaf) := by
  unfold path
  agrees [agrees_surrogate, agrees_node p]

theorem agrees_rootFromPath (parameter : Digest) (layer tree leaf : ℕ) {height : ℕ}
    (path : Fin height → Digest) (leafValue : Digest) :
    Agrees (rootFromPath parameter layer tree leaf path leafValue)
      (rootFromPath parameter layer tree leaf path leafValue) := by
  unfold rootFromPath
  agrees [Hashing.agrees_tweakable]

end Merkle

namespace Fors

variable (k a : ℕ)

theorem agrees_secretPair (parameter : Digest) (seed : Seed) (tree leaf κ u : ℕ) :
    Agrees (secretPair a parameter seed tree leaf κ u)
      (secretPair a parameter seed tree leaf κ u) :=
  Hashing.agrees_derive _ _ _

theorem agrees_leafHash (parameter : Digest) (tree leaf κ j : ℕ) (secret : Digest) :
    Agrees (leafHash a parameter tree leaf κ j secret)
      (leafHash a parameter tree leaf κ j secret) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_nodeHash (parameter : Digest) (tree leaf κ z j : ℕ) (left right : Digest) :
    Agrees (nodeHash a parameter tree leaf κ z j left right)
      (nodeHash a parameter tree leaf κ z j left right) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_node (parameter : Digest) (seed : Seed) (tree leaf κ : ℕ) :
    ∀ z j, Agrees (node a parameter seed tree leaf κ z j) (node a parameter seed tree leaf κ z j)
  | 0, j => by
    simp only [node]
    agrees [agrees_secretPair a, agrees_leafHash a]
  | 1, j => by
    simp only [node]
    agrees [agrees_secretPair a, agrees_leafHash a, agrees_nodeHash a]
  | z + 2, j => by
    simp only [node]
    agrees [agrees_node parameter seed tree leaf κ (z + 1), agrees_nodeHash a]

theorem agrees_rootsHash (parameter : Digest) (tree leaf : ℕ) (roots : Fin k → Digest) :
    Agrees (rootsHash k parameter tree leaf roots) (rootsHash k parameter tree leaf roots) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_publicKey (parameter : Digest) (seed : Seed) (tree leaf : ℕ) :
    Agrees (publicKey k a parameter seed tree leaf) (publicKey k a parameter seed tree leaf) := by
  unfold publicKey
  agrees [agrees_node a, agrees_rootsHash k]

theorem agrees_openTree (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ) :
    Agrees (openTree a parameter seed tree leaf κ j) (openTree a parameter seed tree leaf κ j) := by
  unfold openTree
  agrees [agrees_secretPair a, agrees_leafHash a, agrees_node a]

theorem agrees_sign (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (selected : Fin k → Fin (2 ^ a)) :
    Agrees (sign k a parameter seed tree leaf selected)
      (sign k a parameter seed tree leaf selected) := by
  unfold sign
  agrees [agrees_openTree a]

theorem agrees_rootFromOpening (parameter : Digest) (tree leaf κ j : ℕ) (opening : TreeOpening a) :
    Agrees (rootFromOpening a parameter tree leaf κ j opening)
      (rootFromOpening a parameter tree leaf κ j opening) := by
  unfold rootFromOpening
  agrees [agrees_leafHash a, agrees_nodeHash a]

theorem agrees_publicKeyFromSignature (parameter : Digest) (tree leaf : ℕ)
    (selected : Fin k → Fin (2 ^ a)) (signature : Fin k → TreeOpening a) :
    Agrees (publicKeyFromSignature k a parameter tree leaf selected signature)
      (publicKeyFromSignature k a parameter tree leaf selected signature) := by
  unfold publicKeyFromSignature
  agrees [agrees_rootFromOpening a, agrees_rootsHash k]

end Fors

namespace Forest

variable (T : ℕ)

theorem agrees_leafHash (parameter : Digest) (tree leaf c s j e : ℕ) (tops : Fin 6 → Digest) :
    Agrees (leafHash parameter tree leaf c s j e tops)
      (leafHash parameter tree leaf c s j e tops) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_subtreeHash (parameter : Digest) (tree leaf c s j z n : ℕ) (left right : Digest) :
    Agrees (subtreeHash parameter tree leaf c s j z n left right)
      (subtreeHash parameter tree leaf c s j z n left right) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_superChildHash (parameter : Digest) (tree leaf c s : ℕ)
    (nodes : Fin 2 → Digest × Digest) :
    Agrees (superChildHash parameter tree leaf c s nodes)
      (superChildHash parameter tree leaf c s nodes) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_treeHash (parameter : Digest) (tree leaf c z n : ℕ) (left right : Digest) :
    Agrees (treeHash parameter tree leaf c z n left right)
      (treeHash parameter tree leaf c z n left right) :=
  Hashing.agrees_tweakable _ _ _

theorem agrees_secrets (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) :
    Agrees (secrets parameter seed tree leaf c s j e)
      (secrets parameter seed tree leaf c s j e) := by
  unfold secrets
  agrees [Hashing.agrees_derive]

theorem agrees_childLeaf (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) :
    Agrees (childLeaf parameter seed tree leaf c s j e)
      (childLeaf parameter seed tree leaf c s j e) := by
  unfold childLeaf
  agrees [agrees_secrets, WotsC.agrees_chain, agrees_leafHash]

theorem agrees_subtreeNode (parameter : Digest) (seed : Seed) (tree leaf c s j : ℕ) :
    ∀ z n, Agrees (subtreeNode parameter seed tree leaf c s j z n)
      (subtreeNode parameter seed tree leaf c s j z n)
  | 0, n => by
    simp only [subtreeNode]
    exact agrees_childLeaf parameter seed tree leaf c s j n
  | z + 1, n => by
    simp only [subtreeNode]
    agrees [agrees_subtreeNode parameter seed tree leaf c s j z, agrees_subtreeHash]

theorem agrees_superChild (parameter : Digest) (seed : Seed) (tree leaf c s : ℕ) :
    Agrees (superChild parameter seed tree leaf c s)
      (superChild parameter seed tree leaf c s) := by
  unfold superChild
  agrees [agrees_subtreeNode, agrees_superChildHash]

theorem agrees_treeNode (parameter : Digest) (seed : Seed) (tree leaf c : ℕ) :
    ∀ z n, Agrees (treeNode parameter seed tree leaf c z n)
      (treeNode parameter seed tree leaf c z n)
  | 0, n => by
    simp only [treeNode]
    exact agrees_superChild parameter seed tree leaf c n
  | z + 1, n => by
    simp only [treeNode]
    agrees [agrees_treeNode parameter seed tree leaf c z, agrees_treeHash]

theorem agrees_publicKey (parameter : Digest) (seed : Seed) (tree leaf : ℕ) :
    Agrees (publicKey T parameter seed tree leaf) (publicKey T parameter seed tree leaf) := by
  unfold publicKey
  agrees [agrees_treeNode]

theorem agrees_openSubtree (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ)
    (word : Codeword) :
    Agrees (openSubtree parameter seed tree leaf c s j e word)
      (openSubtree parameter seed tree leaf c s j e word) := by
  unfold openSubtree
  agrees [agrees_secrets, WotsC.agrees_chain, agrees_subtreeNode]

theorem agrees_openTree (parameter : Digest) (seed : Seed) (tree leaf c : ℕ) (mark : Mark) :
    Agrees (openTree parameter seed tree leaf c mark)
      (openTree parameter seed tree leaf c mark) := by
  unfold openTree
  agrees [agrees_openSubtree, agrees_treeNode]

theorem agrees_sign (parameter : Digest) (seed : Seed) (tree leaf : ℕ) (selected : Fin T → Mark) :
    Agrees (sign T parameter seed tree leaf selected)
      (sign T parameter seed tree leaf selected) := by
  unfold sign
  agrees [agrees_openTree]

theorem agrees_subtreeStep (parameter : Digest) (tree leaf c s j e z : ℕ)
    (value sibling : Digest) :
    Agrees (subtreeStep parameter tree leaf c s j e z value sibling)
      (subtreeStep parameter tree leaf c s j e z value sibling) := by
  unfold subtreeStep
  agrees [agrees_subtreeHash]

theorem agrees_subtreeNodesFromOpening (parameter : Digest) (tree leaf c s j e : ℕ)
    (word : Codeword) (opening : SubtreeOpening) :
    Agrees (subtreeNodesFromOpening parameter tree leaf c s j e word opening)
      (subtreeNodesFromOpening parameter tree leaf c s j e word opening) := by
  unfold subtreeNodesFromOpening
  agrees [WotsC.agrees_chain, agrees_leafHash, agrees_subtreeStep]

theorem agrees_treeStep (parameter : Digest) (tree leaf c s z : ℕ) (value sibling : Digest) :
    Agrees (treeStep parameter tree leaf c s z value sibling)
      (treeStep parameter tree leaf c s z value sibling) := by
  unfold treeStep
  agrees [agrees_treeHash]

theorem agrees_nodesFromOpening (parameter : Digest) (tree leaf c : ℕ) (mark : Mark)
    (opening : TreeOpening) :
    Agrees (nodesFromOpening parameter tree leaf c mark opening)
      (nodesFromOpening parameter tree leaf c mark opening) := by
  unfold nodesFromOpening
  agrees [agrees_subtreeNodesFromOpening, agrees_superChildHash, agrees_treeStep]

theorem agrees_publicKeyFromSignature (parameter : Digest) (tree leaf : ℕ)
    (selected : Fin T → Mark) (signature : Fin T → TreeOpening) :
    Agrees (publicKeyFromSignature T parameter tree leaf selected signature)
      (publicKeyFromSignature T parameter tree leaf selected signature) := by
  unfold publicKeyFromSignature
  agrees [agrees_nodesFromOpening]

end Forest

/-! ## The scheme -/

/-- The algorithms of `F` are the same programs in the random-oracle world and under one hash
function. -/
structure FewTime.Agrees (F : FewTime) : Prop where
  publicKey : ∀ (parameter : Digest) (seed : Seed) (tree leaf : ℕ),
    LeanSphincs.Agrees (F.publicKey parameter seed tree leaf)
      (F.publicKey parameter seed tree leaf)
  sign : ∀ (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (selected : F.Selection),
    LeanSphincs.Agrees (F.sign parameter seed tree leaf selected)
      (F.sign parameter seed tree leaf selected)
  publicKeyFromSignature : ∀ (parameter : Digest) (tree leaf : ℕ)
    (selected : F.Selection) (opening : F.Opening),
    LeanSphincs.Agrees (F.publicKeyFromSignature parameter tree leaf selected opening)
      (F.publicKeyFromSignature parameter tree leaf selected opening)

theorem fors_agrees (k a : ℕ) : (fors k a).Agrees where
  publicKey parameter seed tree leaf := by
    simp only [fors]
    agrees [Fors.agrees_publicKey k a]
  sign parameter seed tree leaf selected := Fors.agrees_sign k a parameter seed tree leaf selected
  publicKeyFromSignature parameter tree leaf selected opening := by
    simp only [fors]
    exact Agrees.bind
      (Fors.agrees_publicKeyFromSignature k a parameter tree leaf selected opening)
      fun _ => Agrees.pure _

theorem forest_agrees (T : ℕ) : (forest T).Agrees where
  publicKey parameter seed tree leaf := by
    simp only [forest]
    agrees [Forest.agrees_publicKey T]
  sign parameter seed tree leaf selected := Forest.agrees_sign T parameter seed tree leaf selected
  publicKeyFromSignature parameter tree leaf selected opening := by
    simp only [forest]
    exact Agrees.bind
      (Forest.agrees_publicKeyFromSignature T parameter tree leaf selected opening)
      fun _ => Agrees.pure _

variable (F : FewTime)

namespace MessageDigest

theorem agrees_call (pk : PublicKey) (message : Message) (randomizer : Digest) (i : ℕ) :
    Agrees (call pk message randomizer i) (call pk message randomizer i) := by
  unfold call
  agrees []

theorem agrees_digest (pk : PublicKey) (message : Message) (randomizer : Digest) :
    Agrees (digest p F pk message randomizer) (digest p F pk message randomizer) := by
  unfold digest
  agrees [agrees_call]

end MessageDigest

theorem agrees_keygenFromSeed (seed : Seed) :
    Agrees (keygenFromSeed p seed) (keygenFromSeed p seed) := by
  unfold keygenFromSeed
  agrees [Merkle.agrees_topRoot p]

theorem agrees_randomizerWalk (sk : SecretKey) (message : Message) :
    Agrees (randomizerWalk sk message) (randomizerWalk sk message) := by
  unfold randomizerWalk
  agrees []

theorem agrees_grind (sk : SecretKey) (message : Message) (step : Digest) :
    ∀ attempts randomizer, Agrees (grind p sk message step attempts randomizer)
      (grind p sk message step attempts randomizer)
  | 0, randomizer => by
    simp only [grind]
    exact Agrees.pure _
  | attempts + 1, randomizer => by
    simp only [grind]
    agrees [MessageDigest.agrees_call, agrees_grind sk message step attempts]

variable {F}

theorem agrees_layerMessage (hF : F.Agrees) (sk : SecretKey) (index : ℕ) :
    ∀ j, Agrees (layerMessage p F sk index j) (layerMessage p F sk index j)
  | 0 => by
    simp only [layerMessage]
    exact hF.publicKey _ _ _ _
  | j + 1 => by
    simp only [layerMessage]
    agrees [Merkle.agrees_lowerRoot p]

theorem agrees_signLayer (hF : F.Agrees) (sk : SecretKey) (index : ℕ) (j : Fin p.layers) :
    Agrees (signLayer p F sk index j) (signLayer p F sk index j) := by
  unfold signLayer
  agrees [agrees_layerMessage p hF, WotsC.agrees_sign p, Merkle.agrees_path p]

theorem agrees_sign (hF : F.Agrees) (sk : SecretKey) (message : Message) :
    Agrees (sign p F sk message) (sign p F sk message) := by
  unfold sign
  agrees [agrees_randomizerWalk, agrees_grind p, MessageDigest.agrees_digest p F,
    hF.sign, agrees_signLayer p hF]

theorem agrees_rootFromLayers (parameter : Digest) (index : ℕ) (signature : Signature p F)
    (instanceKey : Bytes) :
    Agrees (rootFromLayers p F parameter index signature instanceKey)
      (rootFromLayers p F parameter index signature instanceKey) := by
  unfold rootFromLayers
  agrees [WotsC.agrees_leafFromSignature p, Merkle.agrees_rootFromPath]

theorem agrees_verify (hF : F.Agrees) (pk : PublicKey) (message : Message)
    (signature : Signature p F) :
    Agrees (verify p F pk message signature) (verify p F pk message signature) := by
  unfold verify
  agrees [MessageDigest.agrees_digest p F, hF.publicKeyFromSignature,
    agrees_rootFromLayers p]

end Sphincs.LeanSphincs
