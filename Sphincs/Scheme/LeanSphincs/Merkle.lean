import Sphincs.Scheme.LeanSphincs.WotsC

/-!
# leanSphincs: the trees of the hypertree, and pruning

Every layer is made of Merkle trees over WOTS+C keys. The single tree of the top layer is pruned:
key generation builds the kept subtree, whose position the public parameter fixes, and hashes its
root with one surrogate sibling per level up to the root. A surrogate is derived from the seed.
Verification does not check that the index lies in the kept subtree.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs.Merkle

variable (p : Params)

/-- The address of node `index` at height `height` of a tree. -/
def nodeAddress (layer tree height index : ℕ) : Address :=
  { layer, tree, kind := .tree, chainOrHeight := height, hashOrIndex := index }

/-- `left ‖ right`. -/
def pair (left right : Digest) : Bytes := bytes 16 left ++ bytes 16 right

/-- `s`, the position of the kept subtree among the nodes of its height: the low `h - b` bits of
`P` (`0` if nothing is pruned). -/
def keptPosition (parameter : Digest) : ℕ :=
  parameter.toNat % 2 ^ (p.totalHeight - p.keptHeight)

/-- The index lies in the kept subtree. -/
def Landed (parameter : Digest) (index : ℕ) : Prop :=
  index / 2 ^ p.keptHeight = keptPosition p parameter

instance (parameter : Digest) (index : ℕ) : Decidable (Landed p parameter index) :=
  inferInstanceAs (Decidable (index / 2 ^ p.keptHeight = keptPosition p parameter))

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- Node `index` at height `height` of a tree, from the seed. -/
def node (parameter : Digest) (seed : Seed) (layer tree : ℕ) : ℕ → ℕ → m Digest
  | 0, index => WotsC.publicKey p parameter seed layer tree index
  | height + 1, index => do
    let left ← node parameter seed layer tree height (2 * index)
    let right ← node parameter seed layer tree height (2 * index + 1)
    Hashing.tweakable parameter (nodeAddress layer tree (height + 1) index) (pair left right)

/-- The surrogate sibling at `height` of the top layer: the first 16 bytes of one derivation. -/
def surrogate (parameter : Digest) (seed : Seed) (height : ℕ) : m Digest := do
  return firstHalf (← Hashing.derive parameter seed { kind := .surrogate, chainOrHeight := height })

/-- The node `steps` levels above the root of the kept subtree: that root hashed with `steps`
surrogates. -/
def spine (parameter : Digest) (seed : Seed) : ℕ → m Digest
  | 0 => node p parameter seed (p.layers - 1) 0 p.keptTopHeight (keptPosition p parameter)
  | steps + 1 => do
    let below ← spine parameter seed steps
    let sibling ← surrogate parameter seed (p.keptTopHeight + steps)
    let index := keptPosition p parameter / 2 ^ steps
    Hashing.tweakable parameter
      (nodeAddress (p.layers - 1) 0 (p.keptTopHeight + steps + 1) (index / 2))
      (if index % 2 = 0 then pair below sibling else pair sibling below)

/-- The root of the top layer: the public key's root. -/
def topRoot (parameter : Digest) (seed : Seed) : m Digest :=
  spine p parameter seed (p.topHeight - p.keptTopHeight)

/-- The root of tree `tree` of a layer `layer` below the top. -/
def lowerRoot (parameter : Digest) (seed : Seed) (layer tree : ℕ) : m Digest :=
  node p parameter seed layer tree (p.layerHeight layer) 0

/-- The path of a kept leaf: siblings inside the kept subtree, surrogates above it. -/
def path (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) :
    m (Fin (p.layerHeight layer) → Digest) :=
  sequenceFin (p.layerHeight layer) fun height =>
    if layer + 1 = p.layers ∧ p.keptTopHeight ≤ height.val then
      surrogate parameter seed height.val
    else
      node p parameter seed layer tree height.val (Nat.xor (leaf / 2 ^ height.val) 1)

/-- The root a leaf value and a path reach. -/
def rootFromPath (parameter : Digest) (layer tree leaf : ℕ) {height : ℕ}
    (path : Fin height → Digest) (leafValue : Digest) : m Digest :=
  (List.finRange height).foldlM (fun value j =>
    Hashing.tweakable parameter (nodeAddress layer tree (j.val + 1) (leaf / 2 ^ (j.val + 1)))
      (if leaf / 2 ^ j.val % 2 = 0 then pair value (path j) else pair (path j) value)) leafValue

end Sphincs.LeanSphincs.Merkle
