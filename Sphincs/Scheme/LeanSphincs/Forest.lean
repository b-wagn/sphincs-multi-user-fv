import Sphincs.Scheme.LeanSphincs.WotsC
import Sphincs.Scheme.LeanSphincs.FewTime
import Mathlib.Tactic.DeriveFintype

/-!
# leanSphincs: the two-level forest of WOTS keys

The few-time signature of version 2.1 of sphincs.art: `T` trees. A tree has 16 super-children, a
super-child has two subtrees of 8 children each, and a child is a WOTS key of 6 chains of 5
positions whose leaf is the hash of the 6 chain tops.

A codeword is a deficit vector `d ∈ {0..4}^6` with `Σ d_i = 5`. For every tree the digest selects
a super-child and, in each of its two subtrees, a child and a codeword; the signature reveals
chain `i` of that child at position `4 - d_i`.

No tree is hashed to its root. A subtree is hashed up to its two nodes of level 2, which the
super-child hashes together with those of the other subtree; a tree is hashed up to its two nodes
of level 3. The key of an instance is the `2 T` nodes of level 3: the WOTS+C encoding of the leaf
absorbs them unhashed.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs.Forest

/-! ## Codewords -/

/-- A codeword: the deficit of each of the 6 chains. -/
abbrev Codeword := Fin 6 → Fin 5

/-- The 256 entries of the codeword table as numbers in base 5, `d_0` the most significant digit.
The 246 codewords are sorted by decreasing `Σ d_i²`, then lexicographically; entry `t` is codeword
number `t mod 214`, so 42 codewords are listed twice and 32 are not listed. -/
def codewordCodes : List ℕ :=
  [9, 21, 29, 45, 101, 105, 129, 145, 225, 501, 505, 525, 629, 645, 725, 1125,
   2501, 2505, 2525, 2625, 3129, 3145, 3225, 3625, 5625, 12501, 12505, 12525, 12625, 13125, 13, 17,
   53, 65, 77, 85, 253, 265, 325, 377, 385, 425, 1253, 1265, 1325, 1625, 1877, 1885,
   1925, 2125, 6253, 6265, 6325, 6625, 8125, 9377, 9385, 9425, 9625, 10625, 33, 41, 81, 133,
   141, 153, 165, 201, 205, 381, 401, 405, 633, 641, 653, 665, 701, 705, 753, 765,
   825, 1001, 1005, 1025, 1881, 1901, 1905, 2001, 2005, 2025, 3133, 3141, 3153, 3165, 3201, 3205,
   3253, 3265, 3325, 3501, 3505, 3525, 3753, 3765, 3825, 4125, 5001, 5005, 5025, 5125, 9381, 9401,
   9405, 9501, 9505, 9525, 10001, 10005, 10025, 10125, 37, 57, 61, 137, 177, 185, 257, 261,
   277, 285, 301, 305, 637, 677, 685, 877, 885, 925, 1257, 1261, 1277, 1285, 1301, 1305,
   1377, 1385, 1425, 1501, 1505, 1525, 3137, 3177, 3185, 3377, 3385, 3425, 4377, 4385, 4425, 4625,
   6257, 6261, 6277, 6285, 6301, 6305, 6377, 6385, 6425, 6501, 6505, 6525, 6877, 6885, 6925, 7125,
   7501, 7505, 7525, 7625, 157, 161, 181, 281, 657, 661, 681, 757, 761, 777, 785, 801,
   805, 881, 901, 905, 1281, 1381, 1401, 1405, 3157, 3161, 3181, 3257, 3261, 3277, 3285, 3301,
   3305, 3381, 3401, 3405, 3757, 3761, 9, 21, 29, 45, 101, 105, 129, 145, 225, 501,
   505, 525, 629, 645, 725, 1125, 2501, 2505, 2525, 2625, 3129, 3145, 3225, 3625, 5625, 12501,
   12505, 12525, 12625, 13125, 13, 17, 53, 65, 77, 85, 253, 265, 325, 377, 385, 425]

/-- The codeword of a number in base 5. -/
def codeword (code : ℕ) : Codeword := fun i =>
  ⟨code / 5 ^ (5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Entry `t` of the table. -/
def lut (t : Fin 256) : Codeword := codeword (codewordCodes.getD t.val 0)

/-! ## Selections and openings -/

/-- What a digest selects in one tree: a super-child and, in each of its two subtrees, a child
and an entry of the codeword table. -/
structure Mark where
  superChild : Fin 16
  child : Fin 2 → Fin 8
  word : Fin 2 → Fin 256
deriving DecidableEq, Fintype

/-- The opening of a subtree: the 6 revealed chain values and the path of the child. The last
element of the path is the other node of level 2. -/
structure SubtreeOpening where
  chainValues : Fin 6 → Digest
  path : Fin 3 → Digest
deriving DecidableEq

/-- The opening of a tree: both subtrees of the super-child and its path. The last element of the
path is the other node of level 3. -/
structure TreeOpening where
  subtrees : Fin 2 → SubtreeOpening
  path : Fin 4 → Digest
deriving DecidableEq

variable (T : ℕ)

/-- `⌈26 T / 8⌉`: the digest bytes that select the marks. A tree takes 26 bits: 4 for the
super-child, and 3 for the child and 8 for the codeword of each subtree. -/
def messageBytes : ℕ := (26 * T + 7) / 8

/-- The integer of a byte string, least significant byte first. -/
def toIntLE (input : Bytes) : ℕ := input.foldr (fun byte value => byte.toNat + 256 * value) 0

/-- The marks of the first `⌈26 T / 8⌉` bytes, read as a number with the least significant byte
first: the codeword of subtree `j` of tree `c` is byte `2 c + j`; its child is the 3 bits from bit
`16 T + 3 (2 c + j)`; the super-child of tree `c` is the 4 bits from bit `22 T + 4 c`. -/
def marks (selection : Bytes) : Fin T → Mark := fun c =>
  let bits := toIntLE (selection.take (messageBytes T))
  { superChild := ⟨bits / 2 ^ (22 * T + 4 * c.val) % 16, Nat.mod_lt _ (by decide)⟩
    child := fun j =>
      ⟨bits / 2 ^ (16 * T + 3 * (2 * c.val + j.val)) % 8, Nat.mod_lt _ (by decide)⟩
    word := fun j => ⟨bits / 2 ^ (8 * (2 * c.val + j.val)) % 256, Nat.mod_lt _ (by decide)⟩ }

/-! ## Addresses

A hash of the forest sits at the address of its instance; the third word is its position inside
the instance and the fourth a chain step. -/

/-- `c + 8 s + 128 j`: subtree `j` of super-child `s` of tree `c`. -/
def subtreeSlot (c s j : ℕ) : ℕ := c + 8 * s + 128 * j

/-- `c + 8 s + 128 j + 256 e`: child `e` of that subtree. -/
def childSlot (c s j e : ℕ) : ℕ := subtreeSlot c s j + 256 * e

/-- The address of position `slot` of the instance under leaf `leaf` of tree `tree`. -/
def address (tree leaf : ℕ) (kind : AddressType) (slot : ℕ) : Address :=
  { instanceAddress tree leaf kind with chainOrHeight := slot }

/-- The address of chain `i` of a child; the step that leaves position `t` is hashed at step
`t`. -/
def chainAddress (tree leaf c s j e i : ℕ) : Address :=
  address tree leaf .forestChain (childSlot c s j e + 2048 * i)

/-! ## Hashes -/

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The leaf of a child: the hash of its 6 chain tops. -/
def leafHash (parameter : Digest) (tree leaf c s j e : ℕ) (tops : Fin 6 → Digest) : m Digest :=
  Hashing.tweakable parameter (address tree leaf .forestLeaf (childSlot c s j e))
    (List.ofFn fun i => bytes 16 (tops i)).flatten

/-- Node `n` at level `z ∈ {1, 2}` of a subtree: the hash of its two children. -/
def subtreeHash (parameter : Digest) (tree leaf c s j z n : ℕ) (left right : Digest) : m Digest :=
  Hashing.tweakable parameter
    (address tree leaf .forestSubtree (subtreeSlot c s j + 256 * z + 1024 * n))
    (bytes 16 left ++ bytes 16 right)

/-- Super-child `s` of tree `c`: the hash of the two nodes of level 2 of its first subtree, then
those of its second. -/
def superChildHash (parameter : Digest) (tree leaf c s : ℕ) (nodes : Fin 2 → Digest × Digest) :
    m Digest :=
  Hashing.tweakable parameter (address tree leaf .forestSuperChild (c + 8 * s))
    (bytes 16 (nodes 0).1 ++ bytes 16 (nodes 0).2 ++ bytes 16 (nodes 1).1 ++ bytes 16 (nodes 1).2)

/-- Node `n` at level `z ∈ {1, 2, 3}` of tree `c`: the hash of its two children. -/
def treeHash (parameter : Digest) (tree leaf c z n : ℕ) (left right : Digest) : m Digest :=
  Hashing.tweakable parameter (address tree leaf .forestTree (c + 8 * z + 64 * n))
    (bytes 16 left ++ bytes 16 right)

/-! ## The key of an instance -/

/-- The starts of the 6 chains of a child, two per derivation: derivation `t` gives chain `2 t`
its first 16 bytes and chain `2 t + 1` its last 16. -/
def secrets (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) : m (Fin 6 → Digest) := do
  let outputs ← sequenceFin 3 fun t =>
    Hashing.derive parameter seed
      (address tree leaf .forestPrf (childSlot c s j e + 2048 * t.val))
  return fun i => half i.val (outputs ⟨i.val / 2, by have := i.isLt; omega⟩)

/-- The leaf of child `e`, from the seed. -/
def childLeaf (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) : m Digest := do
  let starts ← secrets parameter seed tree leaf c s j e
  let tops ← sequenceFin 6 fun i =>
    WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 4 (starts i)
  leafHash parameter tree leaf c s j e tops

/-- Node `n` at level `z` of a subtree, from the seed. -/
def subtreeNode (parameter : Digest) (seed : Seed) (tree leaf c s j : ℕ) : ℕ → ℕ → m Digest
  | 0, n => childLeaf parameter seed tree leaf c s j n
  | z + 1, n => do
    let left ← subtreeNode parameter seed tree leaf c s j z (2 * n)
    let right ← subtreeNode parameter seed tree leaf c s j z (2 * n + 1)
    subtreeHash parameter tree leaf c s j (z + 1) n left right

/-- Super-child `s` of tree `c`, from the seed. -/
def superChild (parameter : Digest) (seed : Seed) (tree leaf c s : ℕ) : m Digest := do
  let nodes ← sequenceFin 2 fun j => do
    let left ← subtreeNode parameter seed tree leaf c s j.val 2 0
    let right ← subtreeNode parameter seed tree leaf c s j.val 2 1
    return (left, right)
  superChildHash parameter tree leaf c s nodes

/-- Node `n` at level `z` of tree `c`, from the seed. -/
def treeNode (parameter : Digest) (seed : Seed) (tree leaf c : ℕ) : ℕ → ℕ → m Digest
  | 0, n => superChild parameter seed tree leaf c n
  | z + 1, n => do
    let left ← treeNode parameter seed tree leaf c z (2 * n)
    let right ← treeNode parameter seed tree leaf c z (2 * n + 1)
    treeHash parameter tree leaf c (z + 1) n left right

/-- The key of an instance, from the seed: the two nodes of level 3 of every tree. -/
def publicKey (parameter : Digest) (seed : Seed) (tree leaf : ℕ) : m (Fin T → Digest × Digest) :=
  sequenceFin T fun c => do
    let left ← treeNode parameter seed tree leaf c.val 3 0
    let right ← treeNode parameter seed tree leaf c.val 3 1
    return (left, right)

/-- The `2 T` nodes of a key as bytes, tree by tree. -/
def keyBytes (key : Fin T → Digest × Digest) : Bytes :=
  (List.ofFn fun c => bytes 16 (key c).1 ++ bytes 16 (key c).2).flatten

/-! ## Signing -/

/-- The opening of subtree `j` at child `e` under the codeword `word`: chain `i` at position
`4 - d_i`, and the siblings of the child at levels 0, 1 and 2. -/
def openSubtree (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) (word : Codeword) :
    m SubtreeOpening := do
  let starts ← secrets parameter seed tree leaf c s j e
  let chainValues ← sequenceFin 6 fun i =>
    WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 (4 - (word i).val) (starts i)
  let path ← sequenceFin 3 fun z =>
    subtreeNode parameter seed tree leaf c s j z.val (Nat.xor (e / 2 ^ z.val) 1)
  return { chainValues, path }

/-- The opening of tree `c` at a mark: both subtrees of the super-child, and its siblings at
levels 0 to 3. -/
def openTree (parameter : Digest) (seed : Seed) (tree leaf c : ℕ) (mark : Mark) :
    m TreeOpening := do
  let subtrees ← sequenceFin 2 fun j =>
    openSubtree parameter seed tree leaf c mark.superChild.val j.val (mark.child j).val
      (lut (mark.word j))
  let path ← sequenceFin 4 fun z =>
    treeNode parameter seed tree leaf c z.val (Nat.xor (mark.superChild.val / 2 ^ z.val) 1)
  return { subtrees, path }

/-- The opening of every tree at its mark. -/
def sign (parameter : Digest) (seed : Seed) (tree leaf : ℕ) (selected : Fin T → Mark) :
    m (Fin T → TreeOpening) :=
  sequenceFin T fun c => openTree parameter seed tree leaf c.val (selected c)

/-! ## Verification -/

/-- Two sibling nodes in order, from the one a fold reached and the other one. -/
def ordered (reachedIsRight : Bool) (reached other : Digest) : Digest × Digest :=
  if reachedIsRight then (other, reached) else (reached, other)

/-- One level up in a subtree: `value` is the node at level `z` above child `e`. -/
def subtreeStep (parameter : Digest) (tree leaf c s j e z : ℕ) (value sibling : Digest) :
    m Digest :=
  if e / 2 ^ z % 2 = 0 then
    subtreeHash parameter tree leaf c s j (z + 1) (e / 2 ^ (z + 1)) value sibling
  else
    subtreeHash parameter tree leaf c s j (z + 1) (e / 2 ^ (z + 1)) sibling value

/-- The two nodes of level 2 that the opening of a subtree reaches: walk chain `i` the `d_i`
steps to its top, hash the tops into the leaf, and fold two levels. -/
def subtreeNodesFromOpening (parameter : Digest) (tree leaf c s j e : ℕ) (word : Codeword)
    (opening : SubtreeOpening) : m (Digest × Digest) := do
  let tops ← sequenceFin 6 fun i =>
    WotsC.chain parameter (chainAddress tree leaf c s j e i.val) (4 - (word i).val) (word i).val
      (opening.chainValues i)
  let value ← leafHash parameter tree leaf c s j e tops
  let value ← subtreeStep parameter tree leaf c s j e 0 value (opening.path 0)
  let value ← subtreeStep parameter tree leaf c s j e 1 value (opening.path 1)
  return ordered (e / 4 % 2 = 1) value (opening.path 2)

/-- One level up in tree `c`: `value` is the node at level `z` above super-child `s`. -/
def treeStep (parameter : Digest) (tree leaf c s z : ℕ) (value sibling : Digest) : m Digest :=
  if s / 2 ^ z % 2 = 0 then
    treeHash parameter tree leaf c (z + 1) (s / 2 ^ (z + 1)) value sibling
  else
    treeHash parameter tree leaf c (z + 1) (s / 2 ^ (z + 1)) sibling value

/-- The two nodes of level 3 that the opening of tree `c` reaches. -/
def nodesFromOpening (parameter : Digest) (tree leaf c : ℕ) (mark : Mark)
    (opening : TreeOpening) : m (Digest × Digest) := do
  let nodes ← sequenceFin 2 fun j =>
    subtreeNodesFromOpening parameter tree leaf c mark.superChild.val j.val (mark.child j).val
      (lut (mark.word j)) (opening.subtrees j)
  let value ← superChildHash parameter tree leaf c mark.superChild.val nodes
  let value ← treeStep parameter tree leaf c mark.superChild.val 0 value (opening.path 0)
  let value ← treeStep parameter tree leaf c mark.superChild.val 1 value (opening.path 1)
  let value ← treeStep parameter tree leaf c mark.superChild.val 2 value (opening.path 2)
  return ordered (mark.superChild.val / 8 % 2 = 1) value (opening.path 3)

/-- The key a signature reaches. -/
def publicKeyFromSignature (parameter : Digest) (tree leaf : ℕ) (selected : Fin T → Mark)
    (signature : Fin T → TreeOpening) : m (Fin T → Digest × Digest) :=
  sequenceFin T fun c => nodesFromOpening parameter tree leaf c.val (selected c) (signature c)

/-- The range in which the forest is defined as intended: a tree number fits its 3 bits of the
position. -/
structure Valid : Prop where
  trees_pos : 0 < T
  trees_le : T ≤ 8

instance : Decidable (Valid T) :=
  decidable_of_iff (0 < T ∧ T ≤ 8) ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.trees_pos, h.trees_le⟩⟩

end Sphincs.LeanSphincs.Forest

namespace Sphincs.LeanSphincs

/-- The two-level forest with `T` trees. The WOTS+C key of the leaf signs the `32 T` bytes of the
key. -/
def forest (T : ℕ) : FewTime where
  Selection := Fin T → Forest.Mark
  Opening := Fin T → Forest.TreeOpening
  selectionBytes := Forest.messageBytes T
  select := Forest.marks T
  publicKey := fun parameter seed tree leaf => do
    return Forest.keyBytes T (← Forest.publicKey T parameter seed tree leaf)
  sign := fun parameter seed tree leaf selected => Forest.sign T parameter seed tree leaf selected
  publicKeyFromSignature := fun parameter tree leaf selected signature => do
    return Forest.keyBytes T
      (← Forest.publicKeyFromSignature T parameter tree leaf selected signature)

end Sphincs.LeanSphincs
