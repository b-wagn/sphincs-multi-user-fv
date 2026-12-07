import Sphincs.Scheme.LeanSphincs.FewTime

/-!
# leanSphincs: FORS

FORS as in FIPS 205: `k` trees of `2^a` leaves, a leaf being the hash of a secret. A signature
opens one leaf per tree; the key of an instance is one hash of the `k` roots. Unlike in
FIPS 205, the secrets are derived two per hash, as in version 3 of sphincs.art.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs.Fors

variable (k a : ℕ)

/-- The opening of one tree: the secret of the selected leaf and its path. -/
structure TreeOpening where
  secret : Digest
  path : Fin a → Digest
deriving DecidableEq

/-- `MD = ⌈k a / 8⌉`: the digest bytes that select the `k` leaves. -/
def messageBytes : ℕ := (k * a + 7) / 8

/-- The leaf of tree `κ`: bits `a κ .. a κ + a - 1` of the first `MD` bytes, most significant
first (FIPS 205's `base_2b`). -/
def leaves (selection : Bytes) : Fin k → Fin (2 ^ a) := fun κ =>
  ⟨toInt (selection.take (messageBytes k a)) / 2 ^ (8 * messageBytes k a - a * (κ.val + 1)) %
    2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩

/-- `κ 2^(a - z) + j`: the number of node `j` at height `z` of tree `κ` among the nodes of that
height of all trees. -/
def nodeNumber (κ z j : ℕ) : ℕ := κ * 2 ^ (a - z) + j

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The derivation of the sibling leaves `2 u` and `2 u + 1` of tree `κ`: leaf `2 u` takes its
first 16 bytes and leaf `2 u + 1` its last 16. -/
def secretPair (parameter : Digest) (seed : Seed) (tree leaf κ u : ℕ) : m HashOutput :=
  Hashing.derive parameter seed
    { instanceAddress tree leaf .forsPrf with hashOrIndex := nodeNumber a κ 0 (2 * u) }

/-- A leaf: the hash of its secret. -/
def leafHash (parameter : Digest) (tree leaf κ j : ℕ) (secret : Digest) : m Digest :=
  Hashing.tweakable parameter
    { instanceAddress tree leaf .forsTree with hashOrIndex := nodeNumber a κ 0 j } (bytes 16 secret)

/-- A node at height `z ≥ 1`: the hash of its two children. -/
def nodeHash (parameter : Digest) (tree leaf κ z j : ℕ) (left right : Digest) : m Digest :=
  Hashing.tweakable parameter
    { instanceAddress tree leaf .forsTree with
      chainOrHeight := z, hashOrIndex := nodeNumber a κ z j }
    (bytes 16 left ++ bytes 16 right)

/-- Node `j` at height `z` of tree `κ`, from the seed. A node at height 1 derives the secrets of
its two leaves once. -/
def node (parameter : Digest) (seed : Seed) (tree leaf κ : ℕ) : ℕ → ℕ → m Digest
  | 0, j => do
    let output ← secretPair a parameter seed tree leaf κ (j / 2)
    leafHash a parameter tree leaf κ j (half j output)
  | 1, j => do
    let output ← secretPair a parameter seed tree leaf κ j
    let left ← leafHash a parameter tree leaf κ (2 * j) (firstHalf output)
    let right ← leafHash a parameter tree leaf κ (2 * j + 1) (secondHalf output)
    nodeHash a parameter tree leaf κ 1 j left right
  | z + 2, j => do
    let left ← node parameter seed tree leaf κ (z + 1) (2 * j)
    let right ← node parameter seed tree leaf κ (z + 1) (2 * j + 1)
    nodeHash a parameter tree leaf κ (z + 2) j left right

/-- `T_k` of the `k` roots: the key of an instance. -/
def rootsHash (parameter : Digest) (tree leaf : ℕ) (roots : Fin k → Digest) : m Digest :=
  Hashing.tweakable parameter (instanceAddress tree leaf .forsRoots)
    (List.ofFn fun κ => bytes 16 (roots κ)).flatten

/-- The key of an instance, from the seed (FIPS 205's `fors_pkGen`). -/
def publicKey (parameter : Digest) (seed : Seed) (tree leaf : ℕ) : m Digest := do
  let roots ← sequenceFin k fun κ => node a parameter seed tree leaf κ.val a 0
  rootsHash k parameter tree leaf roots

/-- The opening of tree `κ` at leaf `j`: its secret and the siblings at heights `0 .. a - 1`. One
derivation gives the secret and its sibling's. -/
def openTree (parameter : Digest) (seed : Seed) (tree leaf κ j : ℕ) : m (TreeOpening a) := do
  let output ← secretPair a parameter seed tree leaf κ (j / 2)
  let sibling ← leafHash a parameter tree leaf κ (Nat.xor j 1) (half (Nat.xor j 1) output)
  let path ← sequenceFin a fun z =>
    if z.val = 0 then pure sibling
    else node a parameter seed tree leaf κ z.val (Nat.xor (j / 2 ^ z.val) 1)
  return { secret := half j output, path }

/-- The opening of every tree at the leaf the digest selects (FIPS 205's `fors_sign`). -/
def sign (parameter : Digest) (seed : Seed) (tree leaf : ℕ) (selected : Fin k → Fin (2 ^ a)) :
    m (Fin k → TreeOpening a) :=
  sequenceFin k fun κ => openTree a parameter seed tree leaf κ.val (selected κ).val

/-- The root an opening reaches. -/
def rootFromOpening (parameter : Digest) (tree leaf κ j : ℕ) (opening : TreeOpening a) :
    m Digest := do
  let value ← leafHash a parameter tree leaf κ j opening.secret
  (List.finRange a).foldlM (fun value z =>
    if j / 2 ^ z.val % 2 = 0 then
      nodeHash a parameter tree leaf κ (z.val + 1) (j / 2 ^ (z.val + 1)) value (opening.path z)
    else
      nodeHash a parameter tree leaf κ (z.val + 1) (j / 2 ^ (z.val + 1)) (opening.path z) value)
    value

/-- The key a signature reaches (FIPS 205's `fors_pkFromSig`). -/
def publicKeyFromSignature (parameter : Digest) (tree leaf : ℕ)
    (selected : Fin k → Fin (2 ^ a)) (signature : Fin k → TreeOpening a) : m Digest := do
  let roots ← sequenceFin k fun κ =>
    rootFromOpening a parameter tree leaf κ.val (selected κ).val (signature κ)
  rootsHash k parameter tree leaf roots

/-- The parameter ranges in which FORS is defined as intended. -/
structure Valid : Prop where
  trees_pos : 0 < k
  height_pos : 0 < a
  /-- A node number `κ 2^a + j` fits 32 bits. -/
  nodes_le : k * 2 ^ a ≤ 2 ^ 32

instance : Decidable (Valid k a) :=
  decidable_of_iff (0 < k ∧ 0 < a ∧ k * 2 ^ a ≤ 2 ^ 32)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun h => ⟨h.trees_pos, h.height_pos, h.nodes_le⟩⟩

end Sphincs.LeanSphincs.Fors

namespace Sphincs.LeanSphincs

/-- FORS with `k` trees of height `a`. The WOTS+C key of the leaf signs the 16-byte key. -/
def fors (k a : ℕ) : FewTime where
  Selection := Fin k → Fin (2 ^ a)
  Opening := Fin k → Fors.TreeOpening a
  selectionBytes := Fors.messageBytes k a
  select := Fors.leaves k a
  publicKey := fun parameter seed tree leaf => do
    return bytes 16 (← Fors.publicKey k a parameter seed tree leaf)
  sign := fun parameter seed tree leaf selected => Fors.sign k a parameter seed tree leaf selected
  publicKeyFromSignature := fun parameter tree leaf selected signature => do
    return bytes 16 (← Fors.publicKeyFromSignature k a parameter tree leaf selected signature)

end Sphincs.LeanSphincs
