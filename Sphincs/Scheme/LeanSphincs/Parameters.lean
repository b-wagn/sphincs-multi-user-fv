import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar

/-!
# leanSphincs: parameters

leanSphincs (https://sphincs.art) is a SPHINCS-style scheme. A key has an index of `h` bits and
one of two shapes:

* **pruned**: one tree of height `h`, of which key generation builds a kept subtree of `2^b`
  leaves and replaces the siblings above it by surrogates (`b = h`: the full key). The signer
  grinds its randomizer until the index lands in the kept subtree.
* **layered**: a hypertree of `d` layers whose layers below the top have height `ℓ`. Key
  generation builds the top layer; nothing is pruned.

Every leaf of a layer is a WOTS+C key of `v` chains of `2^w` positions with digit sum `T`. Under
every bottom leaf sits an instance of a few-time signature (`FewTime`): FORS, or a two-level
forest of WOTS keys. Its sizes are not part of `Params`.

## Which leanSphincs

The files of this directory follow the Lean model of the FORS library of sphincs.art at
version 3 (`formal/sphincs/FORS/Scheme.lean`, commit `8fdce4c`), for a wider range of
parameters: with FORS, the keys, the randomizers, the message digest, WOTS+C and the trees are
meant to make the same hash calls on the same bytes. The two were compared by reading; no
equivalence is proved.

Version 3 has no forest. `Forest.lean` is the few-time signature of version 2.1, here under the
keys, the randomizers and the message digest of version 3. The forest scheme of version 2.1
itself is a different scheme around the same few-time signature: it derives the parameter and
the randomizer by tweakable hashes, does not hash the root of the key into the message digest,
and reads the index after the selection. So the scheme with the forest is not a scheme of
sphincs.art: it is its forest in the frame of its FORS scheme, which is what lets the two
few-time signatures be compared under one proof.
-/

namespace Sphincs.LeanSphincs

/-- The shape of a key and the sizes of its one-time signature. -/
structure Params where
  /-- `h`: the bits of the index. -/
  totalHeight : ℕ
  /-- `d`: the layers of the hypertree. -/
  layers : ℕ
  /-- `ℓ`: the height of every layer below the top one. -/
  lowerHeight : ℕ
  /-- `b`: key generation builds a subtree of `2^b` instances; `b = h` builds them all. -/
  keptHeight : ℕ
  /-- `w`: the bits of a WOTS+C digit; a chain has `2^w` positions. -/
  winternitzBits : ℕ
  /-- `v`: the chains of a WOTS+C key. -/
  chains : ℕ
  /-- `T`: the digit sum of a WOTS+C codeword. -/
  targetSum : ℕ
deriving DecidableEq, Repr

namespace Params

/-! ## The key shapes of sphincs.art -/

/-- A pruned key of height `h` keeping `2^b` instances, under the signer-friendly code: 64 chains
of 4 positions, digit sum 128. -/
def pruned (h b : ℕ) : Params where
  totalHeight := h
  layers := 1
  lowerHeight := 0
  keptHeight := b
  winternitzBits := 2
  chains := 64
  targetSum := 128

/-- A layered key of height `h` with `d` layers, the lower ones of height `ℓ`, under the
signer-friendly code. -/
def layered (h d ℓ : ℕ) : Params where
  totalHeight := h
  layers := d
  lowerHeight := ℓ
  keptHeight := h
  winternitzBits := 2
  chains := 64
  targetSum := 128

/-- `pruned` under the compact code: 32 chains of 16 positions, digit sum 301. -/
def compactPruned (h b : ℕ) : Params :=
  { pruned h b with winternitzBits := 4, chains := 32, targetSum := 301 }

/-- `layered` under the compact code: 32 chains of 16 positions, digit sum 301. -/
def compactLayered (h d ℓ : ℕ) : Params :=
  { layered h d ℓ with winternitzBits := 4, chains := 32, targetSum := 301 }

/-! ## Derived sizes -/

variable (p : Params)

/-- The positions of a WOTS+C chain, `2^w`. -/
def chainLength : ℕ := 2 ^ p.winternitzBits

/-- The height of the top layer, `h - ℓ (d - 1)`. -/
def topHeight : ℕ := p.totalHeight - p.lowerHeight * (p.layers - 1)

/-- The height of layer `j`. Layers are counted from the bottom, as in FIPS 205. -/
def layerHeight (j : ℕ) : ℕ := if j + 1 = p.layers then p.topHeight else p.lowerHeight

/-- The index bits below layer `j`, `ℓ j`. -/
def heightBelow (j : ℕ) : ℕ := p.lowerHeight * j

/-- `h_0`, the height of the bottom layer. -/
def bottomHeight : ℕ := p.layerHeight 0

/-- The height of the kept subtree inside the top layer, `b - ℓ (d - 1)`. -/
def keptTopHeight : ℕ := p.keptHeight - p.lowerHeight * (p.layers - 1)

/-- `TB = ⌈(h - h_0) / 8⌉`: the digest bytes that select the tree of the bottom layer. -/
def treeIndexBytes : ℕ := (p.totalHeight - p.bottomHeight + 7) / 8

/-- `LB = ⌈h_0 / 8⌉`: the digest bytes that select the leaf of that tree. -/
def leafIndexBytes : ℕ := (p.bottomHeight + 7) / 8

/-- The digest bytes that select the instance, `TB + LB`. -/
def indexBytes : ℕ := p.treeIndexBytes + p.leafIndexBytes

/-! ## Admissible parameters -/

/-- The parameter ranges in which the scheme is defined as intended: every index, counter and
node number fits its address field, and the WOTS+C digits cover the 128 bits they encode.

This is well-formedness only. It does not make signing succeed: a digit sum far from its mean, or
a kept subtree far smaller than the tree, lets the searches of the signer run out of attempts. -/
structure Valid : Prop where
  layers_pos : 0 < p.layers
  /-- Layers below the top one have leaves of their own: with `lower_le` this gives `d ≤ h`. -/
  lowerHeight_pos : 1 < p.layers → 0 < p.lowerHeight
  /-- The top layer is at least as tall as the others. -/
  lower_le : p.lowerHeight * p.layers ≤ p.totalHeight
  /-- The kept subtree lies in the top layer. -/
  below_le_kept : p.lowerHeight * (p.layers - 1) ≤ p.keptHeight
  kept_le : p.keptHeight ≤ p.totalHeight
  /-- A leaf and a node number fit 32 bits, a tree number 96 bits. -/
  totalHeight_le : p.totalHeight ≤ 32
  /-- A byte holds a whole number of digits. -/
  winternitzBits_dvd : p.winternitzBits ∣ 8
  winternitzBits_pos : 0 < p.winternitzBits
  /-- The digits cover the 128 bits of the hash they encode. -/
  chains_mul : p.chains * p.winternitzBits = 128
  targetSum_le : p.targetSum ≤ p.chains * (p.chainLength - 1)

instance : Decidable p.Valid :=
  decidable_of_iff
    (0 < p.layers ∧ (1 < p.layers → 0 < p.lowerHeight) ∧
      p.lowerHeight * p.layers ≤ p.totalHeight ∧
      p.lowerHeight * (p.layers - 1) ≤ p.keptHeight ∧ p.keptHeight ≤ p.totalHeight ∧
      p.totalHeight ≤ 32 ∧ p.winternitzBits ∣ 8 ∧ 0 < p.winternitzBits ∧
      p.chains * p.winternitzBits = 128 ∧ p.targetSum ≤ p.chains * (p.chainLength - 1))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
      fun h => ⟨h.layers_pos, h.lowerHeight_pos, h.lower_le, h.below_le_kept, h.kept_le,
        h.totalHeight_le, h.winternitzBits_dvd, h.winternitzBits_pos, h.chains_mul,
        h.targetSum_le⟩⟩

/-- The pruned key of height 24 that keeps `2^12` instances. -/
example : (pruned 24 12).Valid := by decide

/-- The layered key of height 24, `10 + 7 + 7`. -/
example : (layered 24 3 7).Valid := by decide

/-- A compact pruned key and a compact layered key, `12 + 8 + 8`. -/
example : (compactPruned 22 12).Valid ∧ (compactLayered 28 3 8).Valid := by decide

end Params

end Sphincs.LeanSphincs
