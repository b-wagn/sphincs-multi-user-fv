import Sphincs.Proof.Reduction.Public

/-!
# The nodes of a shape under a hash function that answers them by labels

The two hashes of the instances of a few-time signature, read from the labels of a shape: the
tweakable hash of the payload of a node is the first half of its label, and the derivation of a
node whose payload is the seed is its label.
-/

namespace Sphincs.LeanSphincs

variable {trees leaves : ℕ}

/-- `H` answers the input of every node of the shape by its label. -/
def Shape.Labelled (S : Shape trees leaves) (H : HashFun) (P : Digest) (seed : Seed)
    (lab : S.Idx → HashOutput) : Prop :=
  ∀ i, H (Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab)) = lab i

/-- The inputs of the nodes of a shape. -/
def Shape.inputs (S : Shape trees leaves) (P : Digest) (seed : Seed) (lab : S.Idx → HashOutput) :
    Set Bytes :=
  Set.range fun i => Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab)

variable {S : Shape trees leaves} {H : HashFun} {P : Digest} {seed : Seed}
  {lab : S.Idx → HashOutput}

/-- The tweakable hash of the payload of a node under its address is the first half of its
label. -/
theorem Shape.reads_node (hH : S.Labelled H P seed lab) (i : S.Idx) {a : Address}
    {payload : Bytes} (ha : S.addr i = a) (hpay : payOf (S.atoms i) seed lab = payload) :
    Reads H (S.inputs P seed lab) (Hashing.tweakable P a payload) (firstHalf (lab i)) := by
  subst ha hpay
  unfold Hashing.tweakable
  refine Reads.bind (Reads.hash ⟨i, rfl⟩) ?_
  rw [hH i]
  exact Reads.pure _

/-- The derivation of a node whose payload is the seed is its label. -/
theorem Shape.reads_derive (hH : S.Labelled H P seed lab) (i : S.Idx) {a : Address}
    (ha : S.addr i = a) (hpay : S.atoms i = [.seed]) :
    Reads H (S.inputs P seed lab) (Hashing.derive P seed a) (lab i) := by
  subst ha
  have hin : Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab) =
      Hashing.tweakableInput P (S.addr i) (bytes 32 seed) := by
    rw [hpay, payOf_singleton]
    rfl
  unfold Hashing.derive
  have h := hH i
  rw [hin] at h
  rw [← h]
  exact Reads.hash ⟨i, hin⟩

/-- The half of a pair, by the parity of a number. -/
theorem halfAt_mod (j : ℕ) (h : j % 2 < 2) (output : HashOutput) :
    halfAt ⟨j % 2, h⟩ output = half j output := by
  unfold halfAt half
  by_cases h0 : j % 2 = 0
  · rw [if_pos h0, if_pos (Fin.ext h0)]
  · rw [if_neg h0, if_neg fun h' => h0 (congrArg Fin.val h')]

/-- The sibling of the ancestor at height `z` of a leaf of a tree of height `a`. -/
theorem sibling_lt {a j z : ℕ} (hj : j < 2 ^ a) (hz : z < a) :
    Nat.xor (j / 2 ^ z) 1 < 2 ^ (a - z) := by
  have hdiv : j / 2 ^ z < 2 ^ (a - z) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    have : a - z + z = a := by omega
    rwa [this]
  exact Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))

/-- The payload of halves that are listed element by element. -/
theorem payOf_map_flatMap {α Idx : Type} (l : List α) (k : α → List (Idx × Fin 2)) (seed : Seed)
    (lab : Idx → HashOutput) :
    payOf ((l.flatMap k).map fun jh => Atom.half jh.1 jh.2) seed lab =
      (l.map fun c => payOf ((k c).map fun jh => Atom.half jh.1 jh.2) seed lab).flatten := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.map_append, payOf_append, ih, List.map_cons,
      List.flatten_cons]

/-- A value depends on the halves of its part. -/
theorem Atom.value_congr {Idx : Type} {atom : Atom Idx} {lab lab' : Idx → HashOutput}
    (h : ∀ i hf, atom = .half i hf → halfAt hf (lab i) = halfAt hf (lab' i)) :
    atom.value lab = atom.value lab' := by
  cases atom with
  | half i hf => exact h i hf rfl
  | seed => rfl
  | const value => rfl

end Sphincs.LeanSphincs
