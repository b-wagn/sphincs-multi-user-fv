import Sphincs.Proof.Reduction.Layout

/-!
# Payloads made of parts

Every payload of the scheme is a concatenation of parts of fixed lengths: 16-byte halves of
labels, the 32-byte seed, and bytes that do not depend on the key. A payload given by its parts
determines the halves and the seed that it contains, so a layout given by parts
(`Layout.ofAtoms`) has the properties of its payloads for free.
-/

namespace Sphincs.LeanSphincs

/-- A part of a payload. -/
inductive Atom (Idx : Type) where
  /-- A half of the label of a node: 16 bytes. -/
  | half (i : Idx) (h : Fin 2)
  /-- The seed: 32 bytes. -/
  | seed
  /-- Bytes that do not depend on the key. -/
  | const (value : Bytes)
deriving DecidableEq

namespace Atom

variable {Idx : Type}

/-- The bytes of a part. -/
def eval (seed : Seed) (lab : Idx → HashOutput) : Atom Idx → Bytes
  | .half i h => bytes 16 (halfAt h (lab i))
  | .seed => bytes 32 seed
  | .const value => value

/-- The length of a part. -/
def length : Atom Idx → ℕ
  | .half _ _ => 16
  | .seed => 32
  | .const value => value.length

theorem length_eval (seed : Seed) (lab : Idx → HashOutput) (atom : Atom Idx) :
    (atom.eval seed lab).length = atom.length := by
  cases atom <;> simp [eval, length, length_bytes]

end Atom

variable {Idx : Type}

/-- The payload with these parts. -/
def payOf (atoms : List (Atom Idx)) (seed : Seed) (lab : Idx → HashOutput) : Bytes :=
  (atoms.map (Atom.eval seed lab)).flatten

/-- The length of a payload with these parts. -/
def atomsLength (atoms : List (Atom Idx)) : ℕ := (atoms.map Atom.length).sum

@[simp] theorem payOf_nil (seed : Seed) (lab : Idx → HashOutput) :
    payOf ([] : List (Atom Idx)) seed lab = [] := rfl

@[simp] theorem payOf_cons (atom : Atom Idx) (atoms : List (Atom Idx)) (seed : Seed)
    (lab : Idx → HashOutput) :
    payOf (atom :: atoms) seed lab = atom.eval seed lab ++ payOf atoms seed lab := rfl

theorem payOf_append (atoms atoms' : List (Atom Idx)) (seed : Seed) (lab : Idx → HashOutput) :
    payOf (atoms ++ atoms') seed lab = payOf atoms seed lab ++ payOf atoms' seed lab := by
  simp [payOf]

theorem length_payOf (atoms : List (Atom Idx)) (seed : Seed) (lab : Idx → HashOutput) :
    (payOf atoms seed lab).length = atomsLength atoms := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    rw [payOf_cons, List.length_append, ih, Atom.length_eval]
    simp [atomsLength]

@[simp] theorem atomsLength_nil : atomsLength ([] : List (Atom Idx)) = 0 := rfl

@[simp] theorem atomsLength_cons (atom : Atom Idx) (atoms : List (Atom Idx)) :
    atomsLength (atom :: atoms) = atom.length + atomsLength atoms := by
  simp [atomsLength]

@[simp] theorem atomsLength_append (atoms atoms' : List (Atom Idx)) :
    atomsLength (atoms ++ atoms') = atomsLength atoms + atomsLength atoms' := by
  simp [atomsLength]

/-- Parts of one length. -/
theorem atomsLength_eq_mul {atoms : List (Atom Idx)} {n : ℕ}
    (h : ∀ atom ∈ atoms, atom.length = n) : atomsLength atoms = n * atoms.length := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    rw [atomsLength_cons, h atom List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem atom ha), List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- A part of a payload, over more nodes. -/
def Atom.map {Idx' : Type} (f : Idx → Idx') : Atom Idx → Atom Idx'
  | .half i h => .half (f i) h
  | .seed => .seed
  | .const value => .const value

@[simp] theorem Atom.length_map {Idx' : Type} (f : Idx → Idx') (atom : Atom Idx) :
    (atom.map f).length = atom.length := by
  cases atom <;> rfl

@[simp] theorem atomsLength_map {Idx' : Type} (f : Idx → Idx') (atoms : List (Atom Idx)) :
    atomsLength (atoms.map (Atom.map f)) = atomsLength atoms := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih => rw [List.map_cons, atomsLength_cons, atomsLength_cons, ih, Atom.length_map]

theorem Atom.eval_map {Idx' : Type} (f : Idx → Idx') (seed : Seed) (lab : Idx' → HashOutput)
    (atom : Atom Idx) : (atom.map f).eval seed lab = atom.eval seed (lab ∘ f) := by
  cases atom <;> rfl

theorem payOf_map {Idx' : Type} (f : Idx → Idx') (seed : Seed) (lab : Idx' → HashOutput)
    (atoms : List (Atom Idx)) :
    payOf (atoms.map (Atom.map f)) seed lab = payOf atoms seed (lab ∘ f) := by
  induction atoms with
  | nil => rw [List.map_nil, payOf_nil, payOf_nil]
  | cons atom atoms ih => rw [List.map_cons, payOf_cons, payOf_cons, ih, Atom.eval_map]

/-- A payload depends on the halves and the seed that it contains. -/
theorem payOf_congr {atoms : List (Atom Idx)} {seed seed' : Seed} {lab lab' : Idx → HashOutput}
    (hhalf : ∀ i h, Atom.half i h ∈ atoms → halfAt h (lab i) = halfAt h (lab' i))
    (hseed : Atom.seed ∈ atoms → seed = seed') : payOf atoms seed lab = payOf atoms seed' lab' := by
  induction atoms with
  | nil => rw [payOf_nil, payOf_nil]
  | cons atom atoms ih =>
    have hhalf' : ∀ i h, Atom.half i h ∈ atoms → halfAt h (lab i) = halfAt h (lab' i) := by
      intro i h hmem
      exact hhalf i h (List.mem_cons_of_mem atom hmem)
    have hseed' : Atom.seed ∈ atoms → seed = seed' := by
      intro hmem
      exact hseed (List.mem_cons_of_mem atom hmem)
    have hrest : payOf atoms seed lab = payOf atoms seed' lab' := ih hhalf' hseed'
    have hatom : atom.eval seed lab = atom.eval seed' lab' := by
      cases atom with
      | half i h =>
        have := hhalf i h List.mem_cons_self
        simp only [Atom.eval, this]
      | seed =>
        have := hseed List.mem_cons_self
        simp only [Atom.eval, this]
      | const value => rfl
    rw [payOf_cons, payOf_cons, hrest, hatom]

/-- A payload determines the halves and the seed that it contains. -/
theorem payOf_inj {atoms : List (Atom Idx)} {seed seed' : Seed} {lab lab' : Idx → HashOutput}
    (h : payOf atoms seed lab = payOf atoms seed' lab') :
    (∀ i hf, Atom.half i hf ∈ atoms → halfAt hf (lab i) = halfAt hf (lab' i)) ∧
      (Atom.seed ∈ atoms → seed = seed') := by
  induction atoms with
  | nil => exact ⟨fun _ _ hmem => absurd hmem (by simp), fun hmem => absurd hmem (by simp)⟩
  | cons atom atoms ih =>
    rw [payOf_cons, payOf_cons] at h
    obtain ⟨hatom, hrest⟩ := List.append_inj h (by rw [Atom.length_eval, Atom.length_eval])
    obtain ⟨ih1, ih2⟩ := ih hrest
    refine ⟨fun i hf hmem => ?_, fun hmem => ?_⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact bytes_injective 16 hatom
      · exact ih1 i hf hmem
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact bytes_injective 32 hatom
      · exact ih2 hmem

/-- The halves among the parts. -/
def atomReads (atoms : List (Atom Idx)) : List (Idx × Fin 2) :=
  atoms.filterMap fun atom =>
    match atom with
    | .half i h => some (i, h)
    | _ => none

theorem mem_atomReads {atoms : List (Atom Idx)} {jh : Idx × Fin 2} :
    jh ∈ atomReads atoms ↔ Atom.half jh.1 jh.2 ∈ atoms := by
  unfold atomReads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨atom, hmem, hatom⟩
    cases atom with
    | half i h =>
      simp only [Option.some.injEq] at hatom
      subst hatom
      exact hmem
    | seed => simp at hatom
    | const value => simp at hatom
  · intro hmem
    exact ⟨_, hmem, rfl⟩

/-- A layout whose payloads are given by their parts. -/
def Layout.ofAtoms (Idx : Type) [Fintype Idx] [DecidableEq Idx] (addr : Digest → Idx → Address)
    (fits : ∀ P i, (addr P i).Fits) (atoms : Digest → Idx → List (Atom Idx)) (rank : Idx → ℕ)
    (rank_atoms : ∀ P i j h, Atom.half j h ∈ atoms P i → rank j < rank i)
    (node_inj : ∀ P seed seed' lab lab' i j, addr P i = addr P j →
      payOf (atoms P i) seed lab = payOf (atoms P j) seed' lab' → i = j)
    (length_ne : ∀ P i, atomsLength (atoms P i) ≠ 36 ∧ atomsLength (atoms P i) ≠ 45)
    (aim : Digest → Address → Option Idx) (sep : Finset (Idx × Fin 2))
    (sep_atoms : ∀ P i, Atom.seed ∉ atoms P i → ∃ j h, Atom.half j h ∈ atoms P i ∧ (j, h) ∈ sep) :
    Layout where
  Idx := Idx
  addr := addr
  fits := fits
  reads := fun P i => atomReads (atoms P i)
  seeded := fun P i => decide (Atom.seed ∈ atoms P i)
  pay := fun P seed lab i => payOf (atoms P i) seed lab
  rank := rank
  rank_reads := fun P i jh hjh => rank_atoms P i jh.1 jh.2 (mem_atomReads.mp hjh)
  pay_congr := fun P seed seed' lab lab' i hhalf hseed =>
    payOf_congr (fun j h hmem => hhalf (j, h) (mem_atomReads.mpr hmem))
      (fun hmem => hseed (decide_eq_true hmem))
  pay_inj := fun P seed seed' lab lab' i h =>
    ⟨fun jh hjh => (payOf_inj h).1 jh.1 jh.2 (mem_atomReads.mp hjh),
      fun hseeded => (payOf_inj h).2 (of_decide_eq_true hseeded)⟩
  node_inj := node_inj
  pay_length := fun P seed lab i => by
    rw [length_payOf]
    exact length_ne P i
  aim := aim
  sep := sep
  sep_reads := fun P i hs => by
    obtain ⟨j, h, hmem, hsep⟩ := sep_atoms P i (of_decide_eq_false hs)
    exact ⟨(j, h), mem_atomReads.mpr hmem, hsep⟩

end Sphincs.LeanSphincs
