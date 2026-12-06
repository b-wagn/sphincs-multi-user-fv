import Sphincs.Proof.Reduction.Formats
import Sphincs.Proof.Simulator.Build

/-!
# The hash structure of `N` keys

A layout describes the tweakable hashes of one key: its nodes, the address of each node, and the
payload that the node hashes, made of halves of the labels of other nodes and possibly of the
seed. With the two derivations from the seed and the randomizers of the messages, the layouts of
`N` keys form one hash structure over one table: a seed per user and the two halves of the label
of every node.

Different nodes hash different inputs as soon as the users have different seeds and two users
with the same parameter differ in the values that their nodes hash (`Layout.injective_build`).
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim

/-- The half of a hash output with this number. -/
def halfAt (h : Fin 2) (output : HashOutput) : Digest :=
  if h = 0 then firstHalf output else secondHalf output

@[simp] theorem halfAt_glue (h : Fin 2) (first second : Digest) :
    halfAt h (glue first second) = if h = 0 then first else second := by
  unfold halfAt
  split <;> simp

/-- A hash output is determined by its halves. -/
theorem eq_of_halfAt_eq {y y' : HashOutput} (h : ∀ i, halfAt i y = halfAt i y') : y = y' := by
  have h0 := h 0
  have h1 := h 1
  simp only [halfAt, if_true, Fin.isValue, one_ne_zero, if_false] at h0 h1
  rw [← glue_halves y, ← glue_halves y', h0, h1]

/-- The tweakable hashes of one key. -/
structure Layout where
  /-- The nodes. -/
  Idx : Type
  [fintype : Fintype Idx]
  [decEq : DecidableEq Idx]
  /-- The address of a node, under the parameter of the key. -/
  addr : Digest → Idx → Address
  fits : ∀ P i, (addr P i).Fits
  /-- The halves of labels that the payload of a node is made of. -/
  reads : Digest → Idx → List (Idx × Fin 2)
  /-- Whether the payload of a node contains the seed. -/
  seeded : Digest → Idx → Bool
  /-- The payload of a node, under the parameter, the seed and the labels of the key. -/
  pay : Digest → Seed → (Idx → HashOutput) → Idx → Bytes
  /-- A payload is made of labels of smaller rank. -/
  rank : Idx → ℕ
  rank_reads : ∀ P i jh, jh ∈ reads P i → rank jh.1 < rank i
  pay_congr : ∀ P seed seed' lab lab' i,
    (∀ jh ∈ reads P i, halfAt jh.2 (lab jh.1) = halfAt jh.2 (lab' jh.1)) →
    (seeded P i = true → seed = seed') → pay P seed lab i = pay P seed' lab' i
  pay_inj : ∀ P seed seed' lab lab' i, pay P seed lab i = pay P seed' lab' i →
    (∀ jh ∈ reads P i, halfAt jh.2 (lab jh.1) = halfAt jh.2 (lab' jh.1)) ∧
      (seeded P i = true → seed = seed')
  /-- Different nodes of a key hash different inputs. -/
  node_inj : ∀ P seed seed' lab lab' i j, addr P i = addr P j →
    pay P seed lab i = pay P seed' lab' j → i = j
  /-- No payload has a length that makes the input look like a randomizer derivation or a call
  of the message digest. -/
  pay_length : ∀ P seed lab i, (pay P seed lab i).length ≠ 36 ∧ (pay P seed lab i).length ≠ 45
  /-- The node whose label an answer under an address must not have. -/
  aim : Digest → Address → Option Idx
  /-- The halves of labels in which two users with the same parameter are asked to differ. -/
  sep : Finset (Idx × Fin 2)
  /-- A node whose payload does not contain the seed reads one of these halves. -/
  sep_reads : ∀ P i, seeded P i = false → ∃ jh ∈ reads P i, jh ∈ sep

attribute [instance] Layout.fintype Layout.decEq

namespace Layout

variable (L : Layout) (N : ℕ)

/-- The nodes of `N` keys: for each user the two derivations from the seed, the nodes of the
layout, and the randomizer of every message. -/
abbrev Node := Fin N × (Fin 2 ⊕ L.Idx ⊕ Message)

/-- The coordinates of the table: the seed of a user, and a half of the label of a node. -/
abbrev Coord := Fin N ⊕ (L.Node N × Fin 2)

/-- The values of the table. -/
abbrev Val : L.Coord N → Type := fun c => Sum.elim (fun _ => Seed) (fun _ => Digest) c

instance (c : L.Coord N) : DecidableEq (L.Val N c) := by
  cases c <;> exact inferInstanceAs (DecidableEq (BitVec _))

instance (c : L.Coord N) : Fintype (L.Val N c) := by
  cases c <;> exact inferInstanceAs (Fintype (BitVec _))

instance (c : L.Coord N) : Inhabited (L.Val N c) := by
  cases c <;> exact inferInstanceAs (Inhabited (BitVec _))

instance (c : L.Coord N) : Nonempty (L.Val N c) := ⟨default⟩

instance (c : L.Coord N) : SampleableType (L.Val N c) := by
  cases c <;> exact inferInstanceAs (SampleableType (BitVec _))

/-- The table. -/
abbrev Table := ∀ c, L.Val N c

noncomputable instance : Fintype (L.Table N) := Pi.instFintype

variable {L N}

/-- The node of the parameter of a user. -/
def paramNode (u : Fin N) : L.Node N := (u, .inl 0)

/-- The node of the key of the randomizers of a user. -/
def prfNode (u : Fin N) : L.Node N := (u, .inl 1)

/-- A node of the layout of a user. -/
def twNode (u : Fin N) (i : L.Idx) : L.Node N := (u, .inr (.inl i))

/-- The node of the randomizer of a message of a user. -/
def randNode (u : Fin N) (m : Message) : L.Node N := (u, .inr (.inr m))

/-- The coordinate of the seed of a user. -/
def seedC (u : Fin N) : L.Coord N := .inl u

/-- The coordinate of a half of a label. -/
def halfC (b : L.Node N) (h : Fin 2) : L.Coord N := .inr (b, h)

/-- The seed of a user. -/
def seed (T : L.Table N) (u : Fin N) : Seed := T (seedC u)

/-- A half of the label of a node. -/
def halfOf (T : L.Table N) (b : L.Node N) (h : Fin 2) : Digest := T (halfC b h)

/-- The label of a node. -/
def lab (T : L.Table N) (b : L.Node N) : HashOutput := glue (halfOf T b 0) (halfOf T b 1)

/-- The parameter of a user. -/
def param (T : L.Table N) (u : Fin N) : Digest := halfOf T (paramNode u) 0

/-- The key of the randomizers of a user. -/
def prf (T : L.Table N) (u : Fin N) : HashOutput := lab T (prfNode u)

/-- The labels of the layout of a user. -/
def labs (T : L.Table N) (u : Fin N) : L.Idx → HashOutput := fun i => lab T (twNode u i)

@[simp] theorem halfAt_lab (T : L.Table N) (b : L.Node N) (h : Fin 2) :
    halfAt h (lab T b) = halfOf T b h := by
  unfold lab
  rw [halfAt_glue]
  rcases Fin.exists_fin_two.mp ⟨h, rfl⟩ with rfl | rfl <;> simp

theorem firstHalf_lab (T : L.Table N) (b : L.Node N) : firstHalf (lab T b) = halfOf T b 0 := by
  simp [lab]

theorem secondHalf_lab (T : L.Table N) (b : L.Node N) : secondHalf (lab T b) = halfOf T b 1 := by
  simp [lab]

/-- A claim for a seed. -/
def seedClaim (u : Fin N) (s : Seed) : Claim (L.Coord N) (L.Val N) := ⟨seedC u, s⟩

/-- A claim for a half of a label. -/
def halfClaim (b : L.Node N) (h : Fin 2) (v : Digest) : Claim (L.Coord N) (L.Val N) :=
  ⟨halfC b h, v⟩

variable (L N)

/-- The input that a node hashes. -/
def build (T : L.Table N) : L.Node N → Bytes
  | (u, .inl d) => Hashing.seedInput (seed T u) (if d = 0 then 0 else 1)
  | (u, .inr (.inl i)) =>
    Hashing.tweakableInput (param T u) (L.addr (param T u) i)
      (L.pay (param T u) (seed T u) (labs T u) i)
  | (u, .inr (.inr m)) => Hashing.randomizerInput (prf T u) (param T u) m

/-- The coordinates that the input of a node is made of. -/
def ins (T : L.Table N) : L.Node N → List (L.Coord N)
  | (u, .inl _) => [seedC u]
  | (u, .inr (.inl i)) =>
    halfC (paramNode u) 0 :: ((L.reads (param T u) i).map fun jh => halfC (twNode u jh.1) jh.2) ++
      (if L.seeded (param T u) i then [seedC u] else [])
  | (u, .inr (.inr _)) => [halfC (paramNode u) 0, halfC (prfNode u) 0, halfC (prfNode u) 1]

open scoped Classical in
/-- The claims under which the answer `y` to the input `x` has the half that the layout aims
at. An input as long as a call of the message digest or a randomizer derivation aims at
nothing. -/
noncomputable def target : L.Node N → Bytes → HashOutput →
    Option (List (Claim (L.Coord N) (L.Val N)))
  | (u, .inr (.inl i)), x, y =>
    if h : ∃ P : Digest, ∃ a : Address, ∃ payload : Bytes,
        a.Fits ∧ payload.length ≠ 36 ∧ payload.length ≠ 45 ∧
          x = Hashing.tweakableInput P a payload ∧ L.aim P a = some i then
      some [halfClaim (paramNode u) 0 h.choose, halfClaim (twNode u i) 0 (firstHalf y)]
    else none
  | _, _, _ => none

variable {L N}

theorem ins_congr (T T' : L.Table N) (b : L.Node N) (h : ∀ c ∈ L.ins N T' b, T c = T' c) :
    L.ins N T b = L.ins N T' b := by
  obtain ⟨u, (d | i | m)⟩ := b
  · rfl
  · have hP : param T u = param T' u := h _ (by simp [ins])
    simp only [ins, hP]
  · rfl

theorem build_congr (T T' : L.Table N) (b : L.Node N) (h : ∀ c ∈ L.ins N T' b, T c = T' c) :
    L.build N T b = L.build N T' b := by
  obtain ⟨u, (d | i | m)⟩ := b
  · have hs : seed T u = seed T' u := h _ (by simp [ins])
    simp only [build, hs]
  · have hP : param T u = param T' u := h _ (by simp [ins])
    simp only [build, hP]
    refine congrArg _ (L.pay_congr _ _ _ _ _ i (fun jh hjh => ?_) fun hseeded => ?_)
    · simp only [labs, halfAt_lab]
      exact h _ (by
        simp only [ins, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨jh, hjh, rfl⟩))
    · exact h _ (by simp [ins, hseeded])
  · have hP : param T u = param T' u := h _ (by simp [ins])
    have h0 : halfOf T (prfNode u) 0 = halfOf T' (prfNode u) 0 := h _ (by simp [ins])
    have h1 : halfOf T (prfNode u) 1 = halfOf T' (prfNode u) 1 := h _ (by simp [ins])
    simp only [build, hP, prf, lab, h0, h1]

theorem build_inj (T T' : L.Table N) (b : L.Node N) (h : L.build N T b = L.build N T' b) :
    ∀ c ∈ L.ins N T' b, T c = T' c := by
  obtain ⟨u, (d | i | m)⟩ := b
  · intro c hc
    simp only [ins, List.mem_singleton] at hc
    subst hc
    exact (Hashing.seedInput_injective h).1
  · obtain ⟨hP, -, hpay⟩ := Hashing.tweakableInput_injective (L.fits _ _) (L.fits _ _) h
    rw [hP] at hpay
    obtain ⟨hreads, hseed⟩ := L.pay_inj _ _ _ _ _ i hpay
    intro c hc
    simp only [ins, List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with (rfl | ⟨jh, hjh, rfl⟩) | hc
    · exact hP
    · have := hreads jh hjh
      simp only [labs, halfAt_lab] at this
      exact this
    · split at hc
      · rename_i hseeded
        simp only [List.mem_singleton] at hc
        subst hc
        exact hseed hseeded
      · simp at hc
  · obtain ⟨hprf, hP, -⟩ := Hashing.randomizerInput_injective h
    have h0 := congrArg firstHalf hprf
    have h1 := congrArg secondHalf hprf
    simp only [prf, firstHalf_lab, secondHalf_lab] at h0 h1
    intro c hc
    simp only [ins, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hP
    · exact h0
    · exact h1

variable (L N)

/-- The hash structure of `N` keys. -/
noncomputable def builder : Builder (L.Coord N) (L.Val N) (L.Node N) Bytes HashOutput where
  ins := L.ins N
  build := L.build N
  ins_congr := ins_congr
  build_congr := build_congr
  build_inj := build_inj
  outs b := [halfC b 0, halfC b 1]
  label := lab
  label_congr := fun T T' b h => by
    have h0 : halfOf T b 0 = halfOf T' b 0 := h _ (by simp)
    have h1 : halfOf T b 1 = halfOf T' b 1 := h _ (by simp)
    simp only [lab, h0, h1]
  target := L.target N

/-- The users have different seeds, and two users with the same parameter differ in the first
half of the key of their randomizers and in every half of `sep`. -/
def Good (T : L.Table N) : Prop :=
  Function.Injective (seed T) ∧ ∀ u v : Fin N, u ≠ v → param T u = param T v →
    halfOf T (prfNode u) 0 ≠ halfOf T (prfNode v) 0 ∧
      ∀ c ∈ L.sep, halfOf T (twNode u c.1) c.2 ≠ halfOf T (twNode v c.1) c.2

instance (T : L.Table N) : Decidable (L.Good N T) :=
  inferInstanceAs (Decidable (Function.Injective (seed T) ∧
    ∀ u v : Fin N, u ≠ v → param T u = param T v →
      halfOf T (prfNode u) 0 ≠ halfOf T (prfNode v) 0 ∧
        ∀ c ∈ L.sep, halfOf T (twNode u c.1) c.2 ≠ halfOf T (twNode v c.1) c.2))

variable {L N}

/-- **Different nodes hash different inputs** when the users have different seeds and two users
with the same parameter differ in the halves of `sep`. -/
theorem injective_build {T : L.Table N} (hT : L.Good N T) : Function.Injective (L.build N T) := by
  rintro ⟨u, (d | i | m)⟩ ⟨u', (d' | i' | m')⟩ h
  · obtain ⟨hs, hd⟩ := Hashing.seedInput_injective h
    obtain rfl := hT.1 hs
    have : d = d' := by
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨d', rfl⟩ with rfl | rfl <;> simp_all
    rw [this]
  · have := congrArg List.length h
    simp only [build, Hashing.length_seedInput, Hashing.length_tweakableInput] at this
    omega
  · have := congrArg List.length h
    simp only [build, Hashing.length_seedInput, Hashing.length_randomizerInput] at this
    omega
  · have := congrArg List.length h
    simp only [build, Hashing.length_seedInput, Hashing.length_tweakableInput] at this
    omega
  · obtain ⟨hP, haddr, hpay⟩ := Hashing.tweakableInput_injective (L.fits _ _) (L.fits _ _) h
    rw [← hP] at haddr hpay
    obtain rfl := L.node_inj _ _ _ _ _ i i' haddr hpay
    obtain ⟨hreads, hseed⟩ := L.pay_inj _ _ _ _ _ i hpay
    by_cases hu : u = u'
    · rw [hu]
    · exfalso
      rcases hs : L.seeded (param T u) i with _ | _
      · obtain ⟨jh, hjh, hsep⟩ := L.sep_reads _ i hs
        have := hreads jh hjh
        simp only [labs, halfAt_lab] at this
        exact ((hT.2 u u' hu hP).2 jh hsep) this
      · exact hu (hT.1 (hseed hs))
  · have := congrArg List.length h
    simp only [build, Hashing.length_tweakableInput, Hashing.length_randomizerInput] at this
    have := (L.pay_length (param T u) (seed T u) (labs T u) i).2
    omega
  · have := congrArg List.length h
    simp only [build, Hashing.length_seedInput, Hashing.length_randomizerInput] at this
    omega
  · have := congrArg List.length h
    simp only [build, Hashing.length_tweakableInput, Hashing.length_randomizerInput] at this
    have := (L.pay_length (param T u') (seed T u') (labs T u') i').2
    omega
  · obtain ⟨hprf, hP, hm⟩ := Hashing.randomizerInput_injective h
    by_cases hu : u = u'
    · rw [hu, hm]
    · exfalso
      have h0 := congrArg firstHalf hprf
      simp only [prf, firstHalf_lab] at h0
      exact (hT.2 u u' hu hP).1 h0

/-- A call of the message digest is the input of no node. -/
theorem build_ne_digestInput (T : L.Table N) (b : L.Node N) (pk : PublicKey) (message : Message)
    (call : ℕ) (randomizer : Digest) :
    L.build N T b ≠ Hashing.digestInput pk message call randomizer := by
  intro h
  have hlen := congrArg List.length h
  obtain ⟨u, (d | i | m)⟩ := b
  · simp only [build, Hashing.length_seedInput, Hashing.length_digestInput] at hlen
    omega
  · simp only [build, Hashing.length_tweakableInput, Hashing.length_digestInput] at hlen
    have := (L.pay_length (param T u) (seed T u) (labs T u) i).1
    omega
  · simp only [build, Hashing.length_randomizerInput, Hashing.length_digestInput] at hlen
    omega

end Layout

end Sphincs.LeanSphincs
