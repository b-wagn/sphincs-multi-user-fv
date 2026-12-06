import Sphincs.Proof.Reduction.Hypertree
import Sphincs.Proof.Soundness.Scheme

/-!
# A key under a hash function that answers its nodes by labels

Let a hash function answer the input of every node of a key by the label of the node. Then the
algorithms of the key generation and of the signer return what the labels say: the value of a
chain, of a node, of a path is a half of a label, and these algorithms hash inputs of nodes only.

`Reads H I x v` says both: under `H` the computation `x` has the value `v` and hashes inputs of
`I` only.
-/

namespace Sphincs.LeanSphincs

/-! ## Values and hashed inputs -/

section Reads

variable {α β : Type}

/-- Under `H` the computation has the value `v` and hashes inputs of `I` only. -/
def Reads (H : HashFun) (I : Set Bytes) (x : Det α) (v : α) : Prop :=
  eval H x = v ∧ ∀ input ∈ log H x, input ∈ I

variable {H : HashFun} {I : Set Bytes}

theorem Reads.pure (a : α) : Reads H I (Pure.pure a) a :=
  ⟨eval_pure H a, fun input h => by simp at h⟩

theorem Reads.bind {x : Det α} {f : α → Det β} {a : α} {b : β} (hx : Reads H I x a)
    (hf : Reads H I (f a) b) : Reads H I (x >>= f) b := by
  refine ⟨by rw [eval_bind, hx.1, hf.1], fun input hinput => ?_⟩
  rw [log_bind, List.mem_append, hx.1] at hinput
  rcases hinput with h | h
  · exact hx.2 input h
  · exact hf.2 input h

theorem Reads.map {x : Det α} {a : α} (f : α → β) (hx : Reads H I x a) :
    Reads H I (f <$> x) (f a) :=
  ⟨by rw [eval_map, hx.1], fun input hinput => hx.2 input (by rwa [log_map] at hinput)⟩

theorem Reads.congr {x : Det α} {a b : α} (hx : Reads H I x a) (h : a = b) : Reads H I x b :=
  h ▸ hx

theorem Reads.mono {x : Det α} {a : α} {I' : Set Bytes} (hx : Reads H I x a) (h : I ⊆ I') :
    Reads H I' x a :=
  ⟨hx.1, fun input hinput => h (hx.2 input hinput)⟩

theorem Reads.hash {input : Bytes} (h : input ∈ I) : Reads H I (Hashing.hash input) (H input) :=
  ⟨eval_hash H input, fun x hx => by
    rw [log_hash, List.mem_singleton] at hx
    rw [hx]
    exact h⟩

theorem Reads.sequenceFin {size : ℕ} {f : Fin size → Det α} {v : Fin size → α}
    (h : ∀ i, Reads H I (f i) (v i)) : Reads H I (sequenceFin size f) v := by
  refine ⟨?_, fun input hinput => ?_⟩
  · rw [eval_sequenceFin]
    exact funext fun i => (h i).1
  · obtain ⟨i, hi⟩ := (mem_log_sequenceFin H size f input).mp hinput
    exact (h i).2 input hi

end Reads

/-! ## The values of the parts -/

/-- The value that a part stands for: a half of a label, or zero. -/
def Atom.value {Idx : Type} (lab : Idx → HashOutput) : Atom Idx → Digest
  | .half i h => halfAt h (lab i)
  | _ => 0

/-- A part that stands for a value: a half of a label, or 16 zero bytes. -/
def Atom.IsValue {Idx : Type} (atom : Atom Idx) : Prop :=
  (∃ i h, atom = .half i h) ∨ atom = .const (bytes 16 0)

theorem Atom.eval_of_isValue {Idx : Type} {atom : Atom Idx} (h : atom.IsValue) (seed : Seed)
    (lab : Idx → HashOutput) : atom.eval seed lab = bytes 16 (atom.value lab) := by
  rcases h with ⟨i, h, rfl⟩ | rfl <;> rfl

@[simp] theorem halfAt_zero (output : HashOutput) : halfAt 0 output = firstHalf output := rfl

@[simp] theorem halfAt_one (output : HashOutput) : halfAt 1 output = secondHalf output := rfl

@[simp] theorem Atom.value_half {Idx : Type} (lab : Idx → HashOutput) (i : Idx) (h : Fin 2) :
    (Atom.half i h).value lab = halfAt h (lab i) := rfl

theorem payOf_singleton {Idx : Type} (atom : Atom Idx) (seed : Seed) (lab : Idx → HashOutput) :
    payOf [atom] seed lab = atom.eval seed lab := by
  rw [payOf_cons, payOf_nil, List.append_nil]

theorem payOf_pair {Idx : Type} (a b : Atom Idx) (seed : Seed) (lab : Idx → HashOutput) :
    payOf [a, b] seed lab = a.eval seed lab ++ b.eval seed lab := by
  rw [payOf_cons, payOf_singleton]

variable {p : Params} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}

theorem isValue_noAtom : (noAtom p : Atom (Ix p S)).IsValue := Or.inr rfl

theorem isValue_chainAtom (key : KeyAt p) (i : Fin p.chains) (position : ℕ) :
    (chainAtom p key i position : Atom (Ix p S)).IsValue := by
  cases position <;> simp only [chainAtom] <;> split <;>
    first | exact Or.inl ⟨_, _, rfl⟩ | exact isValue_noAtom

theorem isValue_leafAtom (layer tree leaf : ℕ) :
    (leafAtom p layer tree leaf : Atom (Ix p S)).IsValue := by
  unfold leafAtom
  split <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact isValue_noAtom

theorem isValue_nodeAtom (layer tree height index : ℕ) :
    (nodeAtom p layer tree height index : Atom (Ix p S)).IsValue := by
  cases height with
  | zero => exact isValue_leafAtom layer tree index
  | succ z =>
    simp only [nodeAtom]
    split <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact isValue_noAtom

theorem isValue_surAtom (height : ℕ) : (surAtom p height : Atom (Ix p S)).IsValue := by
  unfold surAtom
  split <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact isValue_noAtom

theorem isValue_spineAtom (P : Digest) (s : ℕ) : (spineAtom p P s : Atom (Ix p S)).IsValue := by
  cases s with
  | zero => exact isValue_nodeAtom _ _ _ _
  | succ s =>
    simp only [spineAtom]
    split <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact isValue_noAtom

/-! ## A labelled key -/

/-- The input that a node of a key hashes. -/
def nodeInput (P : Digest) (seed : Seed) (lab : Ix p S → HashOutput) (i : Ix p S) : Bytes :=
  Hashing.tweakableInput P (ixAddr p S P i) (payOf (ixAtoms p S P i) seed lab)

/-- The inputs of the nodes of a key. -/
def nodeInputs (P : Digest) (seed : Seed) (lab : Ix p S → HashOutput) : Set Bytes :=
  Set.range (nodeInput P seed lab)

/-- `H` answers the input of every node of the key by its label. -/
def KeyLabelled (H : HashFun) (P : Digest) (seed : Seed) (lab : Ix p S → HashOutput) : Prop :=
  ∀ i, H (nodeInput P seed lab i) = lab i

variable {H : HashFun} {P : Digest} {seed : Seed} {lab : Ix p S → HashOutput}

/-- The tweakable hash of the payload of a node under its address is the first half of its
label. -/
theorem reads_node (hH : KeyLabelled H P seed lab) (i : Ix p S) {a : Address} {payload : Bytes}
    (ha : ixAddr p S P i = a) (hpay : payOf (ixAtoms p S P i) seed lab = payload) :
    Reads H (nodeInputs P seed lab) (Hashing.tweakable P a payload) (firstHalf (lab i)) := by
  subst ha hpay
  unfold Hashing.tweakable
  refine Reads.bind (Reads.hash ⟨i, rfl⟩) ?_
  have h := hH i
  unfold nodeInput at h
  rw [h]
  exact Reads.pure _

/-- The derivation of a node whose payload is the seed is its label. -/
theorem reads_derive (hH : KeyLabelled H P seed lab) (i : Ix p S) {a : Address}
    (ha : ixAddr p S P i = a) (hpay : ixAtoms p S P i = [.seed]) :
    Reads H (nodeInputs P seed lab) (Hashing.derive P seed a) (lab i) := by
  subst ha
  have hin : nodeInput P seed lab i = Hashing.tweakableInput P (ixAddr p S P i) (bytes 32 seed) := by
    unfold nodeInput
    rw [hpay, payOf_singleton]
    rfl
  unfold Hashing.derive
  have h := hH i
  rw [hin] at h
  rw [← h]
  exact Reads.hash ⟨i, hin⟩

/-! ## WOTS+C keys -/

/-- The starts of the chains of a key. -/
theorem reads_secrets (hH : KeyLabelled H P seed lab) (key : KeyAt p) :
    Reads H (nodeInputs P seed lab)
      (WotsC.secrets p P seed key.layer.val key.tree.val key.leaf.val)
      (fun i => (chainAtom p key i 0).value lab) := by
  unfold WotsC.secrets
  refine Reads.bind (Reads.sequenceFin (v := fun t => lab (.inl (.wprf key t)))
    fun t => reads_derive hH (.inl (.wprf key t)) rfl rfl) ?_
  refine (Reads.pure _).congr (funext fun i => ?_)
  simp only [chainAtom]
  split
  · simp only [Atom.value_half, half, halfAt]
    split <;> simp
  · rfl

/-- A walk along a chain of a key, from the value at a position. -/
theorem reads_chain (hH : KeyLabelled H P seed lab) (key : KeyAt p) (i : Fin p.chains) :
    ∀ (steps start : ℕ), start + steps ≤ p.chainLength - 1 →
      Reads H (nodeInputs P seed lab)
        (WotsC.chain P
          { WotsC.address key.layer.val key.tree.val key.leaf.val .wotsHash with
            chainOrHeight := i.val } start steps ((chainAtom p key i start).value lab))
        ((chainAtom p key i (start + steps)).value lab)
  | 0, start, _ => by
    rw [WotsC.chain]
    exact Reads.pure _
  | steps + 1, start, h => by
    rw [WotsC.chain]
    have hlt : start < p.chainLength - 1 := by omega
    refine Reads.bind (reads_node hH (.inl (.step key i ⟨start, hlt⟩)) rfl ?_) ?_
    · change payOf [chainAtom p key i start] seed lab = _
      rw [payOf_singleton, Atom.eval_of_isValue (isValue_chainAtom key i start)]
    · have hval : firstHalf (lab (.inl (.step key i ⟨start, hlt⟩))) =
          (chainAtom p key i (start + 1)).value lab := by
        simp only [chainAtom, dif_pos hlt, Atom.value_half, halfAt_zero]
      rw [hval]
      have := reads_chain hH key i steps (start + 1) (by omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 steps] at this

/-- The leaf of a key. -/
theorem reads_publicKey (hH : KeyLabelled H P seed lab) (key : KeyAt p) :
    Reads H (nodeInputs P seed lab)
      (WotsC.publicKey p P seed key.layer.val key.tree.val key.leaf.val)
      (firstHalf (lab (.inl (.wpk key)))) := by
  unfold WotsC.publicKey
  refine Reads.bind (reads_secrets hH key) ?_
  refine Reads.bind (Reads.sequenceFin
    (v := fun i => (chainAtom p key i (p.chainLength - 1)).value lab) fun i => ?_) ?_
  · have := reads_chain hH key i (p.chainLength - 1) 0 (by omega)
    rwa [Nat.zero_add] at this
  · unfold WotsC.leafHash
    refine reads_node hH (.inl (.wpk key)) rfl ?_
    change payOf (List.ofFn fun i : Fin p.chains => chainAtom p key i (p.chainLength - 1))
      seed lab = _
    unfold payOf
    rw [List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    exact Atom.eval_of_isValue (isValue_chainAtom key i _) seed lab

/-- The leaf of a key, by its numbers. -/
theorem reads_leaf (hH : KeyLabelled H P seed lab) {layer tree leaf : ℕ}
    (h : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧ leaf < 2 ^ p.layerHeight layer) :
    Reads H (nodeInputs P seed lab) (WotsC.publicKey p P seed layer tree leaf)
      ((leafAtom p layer tree leaf).value lab) := by
  have := reads_publicKey hH (⟨⟨layer, h.1⟩, ⟨tree, h.2.1⟩, ⟨leaf, h.2.2⟩⟩ : KeyAt p)
  rw [leafAtom, dif_pos h]
  exact this

/-! ## Trees -/

/-- A node of a tree, up to the height that the key hashes at the addresses of the tree. -/
theorem reads_nodeAtom (hp : p.Valid) (hH : KeyLabelled H P seed lab) {layer tree : ℕ}
    (hlayer : layer < p.layers) (htree : tree < 2 ^ p.treeBits layer) :
    ∀ (height index : ℕ), height ≤ p.nodeHeight layer →
      index < 2 ^ (p.layerHeight layer - height) →
      Reads H (nodeInputs P seed lab) (Merkle.node p P seed layer tree height index)
        ((nodeAtom p layer tree height index).value lab)
  | 0, index, _, hindex => by
    rw [Merkle.node]
    exact reads_leaf hH ⟨hlayer, htree, hindex⟩
  | z + 1, index, hz, hindex => by
    rw [Merkle.node]
    have hle := hp.nodeHeight_le layer
    have h2 : 2 * index + 1 < 2 ^ (p.layerHeight layer - z) := by
      have : p.layerHeight layer - z = (p.layerHeight layer - (z + 1)) + 1 := by omega
      rw [this, pow_succ]
      omega
    refine Reads.bind (reads_nodeAtom hp hH hlayer htree z (2 * index) (by omega) (by omega)) ?_
    refine Reads.bind (reads_nodeAtom hp hH hlayer htree z (2 * index + 1) (by omega) h2) ?_
    have hlive : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧ z < p.nodeHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) := ⟨hlayer, htree, by omega, hindex⟩
    have := reads_node hH
      (.inl (.node ⟨layer, hlayer⟩ ⟨tree, htree⟩ ⟨z, hlive.2.2.1⟩ ⟨index, hindex⟩)) rfl
      (payload := Merkle.pair ((nodeAtom p layer tree z (2 * index)).value lab)
        ((nodeAtom p layer tree z (2 * index + 1)).value lab)) (by
        change payOf [nodeAtom p layer tree z (2 * index),
          nodeAtom p layer tree z (2 * index + 1)] seed lab = _
        rw [payOf_pair, Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
          Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _)]
        rfl)
    rw [nodeAtom, dif_pos hlive]
    exact this

/-- A surrogate. -/
theorem reads_surrogate (hH : KeyLabelled H P seed lab) {height : ℕ}
    (h : height < p.topHeight + 1) :
    Reads H (nodeInputs P seed lab) (Merkle.surrogate P seed height)
      ((surAtom p height).value lab) := by
  unfold Merkle.surrogate
  refine Reads.bind (reads_derive hH (.inl (.sur ⟨height, h⟩)) rfl rfl) ?_
  rw [surAtom, dif_pos h]
  exact Reads.pure _

theorem keptPosition_lt_pow (hp : p.Valid) (P : Digest) :
    Merkle.keptPosition p P < 2 ^ (p.topHeight - p.keptTopHeight) := by
  rw [hp.top_sub_kept]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem layerHeight_top {j : ℕ} (hj : j + 1 = p.layers) : p.layerHeight j = p.topHeight :=
  if_pos hj

theorem layerHeight_lower {j : ℕ} (hj : j + 1 ≠ p.layers) : p.layerHeight j = p.lowerHeight :=
  if_neg hj

/-- The tree of the top layer has the number zero. -/
theorem treeBits_top (hp : p.Valid) {j : ℕ} (hj : j + 1 = p.layers) : p.treeBits j = 0 := by
  unfold Params.treeBits
  rw [hp.top_heights hj, Nat.sub_self]

/-- The spine above the kept subtree. -/
theorem reads_spine (hp : p.Valid) (hH : KeyLabelled H P seed lab) :
    ∀ s : ℕ, s ≤ p.topHeight - p.keptTopHeight →
      Reads H (nodeInputs P seed lab) (Merkle.spine p P seed s) ((spineAtom p P s).value lab)
  | 0, _ => by
    have hlayers := hp.layers_pos
    have htop : p.layers - 1 + 1 = p.layers := by omega
    rw [Merkle.spine]
    refine reads_nodeAtom hp hH (by omega) (by rw [treeBits_top hp htop]; norm_num)
      p.keptTopHeight (Merkle.keptPosition p P) (by rw [Params.nodeHeight_top htop]) ?_
    rw [layerHeight_top htop]
    exact keptPosition_lt_pow hp P
  | s + 1, hs => by
    rw [Merkle.spine]
    have hkept := hp.keptTopHeight_le
    have hlt : s < p.topHeight - p.keptTopHeight := by omega
    refine Reads.bind (reads_spine hp hH s (by omega)) ?_
    refine Reads.bind (reads_surrogate hH (height := p.keptTopHeight + s) (by omega)) ?_
    have hnode := fun payload hpay =>
      reads_node hH (.inl (.spine ⟨s, hlt⟩)) (payload := payload) rfl hpay
    have hval : (spineAtom p P (s + 1) : Atom (Ix p S)).value lab =
        firstHalf (lab (.inl (.spine ⟨s, hlt⟩))) := by
      simp only [spineAtom, dif_pos hlt, Atom.value_half, halfAt_zero]
    rw [hval]
    by_cases hbit : Merkle.keptPosition p P / 2 ^ s % 2 = 0
    · simp only [if_pos hbit]
      refine hnode _ ?_
      change payOf (HNode.atoms p P (.spine ⟨s, hlt⟩)) seed lab = _
      simp only [HNode.atoms, if_pos hbit]
      rw [payOf_pair, Atom.eval_of_isValue (isValue_spineAtom _ _),
        Atom.eval_of_isValue (isValue_surAtom _)]
      rfl
    · simp only [if_neg hbit]
      refine hnode _ ?_
      change payOf (HNode.atoms p P (.spine ⟨s, hlt⟩)) seed lab = _
      simp only [HNode.atoms, if_neg hbit]
      rw [payOf_pair, Atom.eval_of_isValue (isValue_spineAtom _ _),
        Atom.eval_of_isValue (isValue_surAtom _)]
      rfl

/-- The root of the key. -/
theorem reads_topRoot (hp : p.Valid) (hH : KeyLabelled H P seed lab) :
    Reads H (nodeInputs P seed lab) (Merkle.topRoot p P seed)
      ((spineAtom p P (p.topHeight - p.keptTopHeight)).value lab) :=
  reads_spine hp hH _ le_rfl

/-- The root of a tree below the top layer. -/
theorem reads_lowerRoot (hp : p.Valid) (hH : KeyLabelled H P seed lab) {layer tree : ℕ}
    (hlayer : layer + 1 < p.layers) (htree : tree < 2 ^ p.treeBits layer) :
    Reads H (nodeInputs P seed lab) (Merkle.lowerRoot p P seed layer tree)
      ((nodeAtom p layer tree (p.layerHeight layer) 0).value lab) := by
  unfold Merkle.lowerRoot
  refine reads_nodeAtom hp hH (by omega) htree _ 0 ?_ ?_
  · rw [Params.nodeHeight_lower (by omega)]
  · rw [Nat.sub_self]
    norm_num

/-- The part of a path at a height: the sibling inside the kept subtree, the surrogate above
it. -/
def pathAtom (layer tree leaf z : ℕ) : Atom (Ix p S) :=
  if layer + 1 = p.layers ∧ p.keptTopHeight ≤ z then surAtom p z
  else nodeAtom p layer tree z (Nat.xor (leaf / 2 ^ z) 1)

theorem isValue_pathAtom (layer tree leaf z : ℕ) :
    (pathAtom layer tree leaf z : Atom (Ix p S)).IsValue := by
  unfold pathAtom
  split
  · exact isValue_surAtom _
  · exact isValue_nodeAtom _ _ _ _

/-- The path of a leaf. -/
theorem reads_path (hp : p.Valid) (hH : KeyLabelled H P seed lab) {layer tree leaf : ℕ}
    (hlayer : layer < p.layers) (htree : tree < 2 ^ p.treeBits layer)
    (hleaf : leaf < 2 ^ p.layerHeight layer) :
    Reads H (nodeInputs P seed lab) (Merkle.path p P seed layer tree leaf)
      (fun z => (pathAtom layer tree leaf z.val : Atom (Ix p S)).value lab) := by
  unfold Merkle.path
  refine Reads.sequenceFin fun z => ?_
  have hz := z.isLt
  unfold pathAtom
  by_cases htop : layer + 1 = p.layers ∧ p.keptTopHeight ≤ z.val
  · rw [if_pos htop, if_pos htop]
    refine reads_surrogate hH ?_
    have hz' : z.val < p.topHeight := lt_of_lt_of_eq hz (layerHeight_top htop.1)
    omega
  · rw [if_neg htop, if_neg htop]
    refine reads_nodeAtom hp hH hlayer htree z.val _ ?_ ?_
    · by_cases hl : layer + 1 = p.layers
      · rw [Params.nodeHeight_top hl]
        have := fun h => htop ⟨hl, h⟩
        omega
      · rw [Params.nodeHeight_lower hl]
        omega
    · have hdiv : leaf / 2 ^ z.val < 2 ^ (p.layerHeight layer - z.val) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
        have : p.layerHeight layer - z.val + z.val = p.layerHeight layer := by omega
        rwa [this]
      exact Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))

/-! ## Signatures of WOTS+C keys -/

/-- The digits of the encoding of the message of a key with a counter, if they sum to `T`. -/
def encDigits (lab : Ix p S → HashOutput) (key : KeyAt p) (counter : Counter) :
    Option (Fin p.chains → ℕ) :=
  if ∑ i, WotsC.digits p (firstHalf (lab (.inl (.enc key counter)))) i = p.targetSum then
    some (WotsC.digits p (firstHalf (lab (.inl (.enc key counter)))))
  else none

theorem lt_of_encDigits {key : KeyAt p} {counter : Counter} {digit : Fin p.chains → ℕ}
    (h : encDigits lab key counter = some digit) (i : Fin p.chains) :
    digit i < p.chainLength := by
  unfold encDigits at h
  split at h
  · rw [← Option.some.inj h]
    exact WotsC.digits_lt p _ i
  · exact absurd h (by simp)

/-- The encoding of the message of a key. -/
theorem reads_encode (hH : KeyLabelled H P seed lab) (key : KeyAt p) (counter : Counter) :
    Reads H (nodeInputs P seed lab)
      (WotsC.encode p P key.layer.val key.tree.val key.leaf.val
        (payOf (messageAtoms p key) seed lab) counter)
      (encDigits lab key counter) := by
  unfold WotsC.encode
  refine Reads.bind (reads_node hH (.inl (.enc key counter)) rfl ?_) (Reads.pure _)
  change payOf (messageAtoms p key ++ [.const (bytesBE 4 counter.toNat)]) seed lab = _
  rw [payOf_append, payOf_singleton]
  rfl

/-- The first counter from `counter` on, among `attempts`, with a valid encoding, and its
digits. -/
def encSearch (valid : Counter → Option (Fin p.chains → ℕ)) :
    ℕ → ℕ → Option (Counter × (Fin p.chains → ℕ))
  | 0, _ => none
  | attempts + 1, counter =>
    match valid (BitVec.ofNat 32 counter) with
    | some digit => some (BitVec.ofNat 32 counter, digit)
    | none => encSearch valid attempts (counter + 1)

/-- The search of the counter and the values of the chains at its digits. -/
theorem reads_signFrom (hH : KeyLabelled H P seed lab) (key : KeyAt p) :
    ∀ attempts counter : ℕ,
      Reads H (nodeInputs P seed lab)
        (WotsC.signFrom p P seed key.layer.val key.tree.val key.leaf.val
          (payOf (messageAtoms p key) seed lab) attempts counter)
        ((encSearch (encDigits lab key) attempts counter).map fun cd =>
          (cd.1, fun i => (chainAtom p key i (cd.2 i)).value lab))
  | 0, _ => by
    rw [WotsC.signFrom]
    exact Reads.pure _
  | attempts + 1, counter => by
    rw [WotsC.signFrom]
    refine Reads.bind (reads_encode hH key _) ?_
    rw [encSearch]
    cases hd : encDigits lab key (BitVec.ofNat 32 counter) with
    | none => exact reads_signFrom hH key attempts (counter + 1)
    | some digit =>
      refine Reads.bind (reads_secrets hH key) ?_
      refine Reads.bind (Reads.sequenceFin
        (v := fun i => (chainAtom p key i (digit i)).value lab) fun i => ?_) (Reads.pure _)
      have hlt := lt_of_encDigits hd i
      have := reads_chain hH key i (digit i) 0 (by omega)
      rwa [Nat.zero_add] at this

/-! ## The few-time signature -/

/-- The few-time signature `F` under a hash function that answers the nodes of a shape by
labels: the key of an instance and its openings are made of halves of labels. -/
structure Shape.Describes {trees leaves : ℕ} (S : Shape trees leaves) (F : FewTime) where
  /-- The opening of a selection in an instance. -/
  opening : (S.Idx → HashOutput) → Fin trees → Fin leaves → F.Selection → F.Opening
  /-- The halves that an opening is made of. -/
  opened : Fin trees → Fin leaves → F.Selection → List (S.Idx × Fin 2)
  opening_congr : ∀ lab lab' tree leaf selected,
    (∀ jh ∈ opened tree leaf selected, halfAt jh.2 (lab jh.1) = halfAt jh.2 (lab' jh.1)) →
    opening lab tree leaf selected = opening lab' tree leaf selected
  reads_publicKey : ∀ (H : HashFun) (P : Digest) (seed : Seed) (lab : S.Idx → HashOutput),
    (∀ i, H (Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab)) = lab i) →
    ∀ tree leaf,
      Reads H (Set.range fun i => Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab))
        (F.publicKey P seed tree.val leaf.val)
        (payOf ((S.keyHalves tree leaf).map fun jh => Atom.half jh.1 jh.2) seed lab)
  reads_sign : ∀ (H : HashFun) (P : Digest) (seed : Seed) (lab : S.Idx → HashOutput),
    (∀ i, H (Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab)) = lab i) →
    ∀ tree leaf selected,
      Reads H (Set.range fun i => Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab))
        (F.sign P seed tree.val leaf.val selected) (opening lab tree leaf selected)

variable {F : FewTime}

theorem nodeInput_inr (P : Digest) (seed : Seed) (lab : Ix p S → HashOutput) (i : S.Idx) :
    nodeInput P seed lab (.inr i) =
      Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed (lab ∘ Sum.inr)) := by
  unfold nodeInput
  change Hashing.tweakableInput P (S.addr i) (payOf ((S.atoms i).map (Atom.map Sum.inr)) seed lab) = _
  rw [payOf_map]

/-- The labels of the instances of a labelled key. -/
theorem KeyLabelled.inr (hH : KeyLabelled H P seed lab) (i : S.Idx) :
    H (Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed (lab ∘ Sum.inr))) =
      (lab ∘ Sum.inr) i := by
  rw [← nodeInput_inr]
  exact hH (.inr i)

theorem range_inr_subset (P : Digest) (seed : Seed) (lab : Ix p S → HashOutput) :
    (Set.range fun i => Hashing.tweakableInput P (S.addr i)
      (payOf (S.atoms i) seed (lab ∘ Sum.inr))) ⊆ nodeInputs P seed lab := by
  rintro x ⟨i, rfl⟩
  exact ⟨.inr i, nodeInput_inr P seed lab i⟩

/-! ## The layers of a signature -/

theorem treeAt_lt {index : ℕ} (hindex : index < 2 ^ p.totalHeight) (j : ℕ) :
    treeAt p index j < 2 ^ p.treeBits j := by
  unfold treeAt Params.treeBits
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
  exact hindex.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The WOTS+C key of a layer on the path of an index. -/
def keyOn (index : ℕ) (hindex : index < 2 ^ p.totalHeight) (j : Fin p.layers) : KeyAt p :=
  ⟨j, ⟨treeAt p index j.val, treeAt_lt hindex j.val⟩, ⟨leafAt p index j.val, leafAt_lt p index j.val⟩⟩

/-- What the key of a layer signs. -/
theorem reads_layerMessage (hp : p.Valid) (hF : S.Describes F) (hH : KeyLabelled H P seed lab)
    (sk : SecretKey) (hP : sk.publicKey.parameter = P) (hseed : sk.seed = seed) {index : ℕ}
    (hindex : index < 2 ^ p.totalHeight) (j : Fin p.layers) :
    Reads H (nodeInputs P seed lab) (layerMessage p F sk index j.val)
      (payOf (messageAtoms p (keyOn index hindex j)) seed lab) := by
  subst hP hseed
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    have h0 : (keyOn index hindex ⟨0, hj⟩).layer.val = 0 := rfl
    have hatoms : (messageAtoms p (keyOn index hindex ⟨0, hj⟩) : List (Atom (Ix p S))) =
        ((S.keyHalves ⟨treeAt p index 0, treeAt_lt hindex 0⟩
          ⟨leafAt p index 0, leafAt_lt p index 0⟩).map fun jh => Atom.half jh.1 jh.2).map
            (Atom.map Sum.inr) := by
      rw [messageAtoms, dif_pos h0, List.map_map]
      rfl
    rw [hatoms, payOf_map]
    exact (hF.reads_publicKey H _ _ _ hH.inr ⟨treeAt p index 0, treeAt_lt hindex 0⟩
      ⟨leafAt p index 0, leafAt_lt p index 0⟩).mono (range_inr_subset _ _ _)
  | succ j =>
    have hne : (keyOn index hindex ⟨j + 1, hj⟩).layer.val ≠ 0 := Nat.succ_ne_zero j
    have hatoms : (messageAtoms p (keyOn index hindex ⟨j + 1, hj⟩) : List (Atom (Ix p S))) =
        [nodeAtom p j (treeAt p index j) (p.layerHeight j) 0] := by
      rw [messageAtoms, dif_neg hne]
      change [nodeAtom p (j + 1 - 1)
        (2 ^ p.layerHeight (j + 1) * treeAt p index (j + 1) + leafAt p index (j + 1))
        (p.layerHeight (j + 1 - 1)) 0] = _
      rw [Nat.add_sub_cancel, ← treeAt_eq_split p index j (by omega)]
    rw [hatoms, payOf_singleton, Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _)]
    unfold layerMessage
    exact Reads.bind (reads_lowerRoot hp hH (by omega) (treeAt_lt hindex j)) (Reads.pure _)

/-- The signature of a layer on the path of an index, from the labels. -/
def layerSignature (lab : Ix p S → HashOutput) (index : ℕ) (hindex : index < 2 ^ p.totalHeight)
    (j : Fin p.layers) : Option (LayerSignature p j) :=
  (encSearch (encDigits lab (keyOn index hindex j)) WotsC.counterLimit 0).map fun cd =>
    { counter := cd.1
      chainValues := fun i => (chainAtom p (keyOn index hindex j) i (cd.2 i)).value lab
      path := fun z =>
        (pathAtom j.val (treeAt p index j.val) (leafAt p index j.val) z.val :
          Atom (Ix p S)).value lab }

/-- The signature of a layer. -/
theorem reads_signLayer (hp : p.Valid) (hF : S.Describes F) (hH : KeyLabelled H P seed lab)
    (sk : SecretKey) (hP : sk.publicKey.parameter = P) (hseed : sk.seed = seed) {index : ℕ}
    (hindex : index < 2 ^ p.totalHeight) (j : Fin p.layers) :
    Reads H (nodeInputs P seed lab) (signLayer p F sk index j)
      (layerSignature lab index hindex j) := by
  unfold signLayer
  refine Reads.bind (reads_layerMessage hp hF hH sk hP hseed hindex j) ?_
  subst hP hseed
  unfold WotsC.sign
  refine Reads.bind (reads_signFrom hH (keyOn index hindex j) WotsC.counterLimit 0) ?_
  unfold layerSignature
  cases encSearch (encDigits lab (keyOn index hindex j)) WotsC.counterLimit 0 with
  | none => exact Reads.pure _
  | some cd =>
    exact Reads.bind (reads_path hp hH j.isLt (treeAt_lt hindex j.val) (leafAt_lt p index j.val))
      (Reads.pure _)

end Sphincs.LeanSphincs
