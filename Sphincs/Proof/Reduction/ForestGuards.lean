import Sphincs.Proof.Reduction.ForestLabels

/-!
# The forest in the reduction

The forest is described by its shape. An opened selection makes public every chain of the
children that it opens, from the position at which it opens it on, and the leaves, the nodes
and the key of its instance. A chain below every opened position, and the chains of a child
that no opened selection opens, stay hidden.
-/

namespace Sphincs.LeanSphincs.Forest

variable {T trees leaves : ℕ}

/-! ## The description -/

/-- The parts that the opening of a subtree is made of. -/
def subtreeAtoms (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2)
    (e : Fin 8) (word : Codeword) : List (Atom (Fin trees × Fin leaves × Node T)) :=
  (List.ofFn fun i : Fin 6 => chainAtom tree leaf c s j e i (4 - (word i).val)) ++
    List.ofFn fun z : Fin 3 => subAtom tree leaf c s j z.val (Nat.xor (e.val / 2 ^ z.val) 1)

/-- The parts that the opening of a tree is made of. -/
def treeAtoms (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (mark : Mark) :
    List (Atom (Fin trees × Fin leaves × Node T)) :=
  ((List.finRange 2).flatMap fun j =>
      subtreeAtoms tree leaf c mark.superChild j (mark.child j) (lut (mark.word j))) ++
    List.ofFn fun z : Fin 4 =>
      topAtom tree leaf c z.val (Nat.xor (mark.superChild.val / 2 ^ z.val) 1)

/-- The parts that a signature is made of. -/
def openedAtoms (tree : Fin trees) (leaf : Fin leaves) (selected : Fin T → Mark) :
    List (Atom (Fin trees × Fin leaves × Node T)) :=
  (List.finRange T).flatMap fun c => treeAtoms tree leaf c (selected c)

theorem treeOpening_congr {lab lab' : Fin trees × Fin leaves × Node T → HashOutput}
    (tree : Fin trees) (leaf : Fin leaves) (c : Fin T) (mark : Mark)
    (h : ∀ atom ∈ treeAtoms tree leaf c mark, atom.value lab = atom.value lab') :
    treeOpening lab tree leaf c mark = treeOpening lab' tree leaf c mark := by
  have hsub : ∀ j : Fin 2,
      subtreeOpening lab tree leaf c mark.superChild j (mark.child j) (lut (mark.word j)) =
        subtreeOpening lab' tree leaf c mark.superChild j (mark.child j)
          (lut (mark.word j)) := by
    intro j
    have hin : ∀ atom ∈ subtreeAtoms tree leaf c mark.superChild j (mark.child j)
        (lut (mark.word j)), atom.value lab = atom.value lab' := fun atom hatom =>
      h atom (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hatom⟩))
    exact congrArg₂ SubtreeOpening.mk
      (funext fun i => hin _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      (funext fun z => hin _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨z, rfl⟩)))
  exact congrArg₂ TreeOpening.mk (funext hsub)
    (funext fun z => h _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨z, rfl⟩)))

/-- **The forest is described by its shape.** -/
def describes (hv : Valid T) (hT : T ≠ 1) (htrees : trees ≤ 2 ^ 96) (hleaves : leaves ≤ 2 ^ 32) :
    (shape (T := T) hv hT htrees hleaves).Describes (forest T) where
  opening := fun lab tree leaf selected c => treeOpening lab tree leaf c (selected c)
  opened := fun tree leaf selected => atomReads (openedAtoms tree leaf selected)
  opening_congr := fun _ _ tree leaf selected h => funext fun c =>
    treeOpening_congr tree leaf c (selected c) fun atom hatom =>
      Atom.value_congr fun i hf hi => h (i, hf) (mem_atomReads.mpr (by
        subst hi
        exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hatom⟩))
  reads_publicKey := fun _ _ _ _ hH tree leaf =>
    reads_key (hv := hv) (hT := hT) (htrees := htrees) (hleaves := hleaves) hH tree leaf
  reads_sign := fun _ _ _ _ hH tree leaf selected =>
    reads_sign (hv := hv) (hT := hT) (htrees := htrees) (hleaves := hleaves) hH tree leaf selected

/-! ## What opened selections make public -/

/-- An opened selection opens chain `i` of a child at position `p` or below. -/
def Reveals (O : Fin trees → Fin leaves → (Fin T → Mark) → Prop) (tree : Fin trees)
    (leaf : Fin leaves) (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) (p : ℕ) :
    Prop :=
  ∃ sel, O tree leaf sel ∧ (sel c).superChild = s ∧ (sel c).child j = e ∧
    4 - (lut ((sel c).word j) i).val ≤ p

/-- The halves that opened selections make public: the values of a chain of an opened child from
its opened position on, and every leaf, every node and the key of an instance in which a
selection was opened. -/
def Public (O : Fin trees → Fin leaves → (Fin T → Mark) → Prop)
    (x : Fin trees × Fin leaves × Node T) (h : Fin 2) : Prop :=
  match x.2.2 with
  | .prf c s j e t =>
    Reveals O x.1 x.2.1 c s j e ⟨2 * t.val + h.val, by have := t.isLt; have := h.isLt; omega⟩ 0
  | .step c s j e i position => Reveals O x.1 x.2.1 c s j e i (position.val + 1)
  | _ => ∃ sel, O x.1 x.2.1 sel

variable (O : Fin trees → Fin leaves → (Fin T → Mark) → Prop) (tree : Fin trees)
  (leaf : Fin leaves)

/-- The value of a chain at a position is public exactly if an opened selection opens the chain
at this position or below. -/
theorem chainAtom_pub_iff (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) {p : ℕ}
    (hp : p ≤ 4) :
    (chainAtom tree leaf c s j e i p).Pub (Public O) ↔ Reveals O tree leaf c s j e i p := by
  cases p with
  | zero =>
    have hi : (⟨2 * (i.val / 2) + i.val % 2, by have := i.isLt; omega⟩ : Fin 6) = i :=
      Fin.ext (by simp only; omega)
    change Reveals O tree leaf c s j e ⟨2 * (i.val / 2) + i.val % 2, _⟩ 0 ↔ _
    rw [hi]
  | succ q =>
    have hq : q < 4 := by omega
    simp only [chainAtom, dif_pos hq, Atom.Pub, Public]

theorem subAtom_pub_iff (c : Fin T) (s : Fin 16) (j : Fin 2) {z n : ℕ} (hz : z ≤ 2)
    (hn : n < 2 ^ (3 - z)) :
    (subAtom tree leaf c s j z n).Pub (Public O) ↔ ∃ sel, O tree leaf sel := by
  cases z with
  | zero =>
    have h : n < 8 := hn
    simp only [subAtom, dif_pos h, Atom.Pub, Public]
  | succ z =>
    have h : z < 2 ∧ n < 2 ^ (3 - (z + 1)) := ⟨by omega, hn⟩
    simp only [subAtom, dif_pos h, Atom.Pub, Public]

theorem topAtom_pub_iff (c : Fin T) {z n : ℕ} (hz : z ≤ 3) (hn : n < 2 ^ (4 - z)) :
    (topAtom tree leaf c z n).Pub (Public O) ↔ ∃ sel, O tree leaf sel := by
  cases z with
  | zero =>
    have h : n < 16 := hn
    simp only [topAtom, dif_pos h, Atom.Pub, Public]
  | succ z =>
    have h : z < 3 ∧ n < 2 ^ (4 - (z + 1)) := ⟨by omega, hn⟩
    simp only [topAtom, dif_pos h, Atom.Pub, Public]

/-! ## Soundness, about the nodes -/

section Sound

variable {hv : Valid T} {hT : T ≠ 1} {htrees : trees ≤ 2 ^ 96} {hleaves : leaves ≤ 2 ^ 32}
  {H : HashFun} {P : Digest} {seed : Seed} {lab : Fin trees × Fin leaves × Node T → HashOutput}
  {O tree leaf}

/-- The value of a chain is a half of a label. -/
theorem chainValue_eq (hL : (shape hv hT htrees hleaves).Labelled H P seed lab) (c : Fin T)
    (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) {position : ℕ} (hp : position ≤ 4) :
    chainValue H P seed tree.val leaf.val c.val s.val j.val e.val i position =
      (chainAtom tree leaf c s j e i position).value lab := by
  unfold chainValue
  rw [(reads_secrets hL tree leaf c s j e).1]
  have := (reads_chain hL tree leaf c s j e i position 0 (by omega)).1
  rwa [Nat.zero_add] at this

theorem payOf_leaf (hL : (shape hv hT htrees hleaves).Labelled H P seed lab) (c : Fin T)
    (s : Fin 16) (j : Fin 2) (e : Fin 8) :
    payOf (Node.atoms tree leaf (Node.leaf c s j e)) seed lab =
      (List.ofFn fun i => bytes 16
        (chainValue H P seed tree.val leaf.val c.val s.val j.val e.val i 4)).flatten := by
  change payOf (List.ofFn fun i : Fin 6 => chainAtom tree leaf c s j e i 4) seed lab = _
  unfold payOf
  rw [List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [chainValue_eq hL c s j e i le_rfl]
  exact Atom.eval_of_isValue (isValue_chainAtom tree leaf c s j e i 4) seed lab

theorem payOf_step (hL : (shape hv hT htrees hleaves).Labelled H P seed lab) (c : Fin T)
    (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) (position : Fin 4) :
    payOf (Node.atoms tree leaf (Node.step c s j e i position)) seed lab =
      bytes 16 (chainValue H P seed tree.val leaf.val c.val s.val j.val e.val i position.val) := by
  change payOf [chainAtom tree leaf c s j e i position.val] seed lab = _
  rw [payOf_singleton, chainValue_eq hL c s j e i (by have := position.isLt; omega)]
  exact Atom.eval_of_isValue (isValue_chainAtom tree leaf c s j e i position.val) seed lab

/-- What the key of an instance hashes is the input of a node. -/
theorem hashed_node (hL : (shape hv hT htrees hleaves).Labelled H P seed lab)
    {address : Address} {honest : Bytes}
    (hhashed : Hashed H T P seed tree.val leaf.val address honest) :
    ∃ x : Fin trees × Fin leaves × Node T, x.2.2.addr x.1.val x.2.1.val = address ∧
      payOf (Node.atoms x.1 x.2.1 x.2.2) seed lab = honest := by
  cases hhashed with
  | step c s j e i position hc hs hj he hposition =>
    exact ⟨(tree, leaf, .step ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ ⟨e, he⟩ i ⟨position, hposition⟩), rfl,
      payOf_step hL ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ ⟨e, he⟩ i ⟨position, hposition⟩⟩
  | leaf c s j e hc hs hj he =>
    exact ⟨(tree, leaf, .leaf ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ ⟨e, he⟩), rfl,
      payOf_leaf hL ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ ⟨e, he⟩⟩
  | inner c s j z n hc hs hj hz hn =>
    refine ⟨(tree, leaf, .inner ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ ⟨z, hz⟩ ⟨n, hn⟩), rfl, ?_⟩
    have hsub : 3 - z = 3 - (z + 1) + 1 := by omega
    have h0 : 2 * n < 2 ^ (3 - z) := by
      rw [hsub, pow_succ]
      omega
    have h1 : 2 * n + 1 < 2 ^ (3 - z) := by
      rw [hsub, pow_succ]
      omega
    rw [(reads_subtreeNode hL tree leaf ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ z (2 * n) (by omega) h0).1,
      (reads_subtreeNode hL tree leaf ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ z (2 * n + 1) (by omega) h1).1]
    change payOf [subAtom tree leaf ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ z (2 * n),
      subAtom tree leaf ⟨c, hc⟩ ⟨s, hs⟩ ⟨j, hj⟩ z (2 * n + 1)] seed lab = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_subAtom _ _ _ _ _ _ _),
      Atom.eval_of_isValue (isValue_subAtom _ _ _ _ _ _ _)]
  | super c s hc hs =>
    refine ⟨(tree, leaf, .super ⟨c, hc⟩ ⟨s, hs⟩), rfl, ?_⟩
    have hn := fun (j : Fin 2) (n : ℕ) (hn : n < 2 ^ (3 - 2)) =>
      (reads_subtreeNode hL tree leaf ⟨c, hc⟩ ⟨s, hs⟩ j 2 n le_rfl hn).1
    unfold superChildPayload
    simp only [hn _ 0 (by norm_num), hn _ 1 (by norm_num)]
    change payOf [subAtom tree leaf ⟨c, hc⟩ ⟨s, hs⟩ 0 2 0, subAtom tree leaf ⟨c, hc⟩ ⟨s, hs⟩ 0 2 1,
      subAtom tree leaf ⟨c, hc⟩ ⟨s, hs⟩ 1 2 0, subAtom tree leaf ⟨c, hc⟩ ⟨s, hs⟩ 1 2 1] seed lab = _
    rw [payOf_cons, payOf_cons, payOf_pair,
      Atom.eval_of_isValue (isValue_subAtom _ _ _ _ _ _ _),
      Atom.eval_of_isValue (isValue_subAtom _ _ _ _ _ _ _),
      Atom.eval_of_isValue (isValue_subAtom _ _ _ _ _ _ _),
      Atom.eval_of_isValue (isValue_subAtom _ _ _ _ _ _ _)]
    simp only [List.append_assoc]
  | upper c z n hc hz hn =>
    refine ⟨(tree, leaf, .upper ⟨c, hc⟩ ⟨z, hz⟩ ⟨n, hn⟩), rfl, ?_⟩
    have hsub : 4 - z = 4 - (z + 1) + 1 := by omega
    have h0 : 2 * n < 2 ^ (4 - z) := by
      rw [hsub, pow_succ]
      omega
    have h1 : 2 * n + 1 < 2 ^ (4 - z) := by
      rw [hsub, pow_succ]
      omega
    rw [(reads_treeNode hL tree leaf ⟨c, hc⟩ z (2 * n) (by omega) h0).1,
      (reads_treeNode hL tree leaf ⟨c, hc⟩ z (2 * n + 1) (by omega) h1).1]
    change payOf [topAtom tree leaf ⟨c, hc⟩ z (2 * n), topAtom tree leaf ⟨c, hc⟩ z (2 * n + 1)]
      seed lab = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_topAtom _ _ _ _ _),
      Atom.eval_of_isValue (isValue_topAtom _ _ _ _ _)]

/-- A hidden input of an instance is the input of a node with a part that the opened selections
do not make public. -/
theorem hidden_node (hL : (shape hv hT htrees hleaves).Labelled H P seed lab)
    {opened : List (Fin T → Mark)} {address : Address} {payload : Bytes}
    (hhidden : Hidden H T P seed tree.val leaf.val opened address payload)
    (hO : ∀ selected, O tree leaf selected → selected ∈ opened) :
    ∃ x : Fin trees × Fin leaves × Node T, x.2.2.addr x.1.val x.2.1.val = address ∧
      payOf (Node.atoms x.1 x.2.1 x.2.2) seed lab = payload ∧
      ∃ atom ∈ Node.atoms x.1 x.2.1 x.2.2, ¬ atom.Pub (Public O) := by
  cases hhidden with
  | leaf c s j e h =>
    refine ⟨(tree, leaf, .leaf c s j e), rfl, payOf_leaf hL c s j e,
      chainAtom tree leaf c s j e 0 4, List.mem_ofFn.mpr ⟨0, rfl⟩, ?_⟩
    intro hpub
    obtain ⟨sel, hs, h1, h2, -⟩ := (chainAtom_pub_iff O tree leaf c s j e 0 le_rfl).mp hpub
    exact h sel (hO sel hs) ⟨h1, h2⟩
  | step c s j e i position hposition h =>
    refine ⟨(tree, leaf, .step c s j e i ⟨position, hposition⟩), rfl,
      payOf_step hL c s j e i ⟨position, hposition⟩,
      chainAtom tree leaf c s j e i position, List.mem_singleton_self _, ?_⟩
    intro hpub
    obtain ⟨sel, hs, h1, h2, h3⟩ :=
      (chainAtom_pub_iff O tree leaf c s j e i (by omega)).mp hpub
    have := h sel (hO sel hs) h1 h2
    omega

end Sound

theorem length_keyBytes : ∀ (T : ℕ) (key : Fin T → Digest × Digest),
    (keyBytes T key).length = 32 * T
  | 0, _ => by simp [keyBytes]
  | T + 1, key => by
    have ih := length_keyBytes T fun c => key c.succ
    unfold keyBytes at ih ⊢
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_append, length_bytes,
      length_bytes, ih]
    omega

/-- **The forest guards its secrets**: what the soundness of the forest says, about the nodes of
its shape. -/
def guards (hv : Valid T) (hT : T ≠ 1) (htrees : trees ≤ 2 ^ 96) (hleaves : leaves ≤ 2 ^ 32) :
    (shape (T := T) hv hT htrees hleaves).Guards (describes hv hT htrees hleaves)
      (forestSound T) where
  Public := Public
  public_mono := by
    rintro O O' ⟨tree, leaf, n⟩ h hO hpub
    cases n with
    | prf c s j e t =>
      obtain ⟨sel, hs, rest⟩ := hpub
      exact ⟨sel, hO _ _ _ hs, rest⟩
    | step c s j e i position =>
      obtain ⟨sel, hs, rest⟩ := hpub
      exact ⟨sel, hO _ _ _ hs, rest⟩
    | leaf c s j e =>
      obtain ⟨sel, hs⟩ := hpub
      exact ⟨sel, hO _ _ _ hs⟩
    | inner c s j z n =>
      obtain ⟨sel, hs⟩ := hpub
      exact ⟨sel, hO _ _ _ hs⟩
    | super c s =>
      obtain ⟨sel, hs⟩ := hpub
      exact ⟨sel, hO _ _ _ hs⟩
    | upper c z n =>
      obtain ⟨sel, hs⟩ := hpub
      exact ⟨sel, hO _ _ _ hs⟩
  public_closed := by
    rintro O ⟨tree, leaf, n⟩ hatoms h
    cases n with
    | prf c s j e t => exact absurd (hatoms .seed (List.mem_singleton_self _)) fun h => h
    | step c s j e i position =>
      have hlt := position.isLt
      obtain ⟨sel, hs, h1, h2, h3⟩ := (chainAtom_pub_iff O tree leaf c s j e i
        (by omega : position.val ≤ 4)).mp (hatoms _ (List.mem_singleton_self _))
      exact ⟨sel, hs, h1, h2, by omega⟩
    | leaf c s j e =>
      obtain ⟨sel, hs, -⟩ := (chainAtom_pub_iff O tree leaf c s j e 0 le_rfl).mp
        (hatoms _ (List.mem_ofFn.mpr ⟨0, rfl⟩))
      exact ⟨sel, hs⟩
    | inner c s j z n =>
      have hz := z.isLt
      have hn := n.isLt
      have hsub : 3 - z.val = 3 - (z.val + 1) + 1 := by omega
      have h0 : 2 * n.val < 2 ^ (3 - z.val) := by
        rw [hsub, pow_succ]
        omega
      exact (subAtom_pub_iff O tree leaf c s j (by omega) h0).mp (hatoms _ List.mem_cons_self)
    | super c s =>
      exact (subAtom_pub_iff O tree leaf c s 0 le_rfl (by norm_num)).mp
        (hatoms _ List.mem_cons_self)
    | upper c z n =>
      have hz := z.isLt
      have hn := n.isLt
      have hsub : 4 - z.val = 4 - (z.val + 1) + 1 := by omega
      have h0 : 2 * n.val < 2 ^ (4 - z.val) := by
        rw [hsub, pow_succ]
        omega
      exact (topAtom_pub_iff O tree leaf c (by omega) h0).mp (hatoms _ List.mem_cons_self)
  public_opened := by
    intro O tree leaf selected ho jh hjh
    have hall : ∀ atom ∈ openedAtoms tree leaf selected, atom.Pub (Public O) := by
      intro atom hatom
      obtain ⟨c, -, hatom⟩ := List.mem_flatMap.mp hatom
      rcases List.mem_append.mp hatom with hsub | htop
      · obtain ⟨j, -, hsub⟩ := List.mem_flatMap.mp hsub
        rcases List.mem_append.mp hsub with hch | hpath
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hch
          exact (chainAtom_pub_iff O tree leaf c _ j _ i (by omega)).mpr
            ⟨selected, ho, rfl, rfl, le_rfl⟩
        · obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hpath
          exact (subAtom_pub_iff O tree leaf c _ j (by omega)
            (sibling_lt (a := 3) ((selected c).child j).isLt z.isLt)).mpr ⟨selected, ho⟩
      · obtain ⟨z, rfl⟩ := List.mem_ofFn.mp htop
        exact (topAtom_pub_iff O tree leaf c (by omega)
          (sibling_lt (a := 4) (selected c).superChild.isLt z.isLt)).mpr ⟨selected, ho⟩
    exact hall _ (mem_atomReads.mp hjh)
  hashed := fun _ _ _ _ hH tree leaf _ _ hhashed =>
    let ⟨x, h1, h2⟩ := hashed_node (hv := hv) (hT := hT) (htrees := htrees) (hleaves := hleaves)
      (tree := tree) (leaf := leaf) hH hhashed
    ⟨x, h1, h2, trivial⟩
  hidden := fun _ _ _ _ hH tree leaf _ _ _ hhidden O hO =>
    hidden_node (hv := hv) (hT := hT) (htrees := htrees) (hleaves := hleaves) (O := O)
      (tree := tree) (leaf := leaf) hH hhidden hO
  covers_mono := by
    intro opened opened' selected h hc c j i
    obtain ⟨s, hs, rest⟩ := hc c j i
    exact ⟨s, h s hs, rest⟩
  covers_nil := by
    intro selected hc
    obtain ⟨s, hs, -⟩ := hc ⟨0, hv.trees_pos⟩ 0 0
    exact absurd hs List.not_mem_nil
  opened_of_public := fun O tree leaf h =>
    h ((tree, leaf, .upper ⟨0, hv.trees_pos⟩ ⟨2, by decide⟩ ⟨0, by decide⟩), 0)
      (List.mem_flatMap.mpr ⟨⟨0, hv.trees_pos⟩, List.mem_finRange _, List.mem_cons_self⟩)
  recovered_length := by
    intro H parameter tree leaf selected opening
    change (eval H (publicKeyFromSignature T parameter tree leaf selected opening >>=
      fun x => pure (keyBytes T x))).length ≠ 32
    rw [eval_bind, eval_pure, length_keyBytes]
    omega

end Sphincs.LeanSphincs.Forest
