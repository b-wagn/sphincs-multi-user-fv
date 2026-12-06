import Sphincs.Proof.Reduction.ForsShape

/-!
# FORS in the reduction

FORS is described by its shape: the key of an instance and the openings are halves of labels.
An opened selection makes public the secrets of its leaves, the leaves and the nodes of the
trees of its instance, and the key; a secret that no opened selection opens stays hidden.
-/

namespace Sphincs.LeanSphincs.Fors

variable {k a trees leaves : ℕ}

/-- The bytes of the key of an instance. -/
theorem reads_key {hv : Valid k a} {htrees : trees ≤ 2 ^ 96} {hleaves : leaves ≤ 2 ^ 32}
    {H : HashFun} {P : Digest} {seed : Seed}
    {lab : Fin trees × Fin leaves × Node k a → HashOutput}
    (hH : (shape hv htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) :
    Reads H ((shape hv htrees hleaves).inputs P seed lab)
      ((fors k a).publicKey P seed tree.val leaf.val)
      (payOf [Atom.half (tree, leaf, (Node.roots : Node k a)) 0] seed lab) := by
  refine Reads.bind (reads_publicKey hH tree leaf) ((Reads.pure _).congr ?_)
  rw [payOf_singleton]
  rfl

/-- **FORS is described by its shape.** -/
def describes (hv : Valid k a) (htrees : trees ≤ 2 ^ 96) (hleaves : leaves ≤ 2 ^ 32) :
    (shape (k := k) (a := a) hv htrees hleaves).Describes (fors k a) where
  opening := fun lab tree leaf selected κ => treeOpening lab tree leaf κ (selected κ)
  opened := fun tree leaf selected =>
    (List.finRange k).flatMap fun κ => treeOpened tree leaf κ (selected κ)
  opening_congr := fun _ _ tree leaf selected h => funext fun κ =>
    treeOpening_congr tree leaf κ (selected κ) fun jh hjh =>
      h jh (List.mem_flatMap.mpr ⟨κ, List.mem_finRange κ, hjh⟩)
  reads_publicKey := fun _ _ _ _ hH tree leaf =>
    reads_key (hv := hv) (htrees := htrees) (hleaves := hleaves) hH tree leaf
  reads_sign := fun _ _ _ _ hH tree leaf selected =>
    reads_sign (hv := hv) (htrees := htrees) (hleaves := hleaves) hH tree leaf selected

/-- The halves that opened selections make public: the secrets of the leaves that they open,
and every leaf, every node and the key of an instance in which a selection was opened. -/
def Public (O : Fin trees → Fin leaves → (Fin k → Fin (2 ^ a)) → Prop)
    (i : Fin trees × Fin leaves × Node k a) (h : Fin 2) : Prop :=
  match i.2.2 with
  | .prf κ u => ∃ s, O i.1 i.2.1 s ∧ (s κ).val = 2 * u.val + h.val
  | _ => ∃ s, O i.1 i.2.1 s

section Sound

variable {hv : Valid k a} {htrees : trees ≤ 2 ^ 96} {hleaves : leaves ≤ 2 ^ 32} {H : HashFun}
  {P : Digest} {seed : Seed} {lab : Fin trees × Fin leaves × Node k a → HashOutput}

/-- What the key of an instance hashes is the input of a node. -/
theorem hashed_node (hL : (shape hv htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) {address : Address} {honest : Bytes}
    (hhashed : Hashed H k a P seed tree.val leaf.val address honest) :
    ∃ i : Fin trees × Fin leaves × Node k a, i.2.2.addr i.1.val i.2.1.val = address ∧
      payOf (Node.atoms i.1 i.2.1 i.2.2) seed lab = honest := by
  cases hhashed with
  | leaf κ j hκ hj =>
    refine ⟨(tree, leaf, .node ⟨κ, hκ⟩ ⟨0, Nat.succ_pos a⟩ ⟨j, hj⟩), rfl, ?_⟩
    simp only [Node.atoms]
    rw [payOf_singleton]
    unfold secret
    rw [(reads_secretPair hL tree leaf ⟨κ, hκ⟩ (half_lt hj)).1]
    exact congrArg (bytes 16) (halfAt_mod j _ _)
  | node κ z index hκ hz hindex =>
    refine ⟨(tree, leaf, .node ⟨κ, hκ⟩ ⟨z + 1, by omega⟩ ⟨index, hindex⟩), rfl, ?_⟩
    rw [(reads_node hL tree leaf ⟨κ, hκ⟩ z (2 * index) (by omega)
        (child_lt hz hindex 0 (by norm_num))).1,
      (reads_node hL tree leaf ⟨κ, hκ⟩ z (2 * index + 1) (by omega)
        (child_lt hz hindex 1 le_rfl)).1]
    simp only [Node.atoms]
    rw [payOf_pair]
    rfl
  | roots =>
    refine ⟨(tree, leaf, .roots), rfl, ?_⟩
    have hroots : (fun κ : Fin k => bytes 16 (eval H (node a P seed tree.val leaf.val κ.val a 0))) =
        fun κ : Fin k => bytes 16 (firstHalf (lab (tree, leaf,
          .node κ ⟨a, Nat.lt_succ_self a⟩ ⟨0, Nat.two_pow_pos _⟩))) :=
      funext fun κ => by rw [(reads_node hL tree leaf κ a 0 le_rfl (Nat.two_pow_pos _)).1]
    rw [hroots]
    simp only [Node.atoms]
    unfold payOf
    rw [List.map_ofFn]
    rfl

/-- A hidden input of an instance is the input of a leaf whose secret no opened selection makes
public. -/
theorem hidden_node (hL : (shape hv htrees hleaves).Labelled H P seed lab) (tree : Fin trees)
    (leaf : Fin leaves) {opened : List (Fin k → Fin (2 ^ a))} {address : Address}
    {payload : Bytes} (hhidden : Hidden H k a P seed tree.val leaf.val opened address payload)
    (O : Fin trees → Fin leaves → (Fin k → Fin (2 ^ a)) → Prop)
    (hO : ∀ selected, O tree leaf selected → selected ∈ opened) :
    ∃ i : Fin trees × Fin leaves × Node k a, i.2.2.addr i.1.val i.2.1.val = address ∧
      payOf (Node.atoms i.1 i.2.1 i.2.2) seed lab = payload ∧
      ∃ atom ∈ Node.atoms i.1 i.2.1 i.2.2, ¬ atom.Pub (Public O) := by
  cases hhidden with
  | leaf κ j h =>
    refine ⟨(tree, leaf, .node κ ⟨0, Nat.succ_pos a⟩ j), rfl, ?_, ?_⟩
    · simp only [Node.atoms]
      rw [payOf_singleton]
      unfold secret
      rw [(reads_secretPair hL tree leaf κ (half_lt j.isLt)).1]
      exact congrArg (bytes 16) (halfAt_mod j.val _ _)
    · refine ⟨.half (tree, leaf, .prf κ ⟨j.val / 2, half_lt j.isLt⟩)
        ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩, List.mem_singleton_self _, ?_⟩
      rintro ⟨s, hs, hsκ⟩
      refine h s (hO s hs) (Fin.ext ?_)
      change (s κ).val = 2 * (j.val / 2) + j.val % 2 at hsκ
      omega

end Sound

/-- **FORS guards its secrets**: what the soundness of FORS says, about the nodes of its
shape. -/
def guards (hv : Valid k a) (htrees : trees ≤ 2 ^ 96) (hleaves : leaves ≤ 2 ^ 32) :
    (shape (k := k) (a := a) hv htrees hleaves).Guards (describes hv htrees hleaves)
      (forsSound k a) where
  Public := Public
  public_mono := by
    rintro O O' ⟨tree, leaf, n⟩ h hO hpub
    cases n with
    | prf κ u =>
      obtain ⟨s, hs, hsκ⟩ := hpub
      exact ⟨s, hO _ _ _ hs, hsκ⟩
    | node κ z j =>
      obtain ⟨s, hs⟩ := hpub
      exact ⟨s, hO _ _ _ hs⟩
    | roots =>
      obtain ⟨s, hs⟩ := hpub
      exact ⟨s, hO _ _ _ hs⟩
  public_closed := by
    rintro O ⟨tree, leaf, n⟩ hatoms h
    cases n with
    | prf κ u => exact absurd (hatoms .seed (List.mem_singleton_self _)) fun h => h
    | node κ z j =>
      obtain ⟨z, hz⟩ := z
      cases z with
      | zero =>
        obtain ⟨s, hs, -⟩ := hatoms _ (List.mem_singleton_self _)
        exact ⟨s, hs⟩
      | succ z =>
        obtain ⟨s, hs⟩ := hatoms _ List.mem_cons_self
        exact ⟨s, hs⟩
    | roots =>
      obtain ⟨s, hs⟩ := hatoms _ (List.mem_ofFn.mpr ⟨⟨0, hv.trees_pos⟩, rfl⟩)
      exact ⟨s, hs⟩
  public_opened := by
    intro O tree leaf selected ho jh hjh
    obtain ⟨κ, -, hjh⟩ := List.mem_flatMap.mp hjh
    rcases List.mem_cons.mp hjh with rfl | hjh
    · refine ⟨selected, ho, ?_⟩
      change (selected κ).val = 2 * ((selected κ).val / 2) + (selected κ).val % 2
      omega
    · obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hjh
      exact ⟨selected, ho⟩
  hashed := fun _ _ _ _ hH tree leaf _ _ hhashed =>
    let ⟨i, h1, h2⟩ := hashed_node (hv := hv) (htrees := htrees) (hleaves := hleaves) hH tree
      leaf hhashed
    ⟨i, h1, h2, trivial⟩
  hidden := fun _ _ _ _ hH tree leaf _ _ _ hhidden O hO =>
    hidden_node (hv := hv) (htrees := htrees) (hleaves := hleaves) hH tree leaf hhidden O hO
  covers_mono := by
    intro opened opened' selected h hc κ
    obtain ⟨s, hs, e⟩ := hc κ
    exact ⟨s, h s hs, e⟩
  covers_nil := by
    intro selected hc
    obtain ⟨s, hs, -⟩ := hc ⟨0, hv.trees_pos⟩
    exact absurd hs (List.not_mem_nil)
  opened_of_public := fun O tree leaf h => h ((tree, leaf, .roots), 0) (List.mem_singleton_self _)
  recovered_length := by
    intro H parameter tree leaf selected opening
    change (eval H (publicKeyFromSignature k a parameter tree leaf selected opening >>=
      fun x => pure (bytes 16 x))).length ≠ 32
    rw [eval_bind, eval_pure, length_bytes]
    norm_num

end Sphincs.LeanSphincs.Fors
