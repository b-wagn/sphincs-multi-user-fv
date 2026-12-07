import Sphincs.Proof.Correctness.Forest
import Sphincs.Proof.Soundness.Fold
import Sphincs.Proof.Soundness.WotsC
import Sphincs.Proof.Soundness.FewTime
import Sphincs.Proof.Cover.Covered

/-!
# A signature of the forest that reaches the key of its instance

An opening that reaches the two nodes of level 3 of a tree is the opening of the signer, or it
hashed a collision with a hash of the tree: a step of a chain, the leaf of a child, a node of a
subtree, a super-child or a node of the tree. The opening of the signer hashes the leaf of every
child it opens and, for every chain that it does not open at the top, the step that leaves the
opened position.
-/

namespace Sphincs.LeanSphincs.Forest

variable (H : HashFun)

/-! ## Inputs -/

/-- The address of node `n` at level `z` of a subtree. -/
def subtreeAddress (tree leaf c s j z n : ℕ) : Address :=
  address tree leaf .forestSubtree (subtreeSlot c s j + 256 * z + 1024 * n)

/-- The address of node `n` at level `z` of tree `c`. -/
def treeAddress (tree leaf c z n : ℕ) : Address :=
  address tree leaf .forestTree (c + 8 * z + 64 * n)

/-- The value at `position` of chain `i` of a child. -/
def chainValue (parameter : Digest) (seed : Seed) (tree leaf c s j e : ℕ) (i : Fin 6)
    (position : ℕ) : Digest :=
  eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val) 0 position
    (eval H (secrets parameter seed tree leaf c s j e) i))

/-- The input of the leaf of a child: its chain tops. -/
def leafInput (parameter : Digest) (tree leaf c s j e : ℕ) (tops : Fin 6 → Digest) : Bytes :=
  Hashing.tweakableInput parameter (address tree leaf .forestLeaf (childSlot c s j e))
    (List.ofFn fun i => bytes 16 (tops i)).flatten

/-- What a super-child hashes: the nodes of level 2 of its two subtrees. -/
def superChildPayload (nodes : Fin 2 → Digest × Digest) : Bytes :=
  bytes 16 (nodes 0).1 ++ bytes 16 (nodes 0).2 ++ bytes 16 (nodes 1).1 ++ bytes 16 (nodes 1).2

def superChildInput (parameter : Digest) (tree leaf c s : ℕ) (nodes : Fin 2 → Digest × Digest) :
    Bytes :=
  Hashing.tweakableInput parameter (address tree leaf .forestSuperChild (c + 8 * s))
    (superChildPayload nodes)

theorem superChildPayload_injective {nodes nodes' : Fin 2 → Digest × Digest}
    (h : superChildPayload nodes = superChildPayload nodes') : nodes = nodes' := by
  unfold superChildPayload at h
  obtain ⟨h3, h4⟩ := List.append_inj' h (by rw [length_bytes, length_bytes])
  obtain ⟨h2', h3'⟩ := List.append_inj' h3 (by rw [length_bytes, length_bytes])
  obtain ⟨h1, h2⟩ := List.append_inj' h2' (by rw [length_bytes, length_bytes])
  funext j
  fin_cases j
  · exact Prod.ext (bytes_injective 16 h1) (bytes_injective 16 h2)
  · exact Prod.ext (bytes_injective 16 h3') (bytes_injective 16 h4)

theorem keyBytes_injective (T : ℕ) {key key' : Fin T → Digest × Digest}
    (h : keyBytes T key = keyBytes T key') : key = key' := by
  unfold keyBytes at h
  have hf := flatten_ofFn_injective _ _ (fun c => by
    rw [List.length_append, List.length_append, length_bytes, length_bytes, length_bytes,
      length_bytes]) h
  funext c
  obtain ⟨h1, h2⟩ := bytes_append_injective (congrFun hf c)
  exact Prod.ext h1 h2

theorem eval_leafHash (parameter : Digest) (tree leaf c s j e : ℕ) (tops : Fin 6 → Digest) :
    eval H (leafHash parameter tree leaf c s j e tops) =
      firstHalf (H (leafInput parameter tree leaf c s j e tops)) := by
  rw [leafHash, eval_tweakable]
  rfl

theorem log_leafHash (parameter : Digest) (tree leaf c s j e : ℕ) (tops : Fin 6 → Digest) :
    log H (leafHash parameter tree leaf c s j e tops) =
      [leafInput parameter tree leaf c s j e tops] := by
  rw [leafHash, log_tweakable]
  rfl

theorem eval_superChildHash (parameter : Digest) (tree leaf c s : ℕ)
    (nodes : Fin 2 → Digest × Digest) :
    eval H (superChildHash parameter tree leaf c s nodes) =
      firstHalf (H (superChildInput parameter tree leaf c s nodes)) := by
  rw [superChildHash, eval_tweakable]
  rfl

theorem log_superChildHash (parameter : Digest) (tree leaf c s : ℕ)
    (nodes : Fin 2 → Digest × Digest) :
    log H (superChildHash parameter tree leaf c s nodes) =
      [superChildInput parameter tree leaf c s nodes] := by
  rw [superChildHash, log_tweakable]
  rfl

theorem eval_subtreeHash (parameter : Digest) (tree leaf c s j z n : ℕ) (left right : Digest) :
    eval H (subtreeHash parameter tree leaf c s j z n left right) =
      hashStep H parameter (subtreeAddress tree leaf c s j) z n left right := by
  rw [subtreeHash, eval_tweakable]
  rfl

theorem eval_treeHash (parameter : Digest) (tree leaf c z n : ℕ) (left right : Digest) :
    eval H (treeHash parameter tree leaf c z n left right) =
      hashStep H parameter (treeAddress tree leaf c) z n left right := by
  rw [treeHash, eval_tweakable]
  rfl

theorem eval_subtreeStep (parameter : Digest) (tree leaf c s j e z : ℕ)
    (value sibling : Digest) :
    eval H (subtreeStep parameter tree leaf c s j e z value sibling) =
      firstHalf (H (climbInput parameter (subtreeAddress tree leaf c s j) e z value sibling)) := by
  rw [subtreeStep, eval_ite, climbInput]
  split <;> (rw [subtreeHash, eval_tweakable]; rfl)

theorem log_subtreeStep (parameter : Digest) (tree leaf c s j e z : ℕ) (value sibling : Digest) :
    log H (subtreeStep parameter tree leaf c s j e z value sibling) =
      [climbInput parameter (subtreeAddress tree leaf c s j) e z value sibling] := by
  rw [subtreeStep, log_ite, climbInput]
  split <;> (rw [subtreeHash, log_tweakable]; rfl)

theorem eval_treeStep (parameter : Digest) (tree leaf c s z : ℕ) (value sibling : Digest) :
    eval H (treeStep parameter tree leaf c s z value sibling) =
      firstHalf (H (climbInput parameter (treeAddress tree leaf c) s z value sibling)) := by
  rw [treeStep, eval_ite, climbInput]
  split <;> (rw [treeHash, eval_tweakable]; rfl)

theorem log_treeStep (parameter : Digest) (tree leaf c s z : ℕ) (value sibling : Digest) :
    log H (treeStep parameter tree leaf c s z value sibling) =
      [climbInput parameter (treeAddress tree leaf c) s z value sibling] := by
  rw [treeStep, log_ite, climbInput]
  split <;> (rw [treeHash, log_tweakable]; rfl)

/-- Two sibling nodes in order are the nodes 0 and 1: the one reached and the other one. -/
theorem ordered_eq {x : ℕ} (hx : x ≤ 1) {v w : Digest} (N : ℕ → Digest)
    (h : ordered (decide (x % 2 = 1)) v w = (N 0, N 1)) : v = N x ∧ w = N (Nat.xor x 1) := by
  interval_cases x
  · have h' : (v, w) = (N 0, N 1) := h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · have h' : (w, v) = (N 0, N 1) := h
    exact ⟨congrArg Prod.snd h', congrArg Prod.fst h'⟩

/-! ## What the key of an instance hashes -/

/-- What the key of an instance hashes: the steps of its chains, the tops of every child, the
children of every node of a subtree, the nodes of level 2 under every super-child, and the
children of every node of a tree. -/
inductive Hashed (T : ℕ) (parameter : Digest) (seed : Seed) (tree leaf : ℕ) :
    Address → Bytes → Prop
  | step (c s j e : ℕ) (i : Fin 6) (position : ℕ) (hc : c < T) (hs : s < 16) (hj : j < 2)
      (he : e < 8) (hposition : position < 4) :
    Hashed T parameter seed tree leaf
      { chainAddress tree leaf c s j e i.val with hashOrIndex := position }
      (bytes 16 (chainValue H parameter seed tree leaf c s j e i position))
  | leaf (c s j e : ℕ) (hc : c < T) (hs : s < 16) (hj : j < 2) (he : e < 8) :
    Hashed T parameter seed tree leaf (address tree leaf .forestLeaf (childSlot c s j e))
      (List.ofFn fun i => bytes 16 (chainValue H parameter seed tree leaf c s j e i 4)).flatten
  | inner (c s j z n : ℕ) (hc : c < T) (hs : s < 16) (hj : j < 2) (hz : z < 2)
      (hn : n < 2 ^ (3 - (z + 1))) :
    Hashed T parameter seed tree leaf (subtreeAddress tree leaf c s j (z + 1) n)
      (bytes 16 (eval H (subtreeNode parameter seed tree leaf c s j z (2 * n))) ++
        bytes 16 (eval H (subtreeNode parameter seed tree leaf c s j z (2 * n + 1))))
  | super (c s : ℕ) (hc : c < T) (hs : s < 16) :
    Hashed T parameter seed tree leaf (address tree leaf .forestSuperChild (c + 8 * s))
      (superChildPayload fun j =>
        (eval H (subtreeNode parameter seed tree leaf c s j.val 2 0),
          eval H (subtreeNode parameter seed tree leaf c s j.val 2 1)))
  | upper (c z n : ℕ) (hc : c < T) (hz : z < 3) (hn : n < 2 ^ (4 - (z + 1))) :
    Hashed T parameter seed tree leaf (treeAddress tree leaf c (z + 1) n)
      (bytes 16 (eval H (treeNode parameter seed tree leaf c z (2 * n))) ++
        bytes 16 (eval H (treeNode parameter seed tree leaf c z (2 * n + 1))))

/-- What opened selections do not reveal: the tops of a child that none of them opens, and the
steps of a chain below every position at which they open it. -/
inductive Hidden (T : ℕ) (parameter : Digest) (seed : Seed) (tree leaf : ℕ)
    (opened : List (Fin T → Mark)) : Address → Bytes → Prop
  | leaf (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8)
      (h : ∀ sel ∈ opened, ¬ ((sel c).superChild = s ∧ (sel c).child j = e)) :
    Hidden T parameter seed tree leaf opened
      (address tree leaf .forestLeaf (childSlot c.val s.val j.val e.val))
      (List.ofFn fun i =>
        bytes 16 (chainValue H parameter seed tree leaf c.val s.val j.val e.val i 4)).flatten
  | step (c : Fin T) (s : Fin 16) (j : Fin 2) (e : Fin 8) (i : Fin 6) (position : ℕ)
      (hposition : position < 4)
      (h : ∀ sel ∈ opened, (sel c).superChild = s → (sel c).child j = e →
        position < 4 - (lut ((sel c).word j) i).val) :
    Hidden T parameter seed tree leaf opened
      { chainAddress tree leaf c.val s.val j.val e.val i.val with hashOrIndex := position }
      (bytes 16 (chainValue H parameter seed tree leaf c.val s.val j.val e.val i position))

/-! ## A subtree -/

/-- The chain tops that an opening reaches. -/
def openedTops (parameter : Digest) (tree leaf c s j e : ℕ) (word : Codeword)
    (opening : SubtreeOpening) : Fin 6 → Digest := fun i =>
  eval H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val) (4 - (word i).val)
    (word i).val (opening.chainValues i))

/-- The leaf that an opening reaches. -/
def openedLeaf (parameter : Digest) (tree leaf c s j e : ℕ) (word : Codeword)
    (opening : SubtreeOpening) : Digest :=
  firstHalf (H (leafInput parameter tree leaf c s j e
    (openedTops H parameter tree leaf c s j e word opening)))

theorem subtree_climb (parameter : Digest) (tree leaf c s j e : ℕ) (path : Fin 3 → Digest)
    (value : Digest) :
    firstHalf (H (climbInput parameter (subtreeAddress tree leaf c s j) e 1
      (firstHalf (H (climbInput parameter (subtreeAddress tree leaf c s j) e 0 value (path 0))))
      (path 1))) =
    climb (hashStep H parameter (subtreeAddress tree leaf c s j)) e (extendPath path) value 2 := by
  rw [climb_hashStep_succ, climb_hashStep_succ]
  rfl

/-- What the verifier of a subtree hashes: the walks, the leaf, and two nodes. -/
theorem mem_log_subtreeNodesFromOpening (parameter : Digest) (tree leaf c s j e : ℕ)
    (word : Codeword) (opening : SubtreeOpening) (x : Bytes) :
    x ∈ log H (subtreeNodesFromOpening parameter tree leaf c s j e word opening) ↔
      (∃ i : Fin 6, x ∈ log H (WotsC.chain parameter (chainAddress tree leaf c s j e i.val)
        (4 - (word i).val) (word i).val (opening.chainValues i))) ∨
      x = leafInput parameter tree leaf c s j e
        (openedTops H parameter tree leaf c s j e word opening) ∨
      x = climbInput parameter (subtreeAddress tree leaf c s j) e 0
        (openedLeaf H parameter tree leaf c s j e word opening) (opening.path 0) ∨
      x = climbInput parameter (subtreeAddress tree leaf c s j) e 1
        (firstHalf (H (climbInput parameter (subtreeAddress tree leaf c s j) e 0
          (openedLeaf H parameter tree leaf c s j e word opening) (opening.path 0))))
        (opening.path 1) := by
  rw [subtreeNodesFromOpening]
  simp only [openedLeaf, log_bind, log_pure, eval_sequenceFin, List.mem_append,
    mem_log_sequenceFin, List.append_nil, log_leafHash, log_subtreeStep, eval_leafHash,
    eval_subtreeStep, List.mem_singleton]
  exact Iff.rfl

/-- **An opening that reaches the two nodes of level 2 of a subtree** hashed a collision with the
instance, or it is the opening of the signer; then it hashed the tops of the child and, for
every chain not opened at its top, the step that leaves the opened position. -/
theorem subtreeNodesFromOpening_sound (T : ℕ) (parameter : Digest) (seed : Seed)
    (tree leaf c s j e : ℕ) (hc : c < T) (hs : s < 16) (hj : j < 2) (he : e < 8)
    (word : Codeword) (opening : SubtreeOpening) {inputs : List Bytes}
    (hinputs : log H (subtreeNodesFromOpening parameter tree leaf c s j e word opening) ⊆ inputs)
    (h : eval H (subtreeNodesFromOpening parameter tree leaf c s j e word opening) =
      (eval H (subtreeNode parameter seed tree leaf c s j 2 0),
        eval H (subtreeNode parameter seed tree leaf c s j 2 1))) :
    (∃ address forged honest, Collision H parameter inputs address forged honest ∧
      Hashed H T parameter seed tree leaf address honest) ∨
    (opening = eval H (openSubtree parameter seed tree leaf c s j e word) ∧
      leafInput parameter tree leaf c s j e
        (fun i => chainValue H parameter seed tree leaf c s j e i 4) ∈ inputs ∧
      ∀ i : Fin 6, 0 < (word i).val →
        WotsC.stepInput parameter (chainAddress tree leaf c s j e i.val) (4 - (word i).val)
          (chainValue H parameter seed tree leaf c s j e i (4 - (word i).val)) ∈ inputs) := by
  have hmem := fun x => (mem_log_subtreeNodesFromOpening H parameter tree leaf c s j e word
    opening x).mpr
  rw [eval_subtreeNodesFromOpening, eval_subtreeStep, eval_subtreeStep, eval_leafHash] at h
  obtain ⟨hreach, hpath2⟩ := ordered_eq (x := e / 4) (by omega)
    (fun n => eval H (subtreeNode parameter seed tree leaf c s j 2 n)) h
  rw [subtree_climb] at hreach
  rcases climb_hashStep_sound H parameter (subtreeAddress tree leaf c s j) e
      (extendPath opening.path) _
      (fun z n => eval H (subtreeNode parameter seed tree leaf c s j z n)) 2
      (fun z _ => by rw [eval_subtreeNode_succ, eval_subtreeHash])
      (fun z hz => by
        interval_cases z
        · exact hinputs (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
        · rw [climb_hashStep_succ]
          exact hinputs (hmem _ (Or.inr (Or.inr (Or.inr rfl)))))
      hreach with ⟨hvalue, hpath⟩ | ⟨z, left, right, hz, hcol⟩
  · rw [eval_subtreeNode_zero, eval_childLeaf, eval_leafHash] at hvalue
    by_cases htops : (fun i : Fin 6 => eval H (WotsC.chain parameter
        (chainAddress tree leaf c s j e i.val) (4 - (word i).val) (word i).val
        (opening.chainValues i))) = fun i => chainValue H parameter seed tree leaf c s j e i 4
    · have hchain := fun i : Fin 6 => WotsC.chain_sound H parameter
        (chainAddress tree leaf c s j e i.val)
        (eval H (secrets parameter seed tree leaf c s j e) i) (word i).val (4 - (word i).val)
        (opening.chainValues i) (fun x hx => hinputs (hmem x (Or.inl ⟨i, hx⟩)))
        (by
          have hw := (word i).isLt
          have h4 : 4 - (word i).val + (word i).val = 4 := by omega
          rw [h4]
          exact congrFun htops i)
      by_cases hall : ∀ i : Fin 6, opening.chainValues i =
          chainValue H parameter seed tree leaf c s j e i (4 - (word i).val)
      · refine Or.inr ⟨?_, ?_, fun i hi => ?_⟩
        · have hp : ∀ z : Fin 3, opening.path z =
              eval H (subtreeNode parameter seed tree leaf c s j z.val
                (Nat.xor (e / 2 ^ z.val) 1)) := by
            intro z
            by_cases hz : z.val < 2
            · rw [← extendPath_val opening.path z]
              exact hpath z.val hz
            · obtain rfl : z = 2 := Fin.ext (by
                have := z.isLt
                show z.val = 2
                omega)
              exact hpath2
          have hcv : (eval H (openSubtree parameter seed tree leaf c s j e word)).chainValues =
              opening.chainValues := funext fun i => by
            rw [eval_openSubtree_chainValues]
            exact (hall i).symm
          have hpt : (eval H (openSubtree parameter seed tree leaf c s j e word)).path =
              opening.path := funext fun z => by
            rw [eval_openSubtree_path]
            exact (hp z).symm
          generalize eval H (openSubtree parameter seed tree leaf c s j e word) = honest at hcv hpt ⊢
          cases opening
          cases honest
          simp only [SubtreeOpening.mk.injEq]
          exact ⟨hcv.symm, hpt.symm⟩
        · rw [← htops]
          exact hinputs (hmem _ (Or.inr (Or.inl rfl)))
        · rw [← hall i]
          exact hinputs (hmem _ (Or.inl ⟨i, WotsC.stepInput_mem_log H parameter _ _ _ hi⟩))
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        rcases hchain i with hv | ⟨position, forged, h1, h2, hcol⟩
        · exact absurd hv hi
        · exact Or.inl ⟨_, _, _, hcol, Hashed.step c s j e i position hc hs hj he (by
            have := (word i).isLt
            omega)⟩
    · exact Or.inl ⟨_, _, _, ⟨fun hflat => htops (flatten_bytes_injective 16 _ _ hflat),
        hinputs (hmem _ (Or.inr (Or.inl rfl))), hvalue,
        by rw [length_flatten_bytes, length_flatten_bytes]⟩, Hashed.leaf c s j e hc hs hj he⟩
  · exact Or.inl ⟨_, _, _, hcol, Hashed.inner c s j z (e / 2 ^ (z + 1)) hc hs hj hz
      (div_two_pow_lt (height := 3) (by omega) (by omega))⟩

/-! ## A tree -/

theorem tree_climb (parameter : Digest) (tree leaf c s : ℕ) (path : Fin 4 → Digest)
    (value : Digest) :
    firstHalf (H (climbInput parameter (treeAddress tree leaf c) s 2
      (firstHalf (H (climbInput parameter (treeAddress tree leaf c) s 1
        (firstHalf (H (climbInput parameter (treeAddress tree leaf c) s 0 value (path 0))))
        (path 1))))
      (path 2))) =
    climb (hashStep H parameter (treeAddress tree leaf c)) s (extendPath path) value 3 := by
  rw [climb_hashStep_succ, climb_hashStep_succ, climb_hashStep_succ]
  rfl

/-- The nodes of level 2 that the two subtrees of an opening reach. -/
def openedNodes (parameter : Digest) (tree leaf c : ℕ) (mark : Mark) (opening : TreeOpening) :
    Fin 2 → Digest × Digest := fun j =>
  eval H (subtreeNodesFromOpening parameter tree leaf c mark.superChild.val j.val
    (mark.child j).val (lut (mark.word j)) (opening.subtrees j))

/-- The super-child that an opening reaches. -/
def openedSuperChild (parameter : Digest) (tree leaf c : ℕ) (mark : Mark)
    (opening : TreeOpening) : Digest :=
  firstHalf (H (superChildInput parameter tree leaf c mark.superChild.val
    (openedNodes H parameter tree leaf c mark opening)))

/-- What the verifier of a tree hashes: its two subtrees, the super-child, and three nodes. -/
theorem mem_log_nodesFromOpening (parameter : Digest) (tree leaf c : ℕ) (mark : Mark)
    (opening : TreeOpening) (x : Bytes) :
    x ∈ log H (nodesFromOpening parameter tree leaf c mark opening) ↔
      (∃ j : Fin 2, x ∈ log H (subtreeNodesFromOpening parameter tree leaf c mark.superChild.val
        j.val (mark.child j).val (lut (mark.word j)) (opening.subtrees j))) ∨
      x = superChildInput parameter tree leaf c mark.superChild.val
        (openedNodes H parameter tree leaf c mark opening) ∨
      x = climbInput parameter (treeAddress tree leaf c) mark.superChild.val 0
        (openedSuperChild H parameter tree leaf c mark opening) (opening.path 0) ∨
      x = climbInput parameter (treeAddress tree leaf c) mark.superChild.val 1
        (firstHalf (H (climbInput parameter (treeAddress tree leaf c) mark.superChild.val 0
          (openedSuperChild H parameter tree leaf c mark opening) (opening.path 0))))
        (opening.path 1) ∨
      x = climbInput parameter (treeAddress tree leaf c) mark.superChild.val 2
        (firstHalf (H (climbInput parameter (treeAddress tree leaf c) mark.superChild.val 1
          (firstHalf (H (climbInput parameter (treeAddress tree leaf c) mark.superChild.val 0
            (openedSuperChild H parameter tree leaf c mark opening) (opening.path 0))))
          (opening.path 1))))
        (opening.path 2) := by
  rw [nodesFromOpening]
  simp only [openedSuperChild, log_bind, log_pure, eval_sequenceFin, List.mem_append,
    mem_log_sequenceFin, List.append_nil, log_superChildHash, log_treeStep, eval_superChildHash,
    eval_treeStep, List.mem_singleton]
  exact Iff.rfl

/-- **An opening that reaches the two nodes of level 3 of a tree** hashed a collision with the
instance, or it is the opening of the signer; then it hashed, in both subtrees, the tops of the
child and the steps that leave the opened positions. -/
theorem nodesFromOpening_sound (T : ℕ) (parameter : Digest) (seed : Seed) (tree leaf c : ℕ)
    (hc : c < T) (mark : Mark) (opening : TreeOpening) {inputs : List Bytes}
    (hinputs : log H (nodesFromOpening parameter tree leaf c mark opening) ⊆ inputs)
    (h : eval H (nodesFromOpening parameter tree leaf c mark opening) =
      (eval H (treeNode parameter seed tree leaf c 3 0),
        eval H (treeNode parameter seed tree leaf c 3 1))) :
    (∃ address forged honest, Collision H parameter inputs address forged honest ∧
      Hashed H T parameter seed tree leaf address honest) ∨
    (opening = eval H (openTree parameter seed tree leaf c mark) ∧
      ∀ j : Fin 2,
        leafInput parameter tree leaf c mark.superChild.val j.val (mark.child j).val
          (fun i => chainValue H parameter seed tree leaf c mark.superChild.val j.val
            (mark.child j).val i 4) ∈ inputs ∧
        ∀ i : Fin 6, 0 < (lut (mark.word j) i).val →
          WotsC.stepInput parameter
            (chainAddress tree leaf c mark.superChild.val j.val (mark.child j).val i.val)
            (4 - (lut (mark.word j) i).val)
            (chainValue H parameter seed tree leaf c mark.superChild.val j.val (mark.child j).val
              i (4 - (lut (mark.word j) i).val)) ∈ inputs) := by
  have hmem := fun x => (mem_log_nodesFromOpening H parameter tree leaf c mark opening x).mpr
  have hsl : mark.superChild.val < 16 := mark.superChild.isLt
  rw [eval_nodesFromOpening, eval_treeStep, eval_treeStep, eval_treeStep,
    eval_superChildHash] at h
  obtain ⟨hreach, hpath3⟩ := ordered_eq (x := mark.superChild.val / 8) (by omega)
    (fun n => eval H (treeNode parameter seed tree leaf c 3 n)) h
  rw [tree_climb] at hreach
  rcases climb_hashStep_sound H parameter (treeAddress tree leaf c) mark.superChild.val
      (extendPath opening.path) _
      (fun z n => eval H (treeNode parameter seed tree leaf c z n)) 3
      (fun z _ => by rw [eval_treeNode_succ, eval_treeHash])
      (fun z hz => by
        interval_cases z
        · exact hinputs (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
        · rw [climb_hashStep_succ]
          exact hinputs (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rw [climb_hashStep_succ, climb_hashStep_succ]
          exact hinputs (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      hreach with ⟨hvalue, hpath⟩ | ⟨z, left, right, hz, hcol⟩
  · rw [eval_treeNode_zero, eval_superChild, eval_superChildHash] at hvalue
    by_cases hnodes : (fun j : Fin 2 => eval H (subtreeNodesFromOpening parameter tree leaf c
        mark.superChild.val j.val (mark.child j).val (lut (mark.word j)) (opening.subtrees j))) =
        fun j => (eval H (subtreeNode parameter seed tree leaf c mark.superChild.val j.val 2 0),
          eval H (subtreeNode parameter seed tree leaf c mark.superChild.val j.val 2 1))
    · have hsub := fun j : Fin 2 => subtreeNodesFromOpening_sound H T parameter seed tree leaf c
        mark.superChild.val j.val (mark.child j).val hc hsl j.isLt (mark.child j).isLt
        (lut (mark.word j)) (opening.subtrees j)
        (fun x hx => hinputs (hmem x (Or.inl ⟨j, hx⟩))) (congrFun hnodes j)
      by_cases hall : ∀ j : Fin 2,
          opening.subtrees j = eval H (openSubtree parameter seed tree leaf c mark.superChild.val
            j.val (mark.child j).val (lut (mark.word j))) ∧
          (leafInput parameter tree leaf c mark.superChild.val j.val (mark.child j).val
            (fun i => chainValue H parameter seed tree leaf c mark.superChild.val j.val
              (mark.child j).val i 4) ∈ inputs ∧
          ∀ i : Fin 6, 0 < (lut (mark.word j) i).val →
            WotsC.stepInput parameter
              (chainAddress tree leaf c mark.superChild.val j.val (mark.child j).val i.val)
              (4 - (lut (mark.word j) i).val)
              (chainValue H parameter seed tree leaf c mark.superChild.val j.val
                (mark.child j).val i (4 - (lut (mark.word j) i).val)) ∈ inputs)
      · refine Or.inr ⟨?_, fun j => (hall j).2⟩
        have hp : ∀ z : Fin 4, opening.path z =
            eval H (treeNode parameter seed tree leaf c z.val
              (Nat.xor (mark.superChild.val / 2 ^ z.val) 1)) := by
          intro z
          by_cases hz : z.val < 3
          · rw [← extendPath_val opening.path z]
            exact hpath z.val hz
          · obtain rfl : z = 3 := Fin.ext (by
              have := z.isLt
              show z.val = 3
              omega)
            exact hpath3
        have hst : (eval H (openTree parameter seed tree leaf c mark)).subtrees =
            opening.subtrees := funext fun j => by
          rw [eval_openTree_subtrees]
          exact (hall j).1.symm
        have hpt : (eval H (openTree parameter seed tree leaf c mark)).path = opening.path :=
          funext fun z => by
            rw [eval_openTree_path]
            exact (hp z).symm
        generalize eval H (openTree parameter seed tree leaf c mark) = honest at hst hpt ⊢
        cases opening
        cases honest
        simp only [TreeOpening.mk.injEq]
        exact ⟨hst.symm, hpt.symm⟩
      · obtain ⟨j, hj⟩ := not_forall.mp hall
        rcases hsub j with hhit | hcanon
        · exact Or.inl hhit
        · exact absurd hcanon hj
    · exact Or.inl ⟨_, _, _, ⟨fun hpay => hnodes (superChildPayload_injective hpay),
        hinputs (hmem _ (Or.inr (Or.inl rfl))), hvalue, by simp [superChildPayload, length_bytes]⟩,
        Hashed.super c mark.superChild.val hc hsl⟩
  · exact Or.inl ⟨_, _, _, hcol, Hashed.upper c z (mark.superChild.val / 2 ^ (z + 1)) hc hz
      (div_two_pow_lt (height := 4) (by omega) (by omega))⟩

end Sphincs.LeanSphincs.Forest

namespace Sphincs.LeanSphincs

/-- **The forest is sound**: a selection that the opened ones do not cover opens a child that
none of them opens, or a chain below every position at which they open it. -/
def forestSound (T : ℕ) : (forest T).Sound where
  Hashed := fun H parameter seed tree leaf => Forest.Hashed H T parameter seed tree leaf
  Hidden := fun H parameter seed tree leaf opened =>
    Forest.Hidden H T parameter seed tree leaf opened
  Covers := Forest.Covers
  sound := by
    intro H parameter seed tree leaf selected opening opened inputs hinputs h
    have hlog : ∀ c : Fin T, log H (Forest.nodesFromOpening parameter tree leaf c.val
        (selected c) (opening c)) ⊆ inputs := by
      intro c x hx
      refine hinputs ?_
      simp only [forest, Forest.publicKeyFromSignature, log_bind, log_pure, List.append_nil,
        mem_log_sequenceFin]
      exact ⟨c, hx⟩
    have heval : ∀ c : Fin T, eval H (Forest.nodesFromOpening parameter tree leaf c.val
        (selected c) (opening c)) =
        (eval H (Forest.treeNode parameter seed tree leaf c.val 3 0),
          eval H (Forest.treeNode parameter seed tree leaf c.val 3 1)) := by
      simp only [forest, Forest.publicKeyFromSignature, Forest.publicKey, eval_bind, eval_pure,
        eval_sequenceFin] at h
      exact fun c => congrFun (Forest.keyBytes_injective T h) c
    have htree := fun c : Fin T => Forest.nodesFromOpening_sound H T parameter seed tree leaf
      c.val c.isLt (selected c) (opening c) (hlog c) (heval c)
    by_cases hall : ∀ c : Fin T,
        opening c = eval H (Forest.openTree parameter seed tree leaf c.val (selected c)) ∧
        ∀ j : Fin 2,
          Forest.leafInput parameter tree leaf c.val (selected c).superChild.val j.val
            ((selected c).child j).val
            (fun i => Forest.chainValue H parameter seed tree leaf c.val
              (selected c).superChild.val j.val ((selected c).child j).val i 4) ∈ inputs ∧
          ∀ i : Fin 6, 0 < (Forest.lut ((selected c).word j) i).val →
            WotsC.stepInput parameter
              (Forest.chainAddress tree leaf c.val (selected c).superChild.val j.val
                ((selected c).child j).val i.val)
              (4 - (Forest.lut ((selected c).word j) i).val)
              (Forest.chainValue H parameter seed tree leaf c.val (selected c).superChild.val
                j.val ((selected c).child j).val i
                (4 - (Forest.lut ((selected c).word j) i).val)) ∈ inputs
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [forest, Forest.sign, eval_sequenceFin]
        exact funext fun c => (hall c).1
      · by_cases hcov : Forest.Covers opened selected
        · exact Or.inl hcov
        · unfold Forest.Covers at hcov
          push Not at hcov
          obtain ⟨c, j, i, hcji⟩ := hcov
          obtain ⟨hleaf, hsteps⟩ := (hall c).2 j
          have hlt := (Forest.lut ((selected c).word j) i).isLt
          by_cases hd : (Forest.lut ((selected c).word j) i).val = 0
          · refine Or.inr ⟨_, _, Forest.Hidden.leaf c (selected c).superChild j
              ((selected c).child j) (fun sel hsel hsame => ?_), hleaf⟩
            have hbelow := Fin.lt_def.mp (hcji sel hsel hsame.1 hsame.2)
            omega
          · refine Or.inr ⟨_, _, Forest.Hidden.step c (selected c).superChild j
              ((selected c).child j) i (4 - (Forest.lut ((selected c).word j) i).val) (by omega)
              (fun sel hsel h1 h2 => ?_), hsteps i (by omega)⟩
            have hbelow := Fin.lt_def.mp (hcji sel hsel h1 h2)
            omega
    · obtain ⟨c, hc⟩ := not_forall.mp hall
      rcases htree c with hhit | hcanon
      · exact Or.inl hhit
      · exact absurd hcanon hc

end Sphincs.LeanSphincs
