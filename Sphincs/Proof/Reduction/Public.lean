import Sphincs.Proof.Reduction.Translate
import Sphincs.Proof.Simulator.Known

/-!
# What the signatures of a table make public

The game with the keys of a table reveals halves of labels: the public keys, the randomizers,
and the signatures at the indices that it opened. `PubT` is the set of the coordinates that these
make public, with everything that is hashed from them:

* the parameters, the randomizers, the encodings of all keys, the spine and the surrogates;
* the nodes of the trees and the leaves of the keys, except in the top layer outside the kept
  subtree: there the key is described as if nothing were pruned, and nothing is ever revealed;
* the values of the chains of a key on the path of an opened index, from the digit of its first
  valid encoding on;
* in the instances, what the opened selections make public: this is a parameter of the few-time
  signature (`Shape.Guards`).

The set is closed (`closed_pubT`): a node whose input is made of public values has a public
label. So the simulator keeps its invariant when the game reveals public values only.
-/

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim

/-! ## Public parts -/

/-- A part of a payload is public: a public half, or bytes that do not depend on the key. -/
def Atom.Pub {Idx : Type} (Q : Idx → Fin 2 → Prop) : Atom Idx → Prop
  | .half i h => Q i h
  | .seed => False
  | .const _ => True

theorem Atom.Pub.mono {Idx : Type} {Q Q' : Idx → Fin 2 → Prop} {atom : Atom Idx}
    (h : atom.Pub Q) (hQ : ∀ i h, Q i h → Q' i h) : atom.Pub Q' := by
  cases atom with
  | half i h' => exact hQ i h' h
  | seed => exact h
  | const value => trivial

/-! ## The few-time signature -/

/-- What the opened selections of the instances of a key make public, and what the soundness of
the few-time signature says about the nodes of its shape. -/
structure Shape.Guards {trees leaves : ℕ} (S : Shape trees leaves) {F : FewTime}
    (hF : S.Describes F) (Snd : F.Sound) where
  /-- The halves of labels that opened selections make public. -/
  Public : (Fin trees → Fin leaves → F.Selection → Prop) → S.Idx → Fin 2 → Prop
  public_mono : ∀ (O O' : Fin trees → Fin leaves → F.Selection → Prop) (i : S.Idx) (h : Fin 2),
    (∀ tree leaf selected, O tree leaf selected → O' tree leaf selected) →
    Public O i h → Public O' i h
  /-- A node whose payload is made of public halves has a public label. -/
  public_closed : ∀ (O : Fin trees → Fin leaves → F.Selection → Prop) (i : S.Idx),
    (∀ atom ∈ S.atoms i, atom.Pub (Public O)) → ∀ h, Public O i h
  /-- The opening of an opened selection is public. -/
  public_opened : ∀ (O : Fin trees → Fin leaves → F.Selection → Prop) tree leaf selected,
    O tree leaf selected → ∀ jh ∈ hF.opened tree leaf selected, Public O jh.1 jh.2
  /-- What an instance hashes is the input of a node whose label a fresh answer under its address
  must not have. -/
  hashed : ∀ (H : HashFun) (P : Digest) (seed : Seed) (lab : S.Idx → HashOutput),
    (∀ i, H (Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab)) = lab i) →
    ∀ (tree : Fin trees) (leaf : Fin leaves) (address : Address) (honest : Bytes),
      Snd.Hashed H P seed tree.val leaf.val address honest →
      ∃ i, S.addr i = address ∧ payOf (S.atoms i) seed lab = honest ∧ S.aimed i
  /-- A hidden input of an instance is the input of a node with a part that the opened
  selections do not make public. -/
  hidden : ∀ (H : HashFun) (P : Digest) (seed : Seed) (lab : S.Idx → HashOutput),
    (∀ i, H (Hashing.tweakableInput P (S.addr i) (payOf (S.atoms i) seed lab)) = lab i) →
    ∀ (tree : Fin trees) (leaf : Fin leaves) (opened : List F.Selection) (address : Address)
      (payload : Bytes), Snd.Hidden H P seed tree.val leaf.val opened address payload →
    ∀ O : Fin trees → Fin leaves → F.Selection → Prop,
      (∀ selected, O tree leaf selected → selected ∈ opened) →
      ∃ i, S.addr i = address ∧ payOf (S.atoms i) seed lab = payload ∧
        ∃ atom ∈ S.atoms i, ¬ atom.Pub (Public O)
  /-- More opened selections cover more. -/
  covers_mono : ∀ (opened opened' : List F.Selection) (selected : F.Selection),
    (∀ s ∈ opened, s ∈ opened') → Snd.Covers opened selected → Snd.Covers opened' selected
  /-- Nothing is covered when nothing was opened. -/
  covers_nil : ∀ selected : F.Selection, ¬ Snd.Covers [] selected
  /-- The key of an instance is public only if a selection was opened in it. -/
  opened_of_public : ∀ (O : Fin trees → Fin leaves → F.Selection → Prop) tree leaf,
    (∀ jh ∈ S.keyHalves tree leaf, Public O jh.1 jh.2) → ∃ selected, O tree leaf selected
  /-- The key that an opening reaches is not 32 bytes long, as the key of an instance: the
  encoding of such a key is then no call of a message digest. -/
  recovered_length : ∀ (H : HashFun) (parameter : Digest) (tree leaf : ℕ)
    (selected : F.Selection) (opening : F.Opening),
    (eval H (F.publicKeyFromSignature parameter tree leaf selected opening)).length ≠ 32

/-! ## The public halves of a key -/

section Key

variable {p : Params} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)} {F : FewTime}

/-- The selections that the opened indices of a user open in an instance. -/
def instOpened (Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop)
    (tree : Fin (2 ^ p.treeBits 0)) (leaf : Fin (2 ^ p.layerHeight 0)) (selected : F.Selection) :
    Prop :=
  ∃ index, Ou index selected ∧ treeAt p index.val 0 = tree.val ∧ leafAt p index.val 0 = leaf.val

/-- The key is on the path of an opened index. -/
def UsedKey (Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop) (key : KeyAt p) : Prop :=
  ∃ index selected, Ou index selected ∧ keyOn index.val index.isLt key.layer = key

/-- The tree of a layer is on the path of an opened index. -/
def UsedTree (Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop) (layer tree : ℕ) : Prop :=
  ∃ index selected, Ou index selected ∧ treeAt p index.val layer = tree

/-- The digits that a key signs: those of its first valid encoding. -/
def digitsOf (lab : Ix p S → HashOutput) (key : KeyAt p) : Option (Fin p.chains → ℕ) :=
  (encSearch (encDigits lab key) WotsC.counterLimit 0).map Prod.snd

/-- A node of the top layer outside the kept subtree: the key never hashes it. -/
def HNode.OffKept (P : Digest) : HNode p → Prop
  | .wpk key => key.layer.val + 1 = p.layers ∧
      key.leaf.val / 2 ^ p.keptTopHeight ≠ Merkle.keptPosition p P
  | .node layer _ z index => layer.val + 1 = p.layers ∧
      index.val / 2 ^ (p.keptTopHeight - (z.val + 1)) ≠ Merkle.keptPosition p P
  | _ => False

variable {hF : S.Describes F} {Snd : F.Sound}

/-- The halves of the labels of a key that are public when the indices `Ou` are opened. -/
def PubIx (hG : S.Guards hF Snd) (P : Digest) (lab : Ix p S → HashOutput)
    (Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop) : Ix p S → Fin 2 → Prop
  | .inl (.wprf key t), h => ∃ digit, UsedKey Ou key ∧ digitsOf lab key = some digit ∧
      ∃ hi : 2 * t.val + h.val < p.chains, digit ⟨2 * t.val + h.val, hi⟩ = 0
  | .inl (.step key i position), _ => ∃ digit, UsedKey Ou key ∧ digitsOf lab key = some digit ∧
      digit i ≤ position.val + 1
  | .inl (.wpk key), _ => ¬ HNode.OffKept P (.wpk key) ∧
      (key.layer.val + 1 = p.layers ∨ UsedTree Ou key.layer.val key.tree.val)
  | .inl (.enc _ _), _ => True
  | .inl (.node layer tree z index), _ => ¬ HNode.OffKept P (.node layer tree z index) ∧
      (layer.val + 1 = p.layers ∨ UsedTree Ou layer.val tree.val)
  | .inl (.spine _), _ => True
  | .inl (.sur _), _ => True
  | .inr i, h => hG.Public (instOpened Ou) i h

variable (hG : S.Guards hF Snd) {P : Digest} {lab : Ix p S → HashOutput}
  {Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop}

theorem UsedKey.mono {Ou' : Fin (2 ^ p.totalHeight) → F.Selection → Prop} {key : KeyAt p}
    (h : UsedKey Ou key) (hO : ∀ index selected, Ou index selected → Ou' index selected) :
    UsedKey Ou' key := by
  obtain ⟨index, selected, ho, hk⟩ := h
  exact ⟨index, selected, hO _ _ ho, hk⟩

theorem UsedTree.mono {Ou' : Fin (2 ^ p.totalHeight) → F.Selection → Prop} {layer tree : ℕ}
    (h : UsedTree Ou layer tree) (hO : ∀ index selected, Ou index selected → Ou' index selected) :
    UsedTree Ou' layer tree := by
  obtain ⟨index, selected, ho, hk⟩ := h
  exact ⟨index, selected, hO _ _ ho, hk⟩

/-- The tree of a key on the path of an opened index is on that path. -/
theorem UsedKey.usedTree {key : KeyAt p} (h : UsedKey Ou key) :
    UsedTree Ou key.layer.val key.tree.val := by
  obtain ⟨index, selected, ho, hk⟩ := h
  exact ⟨index, selected, ho, congrArg (fun k : KeyAt p => k.tree.val) hk⟩

theorem PubIx.mono {Ou' : Fin (2 ^ p.totalHeight) → F.Selection → Prop} {i : Ix p S} {h : Fin 2}
    (hpub : PubIx hG P lab Ou i h)
    (hO : ∀ index selected, Ou index selected → Ou' index selected) :
    PubIx hG P lab Ou' i h := by
  rcases i with b | i
  · cases b with
    | wprf key t =>
      obtain ⟨digit, hu, hd, hz⟩ := hpub
      exact ⟨digit, hu.mono hO, hd, hz⟩
    | step key i position =>
      obtain ⟨digit, hu, hd, hz⟩ := hpub
      exact ⟨digit, hu.mono hO, hd, hz⟩
    | wpk key => exact ⟨hpub.1, hpub.2.imp id fun h => h.mono hO⟩
    | enc key c => trivial
    | node layer tree z index => exact ⟨hpub.1, hpub.2.imp id fun h => h.mono hO⟩
    | spine s => trivial
    | sur height => trivial
  · refine hG.public_mono _ _ i h (fun tree leaf selected ho => ?_) hpub
    obtain ⟨index, ho, ht, hl⟩ := ho
    exact ⟨index, hO _ _ ho, ht, hl⟩

/-! ### The chains -/

/-- The value of a chain of a key at a position is public exactly if the key is on the path of an
opened index and the position is not below its digit. -/
theorem chainAtom_pub_iff (hp : p.Valid) (key : KeyAt p) (i : Fin p.chains) {position : ℕ}
    (hposition : position ≤ p.chainLength - 1) :
    (chainAtom p key i position : Atom (Ix p S)).Pub (PubIx hG P lab Ou) ↔
      ∃ digit, UsedKey Ou key ∧ digitsOf lab key = some digit ∧ digit i ≤ position := by
  have heven := hp.chains_even
  have hi := i.isLt
  cases position with
  | zero =>
    have hlt : i.val / 2 < p.chains / 2 := by omega
    have hidx : 2 * (i.val / 2) + (if i.val % 2 = 0 then (0 : Fin 2) else 1).val = i.val := by
      split <;> simp <;> omega
    simp only [chainAtom, dif_pos hlt, Atom.Pub, PubIx]
    constructor
    · rintro ⟨digit, hu, hd, hlt', hz⟩
      refine ⟨digit, hu, hd, ?_⟩
      have : (⟨2 * (i.val / 2) + (if i.val % 2 = 0 then (0 : Fin 2) else 1).val, hlt'⟩ :
          Fin p.chains) = i := Fin.ext hidx
      rw [this] at hz
      omega
    · rintro ⟨digit, hu, hd, hz⟩
      refine ⟨digit, hu, hd, by omega, ?_⟩
      have : (⟨2 * (i.val / 2) + (if i.val % 2 = 0 then (0 : Fin 2) else 1).val, by omega⟩ :
          Fin p.chains) = i := Fin.ext hidx
      rw [this]
      omega
  | succ q =>
    have hlt : q < p.chainLength - 1 := by omega
    simp only [chainAtom, dif_pos hlt, Atom.Pub, PubIx]

/-! ### The trees -/

/-- A node of a tree, or a leaf, is public exactly if it is not in the top layer outside the
kept subtree, and below the top layer its tree is on the path of an opened index. -/
theorem nodeAtom_pub_iff {layer tree : ℕ} (hlayer : layer < p.layers)
    (htree : tree < 2 ^ p.treeBits layer) {height index : ℕ}
    (hheight : height ≤ p.nodeHeight layer)
    (hindex : index < 2 ^ (p.layerHeight layer - height)) :
    (nodeAtom p layer tree height index : Atom (Ix p S)).Pub (PubIx hG P lab Ou) ↔
      ¬ (layer + 1 = p.layers ∧
        index / 2 ^ (p.keptTopHeight - height) ≠ Merkle.keptPosition p P) ∧
      (layer + 1 = p.layers ∨ UsedTree Ou layer tree) := by
  cases height with
  | zero =>
    have hlive : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧
        index < 2 ^ p.layerHeight layer := ⟨hlayer, htree, hindex⟩
    simp only [nodeAtom, leafAtom, dif_pos hlive, Atom.Pub, PubIx, HNode.OffKept, Nat.sub_zero]
  | succ z =>
    have hlive : layer < p.layers ∧ tree < 2 ^ p.treeBits layer ∧ z < p.nodeHeight layer ∧
        index < 2 ^ (p.layerHeight layer - (z + 1)) := ⟨hlayer, htree, by omega, hindex⟩
    simp only [nodeAtom, dif_pos hlive, Atom.Pub, PubIx, HNode.OffKept]

/-- A key on the path of an index that lands is not outside the kept subtree. -/
theorem not_offKept_of_used (hp : p.Valid)
    (hland : ∀ index selected, Ou index selected → Merkle.Landed p P index.val) {key : KeyAt p}
    (hused : UsedKey Ou key) : ¬ HNode.OffKept P (.wpk key) := by
  obtain ⟨index, selected, ho, hk⟩ := hused
  rintro ⟨htop, hne⟩
  refine hne ?_
  have hleaf : key.leaf.val = leafAt p index.val key.layer.val :=
    congrArg (fun k : KeyAt p => k.leaf.val) hk.symm
  rw [hleaf, leafAt_top p hp htop index.isLt]
  exact hland index selected ho

/-! ### Closed -/

/-- **A node whose payload is made of public parts has a public label.** The payload may be the
one under another parameter. -/
theorem pubIx_closed (hp : p.Valid)
    (hland : ∀ index selected, Ou index selected → Merkle.Landed p P index.val) (P' : Digest)
    (i : Ix p S) (hatoms : ∀ atom ∈ ixAtoms p S P' i, atom.Pub (PubIx hG P lab Ou)) (h : Fin 2) :
    PubIx hG P lab Ou i h := by
  rcases i with b | i
  · cases b with
    | wprf key t => exact absurd (hatoms .seed (by simp [ixAtoms, HNode.atoms])) (by simp [Atom.Pub])
    | sur height => exact absurd (hatoms .seed (by simp [ixAtoms, HNode.atoms])) (by simp [Atom.Pub])
    | enc key c => trivial
    | spine s => trivial
    | step key i position =>
      have hmem := hatoms (chainAtom p key i position.val) (by simp [ixAtoms, HNode.atoms])
      obtain ⟨digit, hu, hd, hle⟩ :=
        (chainAtom_pub_iff hG hp key i (by have := position.isLt; omega)).mp hmem
      exact ⟨digit, hu, hd, by omega⟩
    | wpk key =>
      have hmem := hatoms (chainAtom p key ⟨0, hp.chains_pos⟩ (p.chainLength - 1)) (by
        simp only [ixAtoms, HNode.atoms]
        exact List.mem_ofFn.mpr ⟨⟨0, hp.chains_pos⟩, rfl⟩)
      obtain ⟨digit, hu, -, -⟩ := (chainAtom_pub_iff hG hp key _ le_rfl).mp hmem
      exact ⟨not_offKept_of_used hp hland hu, Or.inr hu.usedTree⟩
    | node layer tree z index =>
      have hz := z.isLt
      have hle := hp.nodeHeight_le layer.val
      have hidx := index.isLt
      have hmem := hatoms (nodeAtom p layer.val tree.val z.val (2 * index.val))
        (by simp [ixAtoms, HNode.atoms])
      have hsub : p.layerHeight layer.val - z.val = (p.layerHeight layer.val - (z.val + 1)) + 1 := by
        omega
      have hchild := (nodeAtom_pub_iff hG layer.isLt tree.isLt (by omega) (by
        rw [hsub, pow_succ]
        omega)).mp hmem
      refine ⟨?_, hchild.2⟩
      rintro ⟨htop, hne⟩
      refine hchild.1 ⟨htop, ?_⟩
      have hk : z.val < p.keptTopHeight := lt_of_lt_of_eq hz (Params.nodeHeight_top htop)
      have hsub' : p.keptTopHeight - z.val = (p.keptTopHeight - (z.val + 1)) + 1 := by omega
      rw [hsub', pow_succ, Nat.mul_comm (2 ^ _) 2,
        Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
      exact hne
  · refine hG.public_closed _ i (fun atom hatom => ?_) h
    have hmem := hatoms (atom.map Sum.inr) (List.mem_map.mpr ⟨atom, hatom, rfl⟩)
    cases atom with
    | half j h' => exact hmem
    | seed => exact hmem
    | const value => trivial

end Key

/-! ## The public coordinates of a table -/

section Table

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}

/-- The indices that the game opened for a user. -/
def openedOf (O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)) (u : Fin N) :
    Fin (2 ^ p.totalHeight) → F.Selection → Prop :=
  fun index selected => (u, index, selected) ∈ O

/-- **The public coordinates of a table** when the game opened the indices `O`: no seed, the
parameters, the randomizers, and the public halves of the keys. -/
def PubT (hG : S.Guards hF Snd) (T : (hypertree hp S).Table N)
    (O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)) : (hypertree hp S).Coord N → Prop
  | .inl _ => False
  | .inr ((_, .inl d), _) => d = 0
  | .inr ((u, .inr (.inl i)), h) =>
    PubIx hG (Layout.param T u) (Layout.labs T u) (openedOf O u) i h
  | .inr ((_, .inr (.inr _)), _) => True

variable (hG : S.Guards hF Snd) {T : (hypertree hp S).Table N}
  {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}

theorem PubT.mono {O' : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}
    (hO : ∀ e ∈ O, e ∈ O') (c : (hypertree hp S).Coord N) (h : PubT hG T O c) :
    PubT hG T O' c := by
  rcases c with u | ⟨⟨u, (d | i | m)⟩, h'⟩
  · exact h
  · exact h
  · exact PubIx.mono hG h fun index selected ho => hO _ ho
  · trivial

/-- The parts of the payload of a node of a user, among the coordinates of its input. -/
theorem mem_ins_of_half {u : Fin N} {i j : Ix p S} {h : Fin 2} (T' : (hypertree hp S).Table N)
    (hmem : Atom.half j h ∈ ixAtoms p S (Layout.param T' u) i) :
    Layout.halfC (Layout.twNode (L := hypertree hp S) u j) h ∈
      (hypertree hp S).ins N T' (Layout.twNode u i) := by
  change _ ∈ Layout.halfC (Layout.paramNode u) 0 ::
    ((atomReads (ixAtoms p S (Layout.param T' u) i)).map fun jh =>
      Layout.halfC (Layout.twNode (L := hypertree hp S) u jh.1) jh.2) ++ _
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨(j, h), ?_, rfl⟩))
  exact mem_atomReads.mpr hmem

theorem mem_ins_of_seed {u : Fin N} {i : Ix p S} (T' : (hypertree hp S).Table N)
    (hmem : Atom.seed ∈ ixAtoms p S (Layout.param T' u) i) :
    Layout.seedC u ∈ (hypertree hp S).ins N T' (Layout.twNode u i) := by
  change _ ∈ Layout.halfC (Layout.paramNode u) 0 ::
    ((atomReads (ixAtoms p S (Layout.param T' u) i)).map fun jh =>
      Layout.halfC (Layout.twNode (L := hypertree hp S) u jh.1) jh.2) ++
      (if decide (Atom.seed ∈ ixAtoms p S (Layout.param T' u) i) = true then [Layout.seedC u]
        else [])
  refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
  rw [if_pos (decide_eq_true hmem)]
  exact List.mem_singleton_self _

/-- If the coordinates of the input of a node are public, the parts of its payload are. -/
theorem atoms_pub_of_ins {u : Fin N} {i : Ix p S} (T' : (hypertree hp S).Table N)
    (hins : ∀ c ∈ (hypertree hp S).ins N T' (Layout.twNode u i), PubT hG T O c) :
    ∀ atom ∈ ixAtoms p S (Layout.param T' u) i,
      atom.Pub (PubIx hG (Layout.param T u) (Layout.labs T u) (openedOf O u)) := by
  intro atom hatom
  cases atom with
  | half j h => exact hins _ (mem_ins_of_half T' hatom)
  | seed => exact hins _ (mem_ins_of_seed T' hatom)
  | const value => trivial

/-- **The public coordinates are closed** when every opened index lands in the kept subtree of
its user. -/
theorem closed_pubT (hland : ∀ e ∈ O, Merkle.Landed p (Layout.param T e.1) e.2.1.val) :
    Closed ((hypertree hp S).builder N).graph (PubT hG T O) := by
  refine Builder.closed_graph _ fun T' b hins c hc => ?_
  obtain ⟨u, (d | i | m)⟩ := b
  · exact absurd (hins (Layout.seedC u) (List.mem_singleton_self _)) (fun h => h)
  · have hpub := pubIx_closed hG hp (fun index selected ho => hland _ ho) (Layout.param T' u) i
      (atoms_pub_of_ins hG T' hins)
    change c ∈ [Layout.halfC _ 0, Layout.halfC _ 1] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hpub 0
    · exact hpub 1
  · change c ∈ [Layout.halfC _ 0, Layout.halfC _ 1] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> trivial

/-- With a sound simulator, unless a guess at a hidden value was right: a node of a user whose
payload has a part that is not public was not answered. -/
theorem hit_of_logged {s : State Bytes HashOutput}
    {hs : HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput}
    (hsound : Sound ((hypertree hp S).builder N).graph T (PubT hG T O) s hs) {u : Fin N}
    {i : Ix p S} {y : HashOutput}
    (hlog : s.log ((hypertree hp S).build N T (Layout.twNode u i)) = some y)
    {atom : Atom (Ix p S)} (hatom : atom ∈ ixAtoms p S (Layout.param T u) i)
    (hno : ¬ atom.Pub (PubIx hG (Layout.param T u) (Layout.labs T u) (openedOf O u))) :
    hs.hit = true := by
  rcases Builder.public_of_sound ((hypertree hp S).builder N) hsound
    (b := Layout.twNode u i) hlog with hhit | hpub
  · exact hhit
  · exact absurd (atoms_pub_of_ins hG (u := u) (i := i) T hpub atom hatom) hno

end Table

end Sphincs.LeanSphincs
