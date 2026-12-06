import Sphincs.Proof.Reduction.Reveals

/-!
# What a forgery breaks, by the nodes of the key

`Soundness/Events.lean` says what the verification of a forgery breaks in terms of the algorithms
of the key. Under a hash function that answers the nodes of the key by their labels, this file
says it in terms of the nodes:

* what the key hashes is the input of a node whose label a fresh answer must not have
  (`hashed_node`);
* the surrogate of a height is a label, and a node at an address off the spine has a part that
  is never public (`surrogateHit_node`, `offSpine_not_pub`);
* a hidden input is the input of a node with a part that the opened indices do not make public
  (`hidden_node`);
* a signed encoding is the label of the encoding with the first valid counter
  (`encodingCollision_node`).
-/

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim

variable {p : Params} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)} {F : FewTime}
  {H : HashFun} {P : Digest} {seed : Seed} {lab : Ix p S → HashOutput}

/-! ## Payloads -/

/-- The value of a chain of a key at a position. -/
theorem chainValue_eq (hH : KeyLabelled H P seed lab) (key : KeyAt p) (i : Fin p.chains)
    {position : ℕ} (hposition : position ≤ p.chainLength - 1) :
    WotsC.chainValue H p P seed key.layer.val key.tree.val key.leaf.val i position =
      (chainAtom p key i position).value lab := by
  unfold WotsC.chainValue
  rw [(reads_secrets hH key).1]
  have h := (reads_chain hH key i position 0 (by omega)).1
  rwa [Nat.zero_add] at h

/-- The chain ends of a key are the payload of its leaf. -/
theorem ends_payload (hH : KeyLabelled H P seed lab) (key : KeyAt p) :
    (List.ofFn fun i => bytes 16 (WotsC.chainValue H p P seed key.layer.val key.tree.val
      key.leaf.val i (p.chainLength - 1))).flatten =
      payOf (ixAtoms p S P (.inl (.wpk key))) seed lab := by
  change _ = payOf (List.ofFn fun i : Fin p.chains => chainAtom p key i (p.chainLength - 1))
    seed lab
  unfold payOf
  rw [List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [chainValue_eq hH key i le_rfl]
  exact (Atom.eval_of_isValue (isValue_chainAtom key i _) seed lab).symm

/-- The value of a chain at a position is the payload of the step that leaves it. -/
theorem step_payload (hH : KeyLabelled H P seed lab) (key : KeyAt p) (i : Fin p.chains)
    {position : ℕ} (hposition : position < p.chainLength - 1) :
    bytes 16 (WotsC.chainValue H p P seed key.layer.val key.tree.val key.leaf.val i position) =
      payOf (ixAtoms p S P (.inl (.step key i ⟨position, hposition⟩))) seed lab := by
  change _ = payOf [chainAtom p key i position] seed lab
  rw [payOf_singleton, Atom.eval_of_isValue (isValue_chainAtom key i position),
    chainValue_eq hH key i (by omega)]

/-- The children of a node of a tree are its payload. -/
theorem node_payload (hp : p.Valid) (hH : KeyLabelled H P seed lab) {layer tree : ℕ}
    (hlayer : layer < p.layers) (htree : tree < 2 ^ p.treeBits layer) {z i : ℕ}
    (hz : z < p.nodeHeight layer) (hi : i < 2 ^ (p.layerHeight layer - (z + 1))) :
    payOf (ixAtoms p S P (.inl (.node ⟨layer, hlayer⟩ ⟨tree, htree⟩ ⟨z, hz⟩ ⟨i, hi⟩))) seed lab =
      Merkle.pair (eval H (Merkle.node p P seed layer tree z (2 * i)))
        (eval H (Merkle.node p P seed layer tree z (2 * i + 1))) := by
  have hle := hp.nodeHeight_le layer
  have h2 : 2 * i + 1 < 2 ^ (p.layerHeight layer - z) := by
    have : p.layerHeight layer - z = (p.layerHeight layer - (z + 1)) + 1 := by omega
    rw [this, pow_succ]
    omega
  change payOf [nodeAtom p layer tree z (2 * i), nodeAtom p layer tree z (2 * i + 1)] seed lab = _
  rw [payOf_pair, Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
    Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
    (reads_nodeAtom hp hH hlayer htree z (2 * i) (by omega) (by omega)).1,
    (reads_nodeAtom hp hH hlayer htree z (2 * i + 1) (by omega) h2).1]
  rfl

/-- The children of a node of the spine are its payload. -/
theorem spine_payload (hp : p.Valid) (hH : KeyLabelled H P seed lab) {s : ℕ}
    (hs : s < p.topHeight - p.keptTopHeight) :
    payOf (ixAtoms p S P (.inl (.spine ⟨s, hs⟩))) seed lab =
      Merkle.pair
        (Merkle.topNode H p P seed (p.keptTopHeight + s)
          (2 * (Merkle.keptPosition p P / 2 ^ s / 2)))
        (Merkle.topNode H p P seed (p.keptTopHeight + s)
          (2 * (Merkle.keptPosition p P / 2 ^ s / 2) + 1)) := by
  have hspine := (reads_spine hp hH s (by omega)).1
  have hsur := (reads_surrogate hH (height := p.keptTopHeight + s) (by omega)).1
  have hsub : p.keptTopHeight + s - p.keptTopHeight = s := by omega
  by_cases hbit : Merkle.keptPosition p P / 2 ^ s % 2 = 0
  · change payOf (HNode.atoms p P (.spine ⟨s, hs⟩)) seed lab = _
    simp only [HNode.atoms, if_pos hbit]
    rw [payOf_pair, Atom.eval_of_isValue (isValue_spineAtom _ _),
      Atom.eval_of_isValue (isValue_surAtom _),
      Merkle.topNode_spine H p P seed (Nat.le_add_right _ _) (by rw [hsub]; omega),
      Merkle.topNode_surrogate H p P seed (Nat.le_add_right _ _) (by rw [hsub]; omega), hsub,
      hspine, hsur]
    rfl
  · change payOf (HNode.atoms p P (.spine ⟨s, hs⟩)) seed lab = _
    simp only [HNode.atoms, if_neg hbit]
    rw [payOf_pair, Atom.eval_of_isValue (isValue_spineAtom _ _),
      Atom.eval_of_isValue (isValue_surAtom _),
      Merkle.topNode_surrogate H p P seed (Nat.le_add_right _ _) (by rw [hsub]; omega),
      Merkle.topNode_spine H p P seed (Nat.le_add_right _ _) (by rw [hsub]; omega), hsub,
      hspine, hsur]
    rfl

/-- What the search of the counter of a key finds, if the key signs. -/
theorem search_of_sign (hH : KeyLabelled H P seed lab) (key : KeyAt p) {counter : Counter}
    {values : Fin p.chains → Digest}
    (h : eval H (WotsC.sign p P seed key.layer.val key.tree.val key.leaf.val
      (payOf (messageAtoms p key) seed lab)) = some (counter, values)) :
    ∃ digit, encSearch (encDigits lab key) WotsC.counterLimit 0 = some (counter, digit) := by
  unfold WotsC.sign at h
  rw [(reads_signFrom hH key WotsC.counterLimit 0).1] at h
  cases hs : encSearch (encDigits lab key) WotsC.counterLimit 0 with
  | none =>
    rw [hs] at h
    simp at h
  | some cd =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨cd.2, by rw [← h.1]⟩

/-- An index is determined by its tree and its leaf in the bottom layer. -/
theorem index_eq_of_instance {index index' : ℕ} (ht : treeAt p index 0 = treeAt p index' 0)
    (hl : leafAt p index 0 = leafAt p index' 0) : index = index' := by
  unfold treeAt leafAt Params.heightBelow at *
  simp only [Nat.mul_zero, Nat.zero_add, pow_zero, Nat.div_one] at ht hl
  rw [← Nat.div_add_mod index (2 ^ p.layerHeight 0),
    ← Nat.div_add_mod index' (2 ^ p.layerHeight 0), ht, hl]

/-! ## What the key hashes -/

variable {hF : S.Describes F} {Snd : F.Sound}

/-- **What a key hashes is the input of a node** whose label a fresh answer under its address
must not have. -/
theorem hashed_node (hp : p.Valid) (hG : S.Guards hF Snd) (hH : KeyLabelled H P seed lab)
    (sk : SecretKey) (hP : sk.publicKey.parameter = P) (hseed : sk.seed = seed)
    {address : Address} {honest : Bytes} (h : Hashed H p F Snd sk address honest) :
    ∃ i : Ix p S, ixAddr p S P i = address ∧ payOf (ixAtoms p S P i) seed lab = honest ∧
      Aimed p S P address i := by
  subst hP hseed
  cases h with
  | lowerNode index j z i hindex hj hz hi =>
    have hlayer : j < p.layers := by omega
    have hnode : p.nodeHeight j = p.layerHeight j := Params.nodeHeight_lower (by omega)
    refine ⟨.inl (.node ⟨j, hlayer⟩ ⟨treeAt p index j, treeAt_lt hindex j⟩
        ⟨z, by show z < p.nodeHeight j; omega⟩ ⟨i, hi⟩),
      rfl, node_payload hp hH hlayer _ _ hi, Or.inl ⟨rfl, ?_⟩⟩
    rintro ⟨htop, -⟩
    change j + 1 = p.layers at htop
    omega
  | topNode j z i hj hz hi hrec =>
    obtain rfl : j = p.layers - 1 := by omega
    have hlayer : p.layers - 1 < p.layers := by omega
    have htree : 0 < 2 ^ p.treeBits (p.layers - 1) := Nat.two_pow_pos _
    have htopH : p.layerHeight (p.layers - 1) = p.topHeight := layerHeight_top hj
    by_cases hzk : z < p.keptTopHeight
    · have hnode : p.nodeHeight (p.layers - 1) = p.keptTopHeight := Params.nodeHeight_top hj
      refine ⟨.inl (.node ⟨p.layers - 1, hlayer⟩ ⟨0, htree⟩
          ⟨z, by show z < p.nodeHeight (p.layers - 1); omega⟩ ⟨i, hi⟩), rfl, ?_,
        Or.inl ⟨rfl, ?_⟩⟩
      · rw [node_payload hp hH hlayer htree _ hi, Merkle.topNode_below H p _ _ _ hzk,
          Merkle.topNode_below H p _ _ _ hzk]
      · rintro ⟨-, hz1, hne⟩
        change z + 1 = p.keptTopHeight at hz1
        change i ≠ _ at hne
        rcases hrec with hlt | ⟨-, hi'⟩
        · omega
        · rw [show z + 1 - p.keptTopHeight = 0 by omega, pow_zero, Nat.div_one] at hi'
          exact hne hi'
    · obtain ⟨s, rfl⟩ : ∃ s, z = p.keptTopHeight + s := ⟨z - p.keptTopHeight, by omega⟩
      have hs : s < p.topHeight - p.keptTopHeight := by omega
      have hi' : i = Merkle.keptPosition p sk.publicKey.parameter / 2 ^ s / 2 := by
        rcases hrec with hlt | ⟨-, hi'⟩
        · omega
        · rw [hi', show p.keptTopHeight + s + 1 - p.keptTopHeight = s + 1 by omega, pow_succ,
            Nat.div_div_eq_div_mul]
      subst hi'
      exact ⟨.inl (.spine ⟨s, hs⟩), rfl, spine_payload hp hH hs, Or.inl ⟨rfl, trivial⟩⟩
  | ends index j hindex hkept =>
    refine ⟨.inl (.wpk (keyOn index hindex j)), rfl, (ends_payload hH _).symm, Or.inl ⟨rfl, ?_⟩⟩
    rintro ⟨htop, hk0, hne⟩
    have := hkept htop
    rw [hk0, pow_zero, Nat.div_one] at this
    exact hne this
  | step index j hindex i position hposition =>
    exact ⟨.inl (.step (keyOn index hindex j) i ⟨position, hposition⟩), rfl,
      (step_payload hH _ i hposition).symm, Or.inl ⟨rfl, trivial⟩⟩
  | fewTime index hindex address payload h =>
    obtain ⟨i, haddr, hpay, haimed⟩ := hG.hashed H _ _ (lab ∘ Sum.inr) hH.inr
      ⟨treeAt p index 0, treeAt_lt hindex 0⟩ ⟨leafAt p index 0, leafAt_lt p index 0⟩ _ _ h
    exact ⟨.inr i, haddr, (payOf_map Sum.inr _ lab (S.atoms i)).trans hpay, ⟨haddr, haimed⟩⟩

/-! ## Surrogates -/

/-- **A hit of a surrogate**: an input at an address off the spine whose answer has the first
half of the label of the surrogate of its height. -/
theorem surrogateHit_node (hp : p.Valid) (hH : KeyLabelled H P seed lab) {inputs : List Bytes}
    (h : SurrogateHit H p P seed inputs) :
    ∃ (a : Address) (payload : Bytes) (height : Fin (p.topHeight + 1)), a.Fits ∧
      OffSpine p P a height.val ∧ (payload.length = 32 ∨ payload.length = p.chains * 16) ∧
      Hashing.tweakableInput P a payload ∈ inputs ∧
      firstHalf (H (Hashing.tweakableInput P a payload)) =
        firstHalf (lab (.inl (.sur height))) := by
  have hsur : ∀ (height : ℕ) (hh : height < p.topHeight + 1),
      eval H (Merkle.surrogate P seed height) = firstHalf (lab (.inl (.sur ⟨height, hh⟩))) := by
    intro height hh
    rw [(reads_surrogate hH hh).1]
    simp only [surAtom, dif_pos hh, Atom.value_half, halfAt_zero]
  have hlayers := hp.layers_le
  have htotal := hp.totalHeight_le
  rcases h with ⟨j, z, i, payload, hj, hz, hi, hk, hne, hlen, hmem, heq⟩ |
    ⟨j, leaf, payload, hj, hleaf, hk0, hne, hlen, hmem, heq⟩
  · obtain rfl : j = p.layers - 1 := by omega
    have hl := hp.layerHeight_le (p.layers - 1)
    have hh : z + 1 < p.topHeight + 1 := by
      rw [layerHeight_top hj] at hz
      omega
    refine ⟨_, payload, ⟨z + 1, hh⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, Or.inl ⟨z, i, rfl, hk, hne, rfl⟩,
      Or.inl hlen, hmem, heq.trans (hsur _ hh)⟩
    · simp only [Merkle.nodeAddress]; omega
    · simp [Merkle.nodeAddress]
    · simp [Merkle.nodeAddress]
    · simp only [Merkle.nodeAddress]; omega
    · exact hi.trans_le (Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le _ _).trans (by omega)))
  · obtain rfl : j = p.layers - 1 := by omega
    have hl := hp.layerHeight_le (p.layers - 1)
    refine ⟨_, payload, ⟨0, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, Or.inr ⟨rfl, hk0, leaf, hne, rfl⟩,
      Or.inr hlen, hmem, heq.trans (hsur _ (by omega))⟩
    · simp only [WotsC.address]; omega
    · simp [WotsC.address]
    · exact hleaf.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp [WotsC.address]
    · simp [WotsC.address]

/-- **A node at an address off the spine has a part that is not public**: it lies in the top
layer outside the kept subtree. -/
theorem offSpine_not_pub (hp : p.Valid) (hG : S.Guards hF Snd)
    {Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop}
    (hland : ∀ index selected, Ou index selected → Merkle.Landed p P index.val) {a : Address}
    {height : ℕ} (hoff : OffSpine p P a height) (i : Ix p S) (hi : ixAddr p S P i = a) :
    ∃ atom ∈ ixAtoms p S P i, ¬ atom.Pub (PubIx hG P lab Ou) := by
  rcases i with b | i
  · rcases hoff with ⟨z, i0, rfl, hk, hne, rfl⟩ | ⟨rfl, hk0, leaf, hne, rfl⟩
    · have hkind := congrArg Address.kind hi
      have hl := congrArg Address.layer hi
      have hc := congrArg Address.chainOrHeight hi
      have hidx := congrArg Address.hashOrIndex hi
      cases b <;>
        try (simp [ixAddr, HNode.addr, WotsC.address, Merkle.nodeAddress] at hkind; done)
      case node layer tree z' index =>
        dsimp only [ixAddr, HNode.addr, Merkle.nodeAddress] at hl hc hidx
        have hlt := layer.isLt
        have htop : layer.val + 1 = p.layers := by omega
        have hz : z'.val < p.keptTopHeight :=
          lt_of_lt_of_eq z'.isLt (Params.nodeHeight_top htop)
        have hle := hp.nodeHeight_le layer.val
        have hzlt := z'.isLt
        have hindex := index.isLt
        rw [show z + 1 - p.keptTopHeight = 0 by omega, pow_zero, Nat.div_one] at hne
        refine ⟨nodeAtom p layer.val tree.val z'.val (2 * index.val),
          by simp [ixAtoms, HNode.atoms], fun hpub => ?_⟩
        have hsub : p.layerHeight layer.val - z'.val =
            (p.layerHeight layer.val - (z'.val + 1)) + 1 := by omega
        have hchild := ((nodeAtom_pub_iff hG layer.isLt tree.isLt (by omega) (by
          rw [hsub, pow_succ]
          omega)).mp hpub).1
        refine hchild ⟨htop, ?_⟩
        rw [show p.keptTopHeight - z'.val = 1 by omega, pow_one,
          Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hidx]
        exact hne
      case spine s =>
        dsimp only [ixAddr, HNode.addr, Merkle.nodeAddress] at hc hidx
        rw [show z + 1 - p.keptTopHeight = s.val + 1 by omega, pow_succ,
          ← Nat.div_div_eq_div_mul] at hne
        exact absurd hidx.symm hne
    · have hkind := congrArg Address.kind hi
      have hl := congrArg Address.layer hi
      have hkp := congrArg Address.keyPair hi
      cases b <;>
        try (simp [ixAddr, HNode.addr, WotsC.address, Merkle.nodeAddress] at hkind; done)
      case wpk key =>
        dsimp only [ixAddr, HNode.addr, WotsC.address] at hl hkp
        have hlt := key.layer.isLt
        refine ⟨chainAtom p key ⟨0, hp.chains_pos⟩ (p.chainLength - 1), ?_, fun hpub => ?_⟩
        · simp only [ixAtoms, HNode.atoms]
          exact List.mem_ofFn.mpr ⟨⟨0, hp.chains_pos⟩, rfl⟩
        · obtain ⟨digit, hu, -, -⟩ := (chainAtom_pub_iff hG hp key _ le_rfl).mp hpub
          refine not_offKept_of_used hp hland hu ⟨by omega, ?_⟩
          rw [hk0, pow_zero, Nat.div_one, hkp]
          exact hne
  · exfalso
    obtain ⟨-, h2, h3, -, -, -⟩ := S.kind_ne i
    have hkind := congrArg Address.kind hi
    rcases hoff with ⟨z, i0, -, -, -, rfl⟩ | ⟨-, -, leaf, -, rfl⟩
    · exact h3 hkind
    · exact h2 hkind

/-! ## Hidden inputs -/

/-- **A hidden input is the input of a node with a part that is not public**, when the opened
indices are those of signatures of the messages. -/
theorem hidden_node (hp : p.Valid) (hG : S.Guards hF Snd) (hH : KeyLabelled H P seed lab)
    (sk : SecretKey) (hP : sk.publicKey.parameter = P) (hseed : sk.seed = seed)
    {signed : List Message} {Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop}
    (hOu : ∀ index selected, Ou index selected →
      ∃ message ∈ signed, signedDigest H p F sk message = some (index.val, selected))
    {address : Address} {payload : Bytes} (h : Hidden H p F Snd sk signed address payload) :
    ∃ i : Ix p S, ixAddr p S P i = address ∧ payOf (ixAtoms p S P i) seed lab = payload ∧
      ∃ atom ∈ ixAtoms p S P i, ¬ atom.Pub (PubIx hG P lab Ou) := by
  subst hP hseed
  cases h with
  | ends index j hindex hunused =>
    refine ⟨.inl (.wpk (keyOn index hindex j)), rfl, (ends_payload hH _).symm,
      chainAtom p (keyOn index hindex j) ⟨0, hp.chains_pos⟩ (p.chainLength - 1), ?_,
      fun hpub => ?_⟩
    · simp only [ixAtoms, HNode.atoms]
      exact List.mem_ofFn.mpr ⟨⟨0, hp.chains_pos⟩, rfl⟩
    · obtain ⟨digit, ⟨idx, sel, ho, hk⟩, -, -⟩ := (chainAtom_pub_iff hG hp _ _ le_rfl).mp hpub
      obtain ⟨message, hm, hd⟩ := hOu idx sel ho
      exact hunused message hm _ hd ⟨congrArg (fun k : KeyAt p => k.tree.val) hk,
        congrArg (fun k : KeyAt p => k.leaf.val) hk⟩
  | step index j hindex i position counter values digit hsign hdigit hposition =>
    have hmsg := (reads_layerMessage hp hF hH sk rfl rfl hindex j).1
    rw [hmsg] at hsign hdigit
    have hdig : encDigits lab (keyOn index hindex j) counter = some digit :=
      (reads_encode hH (keyOn index hindex j) counter).1.symm.trans hdigit
    obtain ⟨d', hs⟩ := search_of_sign hH (keyOn index hindex j) hsign
    obtain ⟨k, -, -, -, hval, -⟩ := encSearch_spec _ _ _ hs
    obtain rfl : d' = digit := Option.some.inj (hval.symm.trans hdig)
    have hlt := lt_of_encDigits hdig i
    have hpos : position < p.chainLength - 1 := by omega
    refine ⟨.inl (.step (keyOn index hindex j) i ⟨position, hpos⟩), rfl,
      (step_payload hH _ i hpos).symm, chainAtom p (keyOn index hindex j) i position,
      by simp [ixAtoms, HNode.atoms], fun hpub => ?_⟩
    obtain ⟨digit', -, hd', hle⟩ := (chainAtom_pub_iff hG hp _ i (by omega)).mp hpub
    unfold digitsOf at hd'
    rw [hs] at hd'
    obtain rfl : d' = digit' := Option.some.inj hd'
    omega
  | fewTime index hindex address payload h =>
    obtain ⟨i, haddr, hpay, atom, hatom, hno⟩ := hG.hidden H _ _ (lab ∘ Sum.inr) hH.inr
      ⟨treeAt p index 0, treeAt_lt hindex 0⟩ ⟨leafAt p index 0, leafAt_lt p index 0⟩ _ _ _ h
      (instOpened Ou) (by
        rintro selected ⟨idx, ho, ht, hl⟩
        obtain ⟨message, hm, hd⟩ := hOu idx selected ho
        obtain rfl : idx.val = index := index_eq_of_instance ht hl
        unfold openedAt
        exact List.mem_filterMap.mpr ⟨message, hm, by simp [hd]⟩)
    refine ⟨.inr i, haddr, (payOf_map Sum.inr _ lab (S.atoms i)).trans hpay,
      atom.map Sum.inr, List.mem_map.mpr ⟨atom, hatom, rfl⟩, fun hpub => hno ?_⟩
    cases atom with
    | half j h' => exact hpub
    | seed => exact hpub
    | const value => trivial

/-! ## Signed encodings -/

/-- **A collision with a signed encoding**: a key on the path of a signature of one of the
messages, the first counter with a valid encoding, and another payload under the address of its
encodings whose hash has the first half of the label of that encoding. -/
theorem encodingCollision_node (hp : p.Valid) (hF : S.Describes F)
    (hH : KeyLabelled H P seed lab) (sk : SecretKey) (hP : sk.publicKey.parameter = P)
    (hseed : sk.seed = seed) {signed : List Message} {inputs : List Bytes}
    (h : EncodingCollision H p F sk signed inputs) :
    ∃ message ∈ signed, ∃ d, signedDigest H p F sk message = some d ∧
      ∃ (hd : d.1 < 2 ^ p.totalHeight) (j : Fin p.layers) (counter : Counter)
        (digit : Fin p.chains → ℕ) (forged : Bytes),
        encSearch (encDigits lab (keyOn d.1 hd j)) WotsC.counterLimit 0 =
          some (counter, digit) ∧
        forged.length ≠ 36 ∧
        forged ≠ payOf (ixAtoms p S P (.inl (.enc (keyOn d.1 hd j) counter))) seed lab ∧
        Hashing.tweakableInput P (ixAddr p S P (.inl (.enc (keyOn d.1 hd j) counter)))
          forged ∈ inputs ∧
        firstHalf (H (Hashing.tweakableInput P
          (ixAddr p S P (.inl (.enc (keyOn d.1 hd j) counter))) forged)) =
          firstHalf (lab (.inl (.enc (keyOn d.1 hd j) counter))) := by
  subst hP hseed
  obtain ⟨message, hm, d, hd, j, counter, values, forged, hsign, hlen, hne, hmem, heq⟩ := h
  have hdlt : d.1 < 2 ^ p.totalHeight := by
    unfold signedDigest at hd
    obtain ⟨signature, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact MessageDigest.index_lt p hp _
  have hmsg := (reads_layerMessage hp hF hH sk rfl rfl hdlt j).1
  rw [hmsg] at hsign hne heq
  obtain ⟨digit, hs⟩ := search_of_sign hH (keyOn d.1 hdlt j) hsign
  have hpay : payOf (ixAtoms p S sk.publicKey.parameter (.inl (.enc (keyOn d.1 hdlt j) counter)))
      sk.seed lab =
      payOf (messageAtoms p (keyOn d.1 hdlt j)) sk.seed lab ++ bytesBE 4 counter.toNat := by
    change payOf (messageAtoms p (keyOn d.1 hdlt j) ++ [.const (bytesBE 4 counter.toNat)])
      sk.seed lab = _
    rw [payOf_append, payOf_singleton]
    rfl
  refine ⟨message, hm, d, hd, hdlt, j, counter, digit, forged, hs, hlen, ?_, hmem, ?_⟩
  · rw [hpay]
    exact hne
  · refine heq.trans ?_
    rw [← hpay]
    exact congrArg firstHalf (hH (.inl (.enc (keyOn d.1 hdlt j) counter)))

end Sphincs.LeanSphincs
