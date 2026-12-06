import Sphincs.Proof.Reduction.Public

/-!
# What the queries to the keys reveal

The programs of `Reduction/Translate.lean` that answer the queries to the keys only reveal values
of the table (`RevealsT`). This file lists the coordinates that each of them reveals, and shows
that these are public (`PubT`): for the tail of a signature, once its index is among the opened
ones and lands in the kept subtree.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden

/-! ## Sequences of reveals -/

section Sequence

variable {κ : Type} {R : κ → Type} {ι D Rng : Type} [DecidableEq κ] [∀ c, DecidableEq (R c)]
  [∀ c, Fintype (R c)] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)]
  {G : Graph κ R ι D Rng} {T : ∀ c, R c}

/-- A program that reveals, then one that reveals. -/
theorem RevealsT.bind' {α β : Type} {X : Prog D Rng κ R α} {f : α → Prog D Rng κ R β} {a : α}
    {b : β} {cs cs' cs'' : List κ} (hx : RevealsT G T X a cs) (hf : RevealsT G T (f a) b cs')
    (h : cs'' = cs ++ cs') : RevealsT G T (X >>= f) b cs'' :=
  h ▸ hx.bind hf

theorem RevealsT.sequenceFin {α : Type} : ∀ (size : ℕ) {f : Fin size → Prog D Rng κ R α}
    {v : Fin size → α} {cs : Fin size → List κ}, (∀ i, RevealsT G T (f i) (v i) (cs i)) →
    RevealsT G T (sequenceFin size f) v (List.ofFn cs).flatten
  | 0, f, v, cs, _ => by
    rw [LeanSphincs.sequenceFin]
    exact (RevealsT.pure Fin.elim0).congr (funext fun i => i.elim0) (by simp)
  | size + 1, f, v, cs, h => by
    rw [LeanSphincs.sequenceFin]
    have hrest := RevealsT.sequenceFin size fun i => h i.succ
    refine RevealsT.congr (RevealsT.bind' (h 0) (RevealsT.bind' hrest (RevealsT.pure _) rfl) rfl)
      ?_ ?_
    · exact funext fun i => Fin.cases rfl (fun _ => rfl) i
    · rw [List.ofFn_succ, List.flatten_cons, List.append_nil]

theorem RevealsT.sequenceOption_some : ∀ {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → Prog D Rng κ R (Option (α i))} {v : (i : Fin size) → α i}
    {cs : Fin size → List κ}, (∀ i, RevealsT G T (f i) (some (v i)) (cs i)) →
    RevealsT G T (sequenceOption f) (some v) (List.ofFn cs).flatten
  | 0, α, f, v, cs, _ => by
    rw [LeanSphincs.sequenceOption]
    exact (RevealsT.pure _).congr (congrArg some (funext fun i => i.elim0)) (by simp)
  | size + 1, α, f, v, cs, h => by
    rw [LeanSphincs.sequenceOption]
    have hrest := RevealsT.sequenceOption_some fun i => h i.succ
    refine RevealsT.congr (RevealsT.bind' (h 0) (RevealsT.bind' hrest (RevealsT.pure _) rfl) rfl)
      ?_ ?_
    · exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    · rw [List.ofFn_succ, List.flatten_cons, List.append_nil]

end Sequence

/-! ## The first valid counter -/

section Search

variable {p : Params}

/-- What the search of a counter returns: the first counter with a valid encoding. -/
theorem encSearch_spec (valid : Counter → Option (Fin p.chains → ℕ)) :
    ∀ (attempts counter : ℕ) {c : Counter} {digit : Fin p.chains → ℕ},
      encSearch valid attempts counter = some (c, digit) →
      ∃ k, counter ≤ k ∧ k < counter + attempts ∧ c = BitVec.ofNat 32 k ∧
        valid c = some digit ∧
        ∀ k', counter ≤ k' → k' < k → valid (BitVec.ofNat 32 k') = none
  | 0, _, _, _, h => by simp [encSearch] at h
  | attempts + 1, counter, c, digit, h => by
    rw [encSearch] at h
    cases hv : valid (BitVec.ofNat 32 counter) with
    | some d =>
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨counter, le_rfl, by omega, rfl, hv, fun k' h1 h2 => by omega⟩
    | none =>
      simp only [hv] at h
      obtain ⟨k, hk1, hk2, hc, hval, hbelow⟩ := encSearch_spec valid attempts (counter + 1) h
      refine ⟨k, by omega, by omega, hc, hval, fun k' h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hv
      · exact hbelow k' hlt h2

end Search

/-! ## The coordinates -/

section Coords

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

variable (hp S N) in
/-- The hash structure of `N` keys. -/
noncomputable abbrev keyGraph :
    Graph ((hypertree hp S).Coord N) ((hypertree hp S).Val N) ((hypertree hp S).Node N) Bytes
      HashOutput :=
  ((hypertree hp S).builder N).graph

/-- The coordinate of the encoding of a key with a counter. -/
noncomputable abbrev encC (u : Fin N) (key : KeyAt p) (counter : Counter) :
    (hypertree hp S).Coord N :=
  Layout.halfC (Layout.twNode (L := hypertree hp S) u (.inl (.enc key counter))) 0

/-- The coordinate of a part of the key of a user. -/
noncomputable def atomCoords (u : Fin N) : Atom (Ix p S) → List ((hypertree hp S).Coord N)
  | .half i h => [Layout.halfC (Layout.twNode (L := hypertree hp S) u i) h]
  | _ => []

/-- The coordinates of the public key of a user. -/
noncomputable def pkCoords (T : (hypertree hp S).Table N) (u : Fin N) :
    List ((hypertree hp S).Coord N) :=
  [Layout.halfC (Layout.paramNode u) 0] ++
    (atomCoords u (spineAtom p (Layout.param T u) (p.topHeight - p.keptTopHeight)) ++ [])

/-- The coordinates of the walk of the randomizers of a message. -/
noncomputable def walkCoords (u : Fin N) (message : Message) : List ((hypertree hp S).Coord N) :=
  [Layout.halfC (Layout.randNode u message) 0] ++ ([Layout.halfC (Layout.randNode u message) 1] ++ [])

/-- The coordinates that the search of a counter reveals: the encodings up to the first valid
one. -/
noncomputable def searchCoords (T : (hypertree hp S).Table N) (u : Fin N) (key : KeyAt p) :
    ℕ → ℕ → List ((hypertree hp S).Coord N)
  | 0, _ => []
  | attempts + 1, counter =>
    [encC u key (BitVec.ofNat 32 counter)] ++
      match encDigits (Layout.labs T u) key (BitVec.ofNat 32 counter) with
      | some _ => []
      | none => searchCoords T u key attempts (counter + 1)

/-- The coordinates of the signature of a layer. -/
noncomputable def layerCoords (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (j : Fin p.layers)
    (found : Counter × (Fin p.chains → ℕ)) : List ((hypertree hp S).Coord N) :=
  (List.ofFn fun i : Fin p.chains =>
      atomCoords u (chainAtom p (keyOn index.val index.isLt j) i (found.2 i))).flatten ++
    ((List.ofFn fun z : Fin (p.layerHeight j.val) =>
      atomCoords u (pathAtom j.val (treeAt p index.val j.val) (leafAt p index.val j.val)
        z.val)).flatten ++ [])

/-- The coordinates of the tail of a signature: the searches of all layers; the opening and the
layers if every search finds a counter. -/
noncomputable def tailCoords (hF : S.Describes F) (T : (hypertree hp S).Table N) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    List ((hypertree hp S).Coord N) :=
  (List.ofFn fun j : Fin p.layers =>
      searchCoords T u (keyOn index.val index.isLt j) WotsC.counterLimit 0).flatten ++
    match allSome fun j => encSearch (encDigits (Layout.labs T u)
        (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
    | none => []
    | some found => openedCoords hF u index selected ++
        ((List.ofFn fun j => layerCoords u index j (found j)).flatten ++ [])

/-! ## The programs reveal them -/

variable {T : (hypertree hp S).Table N}

theorem revealsT_revealAtom (u : Fin N) (atom : Atom (Ix p S)) :
    RevealsT (keyGraph hp S N) T (revealAtom u atom) (atom.value (Layout.labs T u))
      (atomCoords u atom) := by
  cases atom with
  | half i h => exact (RevealsT.reveal _).congr (Layout.halfAt_lab T _ h).symm rfl
  | seed => exact RevealsT.pure _
  | const value => exact RevealsT.pure _

theorem revealsT_revealPublicKey (u : Fin N) :
    RevealsT (keyGraph hp S N) T (revealPublicKey u) (tablePublicKey T u) (pkCoords T u) := by
  unfold revealPublicKey pkCoords
  refine RevealsT.bind' (RevealsT.reveal _) ?_ rfl
  refine RevealsT.bind' (revealsT_revealAtom u _) ?_ rfl
  exact RevealsT.pure _

theorem revealsT_revealWalk (u : Fin N) (message : Message) :
    RevealsT (keyGraph hp S N) T (revealWalk u message) (tableWalk T u message)
      (walkCoords u message) := by
  unfold revealWalk walkCoords
  refine RevealsT.bind' (RevealsT.reveal _) ?_ rfl
  refine RevealsT.bind' (RevealsT.reveal _) ?_ rfl
  exact RevealsT.pure _

/-- The encoding of a key with a counter is valid, by the table. -/
theorem validDigits_enc (T : (hypertree hp S).Table N) (u : Fin N) (key : KeyAt p)
    (counter : Counter) :
    validDigits p (T (encC u key counter)) = encDigits (Layout.labs T u) key counter := by
  unfold encDigits validDigits
  rw [show firstHalf (Layout.labs T u (.inl (.enc key counter))) = T (encC u key counter) from
    Layout.firstHalf_lab T _]

theorem revealsT_revealSearch (u : Fin N) (key : KeyAt p) : ∀ attempts counter : ℕ,
    RevealsT (keyGraph hp S N) T (revealSearch u key attempts counter)
      (encSearch (encDigits (Layout.labs T u) key) attempts counter)
      (searchCoords T u key attempts counter)
  | 0, _ => RevealsT.pure _
  | attempts + 1, counter => by
    rw [revealSearch, encSearch, searchCoords]
    refine RevealsT.bind' (RevealsT.reveal _) ?_ rfl
    have hd := validDigits_enc T u key (BitVec.ofNat 32 counter)
    cases hv : encDigits (Layout.labs T u) key (BitVec.ofNat 32 counter) with
    | some digit =>
      rw [hv] at hd
      simp only [hd]
      exact RevealsT.pure _
    | none =>
      rw [hv] at hd
      simp only [hd]
      exact revealsT_revealSearch u key attempts (counter + 1)

theorem revealsT_revealLayer (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (j : Fin p.layers)
    (found : Counter × (Fin p.chains → ℕ)) :
    RevealsT (keyGraph hp S N) T (revealLayer u index j found)
      (layerOf (Layout.labs T u) index j found) (layerCoords u index j found) := by
  unfold revealLayer layerCoords
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun i => revealsT_revealAtom u _) ?_ rfl
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun z => revealsT_revealAtom u _) ?_ rfl
  exact RevealsT.pure _

theorem revealsT_revealOpening (hF : S.Describes F) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    RevealsT (keyGraph hp S N) T (revealOpening hF u index selected)
      (hF.opening (Layout.labs T u ∘ Sum.inr) ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
        ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected)
      (openedCoords hF u index selected) := by
  obtain ⟨g, hrun, hin, -⟩ := RevealsT.readAll (G := keyGraph hp S N) (T := T)
    (openedCoords hF u index selected) fun _ => default
  unfold revealOpening
  refine RevealsT.congr (RevealsT.bind' hrun (RevealsT.pure _) (List.append_nil _).symm) ?_ rfl
  refine hF.opening_congr _ _ _ _ _ fun jh hjh => ?_
  change halfAt jh.2 (Layout.lab g (Layout.twNode (L := hypertree hp S) u (.inr jh.1))) =
    halfAt jh.2 (Layout.lab T (Layout.twNode (L := hypertree hp S) u (.inr jh.1)))
  rw [Layout.halfAt_lab, Layout.halfAt_lab]
  exact hin _ (List.mem_map.mpr ⟨jh, hjh, rfl⟩)

/-- The searches of the tail find the counters exactly if the table has a tail. -/
theorem tableTail_eq (hF : S.Describes F) (T : (hypertree hp S).Table N) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    tableTail hF T u index selected =
      (allSome fun j => encSearch (encDigits (Layout.labs T u) (keyOn index.val index.isLt j))
        WotsC.counterLimit 0).map fun found =>
          (hF.opening (Layout.labs T u ∘ Sum.inr) ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
            ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected,
            fun j => layerOf (Layout.labs T u) index j (found j)) := by
  have hmap : (allSome fun j => layerSignature (Layout.labs T u) index.val index.isLt j) =
      (allSome fun j => encSearch (encDigits (Layout.labs T u) (keyOn index.val index.isLt j))
        WotsC.counterLimit 0).map fun found j => layerOf (Layout.labs T u) index j (found j) :=
    allSome_map _ _
  unfold tableTail
  rw [hmap, Option.map_map]
  rfl

theorem revealsT_revealTail (hF : S.Describes F) (u : Fin N) (index : Fin (2 ^ p.totalHeight))
    (selected : F.Selection) :
    RevealsT (keyGraph hp S N) T (revealTail hF u index selected)
      (tableTail hF T u index selected) (tailCoords hF T u index selected) := by
  rw [tableTail_eq]
  unfold revealTail tailCoords
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun j => revealsT_revealSearch u _ _ _) ?_ rfl
  cases allSome fun j => encSearch (encDigits (Layout.labs T u)
      (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
  | none => exact RevealsT.pure _
  | some found =>
    refine RevealsT.bind' (revealsT_revealOpening hF u index selected) ?_ rfl
    refine RevealsT.bind' (RevealsT.sequenceOption_some fun j =>
      (revealsT_revealLayer u index j (found j)).map some) ?_ rfl
    exact RevealsT.pure _

end Coords

/-! ## The coordinates are public -/

section Public

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ} (hG : S.Guards hF Snd)
  {T : (hypertree hp S).Table N} {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}

theorem pub_atomCoords {u : Fin N} {atom : Atom (Ix p S)}
    (h : atom.Pub (PubIx hG (Layout.param T u) (Layout.labs T u) (openedOf O u))) :
    ∀ c ∈ atomCoords (hp := hp) u atom, PubT hG T O c := by
  intro c hc
  cases atom with
  | half i h' =>
    simp only [atomCoords, List.mem_singleton] at hc
    subst hc
    exact h
  | seed => simp [atomCoords] at hc
  | const value => simp [atomCoords] at hc

/-- The spine above the kept subtree is public. -/
theorem spineAtom_pub (hp : p.Valid) {P : Digest} {lab : Ix p S → HashOutput}
    {Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop} (s : ℕ) :
    (spineAtom p P s : Atom (Ix p S)).Pub (PubIx hG P lab Ou) := by
  cases s with
  | zero =>
    have hlayers := hp.layers_pos
    have htop : p.layers - 1 + 1 = p.layers := by omega
    simp only [spineAtom]
    refine (nodeAtom_pub_iff hG (by omega) (by rw [treeBits_top hp htop]; norm_num)
      (by rw [Params.nodeHeight_top htop]) ?_).mpr ⟨?_, Or.inl htop⟩
    · rw [layerHeight_top htop]
      exact keptPosition_lt_pow hp P
    · rintro ⟨-, hne⟩
      exact hne (by rw [Nat.sub_self, pow_zero, Nat.div_one])
  | succ s =>
    simp only [spineAtom]
    split <;> trivial

theorem pub_pkCoords (hp' : p.Valid) (u : Fin N) : ∀ c ∈ pkCoords T u, PubT hG T O c := by
  intro c hc
  unfold pkCoords at hc
  rw [List.append_nil, List.mem_append, List.mem_singleton] at hc
  rcases hc with rfl | hc
  · exact (rfl : (0 : Fin 2) = 0)
  · exact pub_atomCoords hG (spineAtom_pub hG hp' _) c hc

theorem pub_walkCoords (u : Fin N) (message : Message) :
    ∀ c ∈ walkCoords (hp := hp) (S := S) u message, PubT hG T O c := by
  intro c hc
  unfold walkCoords at hc
  simp only [List.append_nil, List.mem_append, List.mem_singleton] at hc
  rcases hc with rfl | rfl <;> trivial

theorem pub_searchCoords (u : Fin N) (key : KeyAt p) : ∀ (attempts counter : ℕ),
    ∀ c ∈ searchCoords T u key attempts counter, PubT hG T O c
  | 0, _, c, hc => by simp [searchCoords] at hc
  | attempts + 1, counter, c, hc => by
    rw [searchCoords, List.mem_append, List.mem_singleton] at hc
    rcases hc with rfl | hc
    · trivial
    · cases hv : encDigits (Layout.labs T u) key (BitVec.ofNat 32 counter) with
      | some d => simp [hv] at hc
      | none =>
        simp only [hv] at hc
        exact pub_searchCoords u key attempts (counter + 1) c hc

/-- The search reveals the encodings up to the first valid one. -/
theorem mem_searchCoords (T : (hypertree hp S).Table N) (u : Fin N) (key : KeyAt p) :
    ∀ (attempts counter k : ℕ), counter ≤ k → k < counter + attempts →
      (∀ k', counter ≤ k' → k' < k →
        encDigits (Layout.labs T u) key (BitVec.ofNat 32 k') = none) →
      encC u key (BitVec.ofNat 32 k) ∈ searchCoords T u key attempts counter
  | 0, counter, k, h1, h2, _ => by omega
  | attempts + 1, counter, k, h1, h2, hbelow => by
    rw [searchCoords, List.mem_append, List.mem_singleton]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ?_
      simp only [hbelow counter le_rfl hlt]
      exact mem_searchCoords T u key attempts (counter + 1) k hlt (by omega)
        fun k' h1' h2' => hbelow k' (by omega) h2'

theorem xor_one_div_two (x : ℕ) : Nat.xor x 1 / 2 = x / 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [sibling_of_even h]
    omega
  · rw [sibling_of_odd h]
    omega

/-- The path of a leaf on the path of an opened index that lands is public. -/
theorem pathAtom_pub (hp : p.Valid) {P : Digest} {lab : Ix p S → HashOutput}
    {Ou : Fin (2 ^ p.totalHeight) → F.Selection → Prop} {index : ℕ}
    (hindex : index < 2 ^ p.totalHeight) (hland : Merkle.Landed p P index)
    {selected : F.Selection} (hO : Ou ⟨index, hindex⟩ selected) (j : Fin p.layers)
    (z : Fin (p.layerHeight j.val)) :
    (pathAtom j.val (treeAt p index j.val) (leafAt p index j.val) z.val : Atom (Ix p S)).Pub
      (PubIx hG P lab Ou) := by
  have hz := z.isLt
  unfold pathAtom
  by_cases htop : j.val + 1 = p.layers ∧ p.keptTopHeight ≤ z.val
  · rw [if_pos htop]
    unfold surAtom
    split <;> trivial
  · rw [if_neg htop]
    refine (nodeAtom_pub_iff hG j.isLt (treeAt_lt hindex j.val) ?_ ?_).mpr ⟨?_, ?_⟩
    · by_cases hl : j.val + 1 = p.layers
      · rw [Params.nodeHeight_top hl]
        have := fun h => htop ⟨hl, h⟩
        omega
      · rw [Params.nodeHeight_lower hl]
        omega
    · have hdiv : leafAt p index j.val / 2 ^ z.val < 2 ^ (p.layerHeight j.val - z.val) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
        have : p.layerHeight j.val - z.val + z.val = p.layerHeight j.val := by omega
        rw [this]
        exact leafAt_lt p index j.val
      exact Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
    · rintro ⟨hj, hne⟩
      have hk : z.val < p.keptTopHeight := by
        have := fun h => htop ⟨hj, h⟩
        omega
      refine hne ?_
      have hsub : p.keptTopHeight - z.val = (p.keptTopHeight - (z.val + 1)) + 1 := by omega
      have hpow : 2 ^ z.val * (2 * 2 ^ (p.keptTopHeight - (z.val + 1))) =
          2 ^ p.keptTopHeight := by
        rw [← Nat.mul_assoc, ← pow_succ, ← pow_add]
        congr 1
        omega
      rw [hsub, pow_succ, Nat.mul_comm (2 ^ _) 2, ← Nat.div_div_eq_div_mul, xor_one_div_two,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hpow, leafAt_top p hp hj hindex]
      exact hland
    · exact Or.inr ⟨⟨index, hindex⟩, selected, hO, rfl⟩

/-- The signature of a layer on the path of an opened index that lands is public. -/
theorem pub_layerCoords (hp' : p.Valid) {u : Fin N} {index : Fin (2 ^ p.totalHeight)}
    {selected : F.Selection} (hland : Merkle.Landed p (Layout.param T u) index.val)
    (hO : (u, index, selected) ∈ O) (j : Fin p.layers) {found : Counter × (Fin p.chains → ℕ)}
    (hfound : encSearch (encDigits (Layout.labs T u) (keyOn index.val index.isLt j))
      WotsC.counterLimit 0 = some found) :
    ∀ c ∈ layerCoords (hp := hp) u index j found, PubT hG T O c := by
  intro c hc
  unfold layerCoords at hc
  rw [List.append_nil, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨k, -, -, -, hval, -⟩ := encSearch_spec _ _ _ (c := found.1) (digit := found.2) hfound
    have hlt := lt_of_encDigits hval i
    refine pub_atomCoords hG ((chainAtom_pub_iff hG hp' _ i (by omega)).mpr
      ⟨found.2, ⟨index, selected, hO, rfl⟩, ?_, le_rfl⟩) c hcl
    unfold digitsOf
    rw [hfound]
    rfl
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hl
    exact pub_atomCoords hG (pathAtom_pub hG hp' index.isLt hland (selected := selected) hO j z)
      c hcl

/-- **The tail of a signature reveals public values only**, once its index lands and is among
the opened ones if the table has the tail. -/
theorem pub_tailCoords (hp' : p.Valid) {u : Fin N} {index : Fin (2 ^ p.totalHeight)}
    {selected : F.Selection}
    (h : (tableTail hF T u index selected).isSome = true →
      Merkle.Landed p (Layout.param T u) index.val ∧ (u, index, selected) ∈ O) :
    ∀ c ∈ tailCoords hF T u index selected, PubT hG T O c := by
  intro c hc
  unfold tailCoords at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact pub_searchCoords hG u _ _ _ c hcl
  · have htail := tableTail_eq hF T u index selected
    cases hall : allSome fun j => encSearch (encDigits (Layout.labs T u)
        (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
    | none => simp [hall] at hc
    | some found =>
      rw [hall] at htail
      obtain ⟨hland, hO⟩ := h (by rw [htail]; rfl)
      simp only [hall, List.append_nil, List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨jh, hjh, rfl⟩ := List.mem_map.mp hc
        exact hG.public_opened _ _ _ selected ⟨index, hO, rfl, rfl⟩ jh hjh
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
        exact pub_layerCoords hG hp' hland hO j (allSome_eq_some.mp hall j) c hcl

/-- A tail that the table has reveals, for every layer, the encodings up to the counter that the
search finds. -/
theorem mem_tailCoords_enc (hF : S.Describes F) (T : (hypertree hp S).Table N) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection)
    {found : (j : Fin p.layers) → Counter × (Fin p.chains → ℕ)}
    (hall : (allSome fun j => encSearch (encDigits (Layout.labs T u)
      (keyOn index.val index.isLt j)) WotsC.counterLimit 0) = some found)
    (j : Fin p.layers) {k : ℕ} (hk : k ≤ (found j).1.toNat) :
    encC u (keyOn index.val index.isLt j) (BitVec.ofNat 32 k) ∈
      tailCoords hF T u index selected := by
  have hfound := allSome_eq_some.mp hall j
  obtain ⟨k0, -, hk0, hc, -, hbelow⟩ := encSearch_spec _ _ _
    (c := (found j).1) (digit := (found j).2) hfound
  have hlimit : k0 < 2 ^ 32 := by simpa [WotsC.counterLimit] using hk0
  have htoNat : (found j).1.toNat = k0 := by
    rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimit]
  unfold tailCoords
  refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩)
  exact mem_searchCoords T u _ _ 0 k (Nat.zero_le _) (by rw [WotsC.counterLimit]; omega)
    fun k' _ hk' => hbelow k' (Nat.zero_le _) (by omega)

end Public

end Sphincs.LeanSphincs
