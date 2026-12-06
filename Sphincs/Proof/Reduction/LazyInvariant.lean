import Sphincs.Proof.Reduction.LazyKeys

/-!
# What the game with the lazy table keeps true

With the lazy table the revealed values are all there is: the invariant of the game speaks
about them and about the answers of the random oracle, not about a table.

* The random oracle was asked for logged inputs only, so its answer to a new input is fresh.
* The parameters of the users are revealed and different.
* Under every table that has the revealed values, the revealed coordinates are public.
* The encodings of a key are revealed in the order of the search of its counter: an encoding is
  revealed only when the search is over (`Searched`), by a first valid encoding or by none
  among all counters. The keys on the path of an opened index have a first valid encoding.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}

/-! ## The search of a counter -/

/-- The search of the counter of a key is over: a first valid encoding is revealed, or the
encodings with all counters are revealed and none is valid. -/
def Searched (known : ∀ c, Option ((hypertree hp S).Val N c)) (u : Fin N) (key : KeyAt p) :
    Prop :=
  (∃ c d, FirstValid known u key c d) ∨
    ∀ k < WotsC.counterLimit, ∃ d' : Digest,
      known (encC u key (BitVec.ofNat 32 k)) = some d' ∧ validDigits p d' = none

theorem FirstValid.mono {known known' : ∀ c, Option ((hypertree hp S).Val N c)} {u : Fin N}
    {key : KeyAt p} {c : Counter} {d : Digest} (h : FirstValid known u key c d)
    (hle : KnownLE known known') : FirstValid known' u key c d :=
  ⟨hle _ _ h.1, h.2.1, fun k hk => by
    obtain ⟨d', hd', hv⟩ := h.2.2 k hk
    exact ⟨d', hle _ _ hd', hv⟩⟩

theorem Searched.mono {known known' : ∀ c, Option ((hypertree hp S).Val N c)} {u : Fin N}
    {key : KeyAt p} (h : Searched known u key) (hle : KnownLE known known') :
    Searched known' u key := by
  rcases h with ⟨c, d, h⟩ | h
  · exact Or.inl ⟨c, d, h.mono hle⟩
  · refine Or.inr fun k hk => ?_
    obtain ⟨d', hd', hv⟩ := h k hk
    exact ⟨d', hle _ _ hd', hv⟩

/-! ## Keys on the path of an index -/

/-- The key of its layer on the path of an index, from its tree and its leaf. -/
theorem keyOn_eq {key : KeyAt p} {index : ℕ} (hindex : index < 2 ^ p.totalHeight)
    (htree : treeAt p index key.layer.val = key.tree.val)
    (hleaf : leafAt p index key.layer.val = key.leaf.val) :
    keyOn index hindex key.layer = key := by
  obtain ⟨layer, ⟨tree, ht⟩, ⟨leaf, hl⟩⟩ := key
  dsimp only at htree hleaf
  subst htree hleaf
  rfl

/-- A key above the bottom layer is on the path of every index whose path goes through the tree
below it. -/
theorem keyOn_eq_of_treeAt {key : KeyAt p} (hlayer : key.layer.val ≠ 0) {index : ℕ}
    (hindex : index < 2 ^ p.totalHeight)
    (h : treeAt p index (key.layer.val - 1) =
      2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val) :
    keyOn index hindex key.layer = key := by
  have hlt := key.layer.isLt
  have hleaf := key.leaf.isLt
  have hbelow : p.heightBelow (key.layer.val - 1) + p.layerHeight (key.layer.val - 1) =
      p.heightBelow key.layer.val := by
    unfold Params.heightBelow Params.layerHeight
    rw [if_neg (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, key.layer.val = j + 1 := ⟨key.layer.val - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel, Nat.mul_succ]
  rw [treeAt, hbelow] at h
  refine keyOn_eq hindex ?_ ?_
  · rw [treeAt, pow_add, ← Nat.div_div_eq_div_mul, h, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hleaf, Nat.add_zero]
  · rw [leafAt, h, Nat.mul_add_mod, Nat.mod_eq_of_lt hleaf]

theorem Params.Valid.heights_le (hp : p.Valid) {j : ℕ} (hj : j < p.layers) :
    p.heightBelow j + p.layerHeight j ≤ p.totalHeight := by
  by_cases htop : j + 1 = p.layers
  · exact (hp.top_heights htop).le
  · unfold Params.heightBelow Params.layerHeight
    rw [if_neg htop, ← Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (by omega)).trans hp.lower_le

/-! ## The invariant of the simulator -/

/-- **What the simulator with the lazy table keeps true** when the game opened the indices
`O`. -/
structure KInv (hG : S.Guards hF Snd) (pk : Fin N → PublicKey)
    (O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)) (z : SimState hp S N) : Prop where
  /-- The random oracle was asked for logged inputs only. -/
  fresh : Fresh z
  /-- The parameters of the users are revealed and different. -/
  params : Layout.KnownParams pk z.2.known
  /-- Under every table that has the revealed values, the revealed coordinates are public. -/
  priv : ∀ T : (hypertree hp S).Table N, KnownT T z.2.known → Private (PubT hG T O) z.2.known
  /-- Every opened index lands in the kept subtree of its user. -/
  landed : ∀ e ∈ O, Merkle.Landed p (pk e.1).parameter e.2.1.val
  /-- The keys on the path of an opened index have a first valid encoding. -/
  searched : ∀ e ∈ O, ∀ j : Fin p.layers,
    ∃ c d, FirstValid z.2.known e.1 (keyOn e.2.1.val e.2.1.isLt j) c d
  /-- An encoding is revealed only when the search of the counter of its key is over. -/
  enc : ∀ u key c, (z.2.known (encC u key c)).isSome = true → Searched z.2.known u key

variable {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}
  {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)} {z : SimState hp S N}

/-- The parameter of a user under a table that has the revealed values. -/
theorem KInv.param_eq (h : KInv hG pk O z) {T : (hypertree hp S).Table N}
    (hT : KnownT T z.2.known) (u : Fin N) : Layout.param T u = (pk u).parameter :=
  (hT _ _ (h.params.params u)).symm

/-- **An encoding whose payload is revealed belongs to a key whose search is over.** The payload
is the key of the instance of the key, public only once the instance is opened, or the root of
the tree below the key, public only once the tree is on the path of an opened index. -/
theorem KInv.searched_of_ins (h : KInv hG pk O z)
    {T₀ : (hypertree hp S).Table N} {u : Fin N} {key : KeyAt p} {c : Counter}
    (hins : ∀ c' ∈ (hypertree hp S).ins N T₀ (Layout.twNode u (.inl (.enc key c))),
      (z.2.known c').isSome = true) : Searched z.2.known u key := by
  have hT : KnownT (Hidden.overlay z.2.known fun _ => default) z.2.known := knownT_overlay _ _
  have hpub := atoms_pub_of_ins hG (T := Hidden.overlay z.2.known fun _ => default) (O := O) T₀
    fun c' hc' => h.priv _ hT c' (hins c' hc')
  by_cases hlayer : key.layer.val = 0
  · have hkeys : ∀ jh ∈ S.keyHalves
        ⟨key.tree.val, key.tree.isLt.trans_eq (congrArg (fun j => 2 ^ p.treeBits j) hlayer)⟩
        ⟨key.leaf.val, key.leaf.isLt.trans_eq (congrArg (fun j => 2 ^ p.layerHeight j) hlayer)⟩,
        hG.Public (instOpened (openedOf O u)) jh.1 jh.2 := by
      intro jh hjh
      refine hpub (.half (.inr jh.1) jh.2) ?_
      simp only [ixAtoms, HNode.atoms, messageAtoms, dif_pos hlayer, List.mem_append,
        List.mem_map]
      exact Or.inl ⟨jh, hjh, rfl⟩
    obtain ⟨selected, index, hO, htree, hleaf⟩ := hG.opened_of_public _ _ _ hkeys
    have hkey : keyOn index.val index.isLt key.layer = key :=
      keyOn_eq index.isLt ((congrArg (treeAt p index.val) hlayer).trans htree)
        ((congrArg (leafAt p index.val) hlayer).trans hleaf)
    obtain ⟨c', d, hfv⟩ := h.searched (u, index, selected) hO key.layer
    rw [hkey] at hfv
    exact Or.inl ⟨c', d, hfv⟩
  · have hlt := key.layer.isLt
    have hatom := hpub (nodeAtom p (key.layer.val - 1)
      (2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val)
      (p.layerHeight (key.layer.val - 1)) 0) (by
        simp only [ixAtoms, HNode.atoms, messageAtoms, dif_neg hlayer, List.mem_append,
          List.mem_singleton]
        exact Or.inl trivial)
    have htree : 2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val <
        2 ^ p.treeBits (key.layer.val - 1) := by
      have h1 := key.tree.isLt
      have h2 := key.leaf.isLt
      have h3 := hp.heights_le hlt
      have hbits : p.treeBits (key.layer.val - 1) =
          p.layerHeight key.layer.val + p.treeBits key.layer.val := by
        unfold Params.treeBits Params.heightBelow
        rw [show p.layerHeight (key.layer.val - 1) = p.lowerHeight from by
          unfold Params.layerHeight
          rw [if_neg (by omega)]]
        obtain ⟨j, hj⟩ : ∃ j, key.layer.val = j + 1 := ⟨key.layer.val - 1, by omega⟩
        unfold Params.heightBelow at h3
        rw [hj] at h3 ⊢
        rw [Nat.add_sub_cancel, Nat.mul_succ] at *
        omega
      rw [hbits, pow_add]
      calc 2 ^ p.layerHeight key.layer.val * key.tree.val + key.leaf.val
          < 2 ^ p.layerHeight key.layer.val * key.tree.val + 2 ^ p.layerHeight key.layer.val := by
            omega
        _ = 2 ^ p.layerHeight key.layer.val * (key.tree.val + 1) := by ring
        _ ≤ 2 ^ p.layerHeight key.layer.val * 2 ^ p.treeBits key.layer.val :=
            Nat.mul_le_mul_left _ h1
    have hused := ((nodeAtom_pub_iff hG (by omega) htree
      (Params.nodeHeight_lower (by omega)).ge (by simp)).mp hatom).2
    rcases hused with htop | ⟨index, selected, hO, hindex⟩
    · omega
    · have hkey := keyOn_eq_of_treeAt hlayer index.isLt hindex
      obtain ⟨c', d, hfv⟩ := h.searched (u, index, selected) hO key.layer
      rw [hkey] at hfv
      exact Or.inl ⟨c', d, hfv⟩

/-! ## Hash calls and samples -/

/-- **A hash call keeps the invariant.** The label of an encoding is revealed by a hash call
only when its payload is revealed, so the search of the counter of its key is over. -/
theorem KInv.hash (h : KInv hG pk O z) (x : Bytes) {w : HashOutput × SimState hp S N}
    (hw : w ∈ support ((lazyHash (keyGraph hp S N) x).run z)) : KInv hG pk O w.2 := by
  have hle : KnownLE z.2.known w.2.2.known :=
    knownLE_of_mem_lazySim (keyGraph hp S N) (.inl (.inr x)) hw
  refine ⟨fresh_of_mem_lazyHash _ h.fresh hw, h.params.mono hle, fun T hT => ?_, h.landed,
    fun e he j => ?_, fun u key c hc => ?_⟩
  · have hT' := hT.of_le hle
    refine private_of_mem_lazyHash (closed_pubT hG fun e he => ?_) (h.priv T hT') hw
    rw [h.param_eq hT']
    exact h.landed e he
  · obtain ⟨c, d, hfv⟩ := h.searched e he j
    exact ⟨c, d, hfv.mono hle⟩
  · rcases known_of_mem_lazyHash _ hw hc with hold | ⟨b, hfind, hmem⟩
    · exact (h.enc u key c hold).mono hle
    · obtain ⟨T₀, -, hins⟩ := Builder.build_of_findL _ hfind
      have hb : b = Layout.twNode (L := hypertree hp S) u (.inl (.enc key c)) := by
        have hmem' : encC u key c ∈ [Layout.halfC b 0, Layout.halfC b 1] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
        rcases hmem' with h' | h' <;> exact (Prod.mk.inj (Sum.inr.inj h')).1.symm
      subst hb
      exact (h.searched_of_ins (T₀ := T₀) fun c' hc' => by rw [hins c' hc']; rfl).mono hle

/-- A sample keeps the invariant. -/
theorem KInv.sample (h : KInv hG pk O z) (n : ℕ) {w : Fin (n + 1) × SimState hp S N}
    (hw : w ∈ support ((lazySample (keyGraph hp S N) n).run z)) : KInv hG pk O w.2 := by
  have hfresh := fresh_of_mem_lazySample _ h.fresh hw
  rw [lazySample_run] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨r, -, rfl⟩ := hw
  exact ⟨hfresh, h.params, h.priv, h.landed, h.searched, h.enc⟩

/-- **A program with hash calls only keeps the invariant**, lets the log grow, and returns its
value under every hash function that extends the log. -/
theorem KInv.trace (h : KInv hG pk O z) {α : Type} {x : OracleComp OracleWorld α} {y : Det α}
    (hxy : Agrees x y) {r : α × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld x)).run z)) :
    KInv hG pk O r.2 ∧ (∀ x' y', z.1.log x' = some y' → r.2.1.log x' = some y') ∧
      ∀ H : HashFun, (∀ x' y', r.2.1.log x' = some y' → H x' = y') →
        r.1 = eval H y ∧ ∀ input ∈ log H y, (r.2.1.log input).isSome = true := by
  rw [simulateQ_liftWorld] at hr
  have hstep : ∀ input (s : SimState hp S N), KInv hG pk O s →
      ∀ r : HashOutput × SimState hp S N,
        r ∈ support ((lazyGame (hp := hp) (N := N) hF (.inl (.inr input))).run s) →
        KInv hG pk O r.2 ∧ (∀ x' y', s.1.log x' = some y' → r.2.1.log x' = some y') ∧
          (True → True ∧ r.2.1.log input = some r.1) := by
    intro input s hs r hr
    rw [lazyGame_hash] at hr
    exact ⟨hs.hash input hr, (log_of_mem_lazyHash (keyGraph hp S N) hr).1,
      fun _ => ⟨trivial, (log_of_mem_lazyHash (keyGraph hp S N) hr).2⟩⟩
  obtain ⟨h1, h2, h3⟩ := hxy.trace (fun t => lazyGame (hp := hp) (N := N) hF (.inl t))
    (KInv hG pk O) (fun s => s.1.log) (fun _ => True) hstep h hr
  exact ⟨h1, h2, (h3 trivial).2⟩

/-! ## The encodings among the coordinates of a signature -/

theorem chainAtom_ne_enc (key : KeyAt p) (i : Fin p.chains) (position : ℕ) (key' : KeyAt p)
    (c : Counter) (h : Fin 2) :
    (chainAtom p key i position : Atom (Ix p S)) ≠ .half (.inl (.enc key' c)) h := by
  cases position with
  | zero =>
    rw [chainAtom]
    split <;> simp [noAtom]
  | succ n =>
    rw [chainAtom]
    split <;> simp [noAtom]

theorem nodeAtom_ne_enc (layer tree z index : ℕ) (key' : KeyAt p) (c : Counter) (h : Fin 2) :
    (nodeAtom p layer tree z index : Atom (Ix p S)) ≠ .half (.inl (.enc key' c)) h := by
  cases z with
  | zero =>
    rw [nodeAtom, leafAtom]
    split <;> simp [noAtom]
  | succ z =>
    rw [nodeAtom]
    split <;> simp [noAtom]

theorem spineAtom_ne_enc (P : Digest) (s : ℕ) (key' : KeyAt p) (c : Counter) (h : Fin 2) :
    (spineAtom p P s : Atom (Ix p S)) ≠ .half (.inl (.enc key' c)) h := by
  cases s with
  | zero =>
    rw [spineAtom]
    exact nodeAtom_ne_enc _ _ _ _ _ _ _
  | succ s =>
    rw [spineAtom]
    split <;> simp [noAtom]

theorem pathAtom_ne_enc (layer tree leaf z : ℕ) (key' : KeyAt p) (c : Counter) (h : Fin 2) :
    (pathAtom layer tree leaf z : Atom (Ix p S)) ≠ .half (.inl (.enc key' c)) h := by
  unfold pathAtom
  split
  · unfold surAtom
    split <;> simp [noAtom]
  · exact nodeAtom_ne_enc _ _ _ _ _ _ _

/-- The coordinate of an encoding determines its user, its key and its counter. -/
theorem encC_inj {u u' : Fin N} {key key' : KeyAt p} {c c' : Counter}
    (h : encC (hp := hp) (S := S) u key c = encC u' key' c') : u = u' ∧ key = key' ∧ c = c' := by
  obtain ⟨h1, -⟩ := Prod.mk.inj (Sum.inr.inj h)
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h3))
  injection h4 with h5 h6
  exact ⟨h2, h5, h6⟩

/-- An encoding among the coordinates of a part of a key is that part. -/
theorem enc_of_mem_atomCoords {u u' : Fin N} {key : KeyAt p} {c : Counter}
    {atom : Atom (Ix p S)} (h : encC u' key c ∈ atomCoords (hp := hp) u atom) :
    atom = .half (.inl (.enc key c)) 0 := by
  cases atom with
  | half i h' =>
    simp only [atomCoords, List.mem_singleton] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
    obtain ⟨-, h3⟩ := Prod.mk.inj h1
    obtain rfl := Sum.inl.inj (Sum.inr.inj h3)
    obtain rfl := h2
    rfl
  | seed => simp [atomCoords] at h
  | const value => simp [atomCoords] at h

/-- The search of a counter reveals encodings of its key only. -/
theorem of_mem_searchCoords (T : (hypertree hp S).Table N) (u : Fin N) (key : KeyAt p) :
    ∀ (attempts counter : ℕ) (c' : (hypertree hp S).Coord N),
      c' ∈ searchCoords T u key attempts counter → ∃ k, c' = encC u key (BitVec.ofNat 32 k)
  | 0, _, c', h => by simp [searchCoords] at h
  | attempts + 1, counter, c', h => by
    rw [searchCoords, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact ⟨counter, rfl⟩
    · cases hv : encDigits (Layout.labs T u) key (BitVec.ofNat 32 counter) with
      | some d => simp [hv] at h
      | none =>
        simp only [hv] at h
        exact of_mem_searchCoords T u key attempts (counter + 1) c' h

/-- **The encodings that the tail of a signature reveals** are revealed by the searches of the
counters. -/
theorem enc_mem_search_of_mem_tailCoords {T : (hypertree hp S).Table N} {u u' : Fin N}
    {index : Fin (2 ^ p.totalHeight)} {selected : F.Selection} {key : KeyAt p} {c : Counter}
    (h : encC u' key c ∈ tailCoords hF T u index selected) :
    encC u' key c ∈ (List.ofFn fun j : Fin p.layers =>
      searchCoords T u (keyOn index.val index.isLt j) WotsC.counterLimit 0).flatten := by
  unfold tailCoords at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact h
  · exfalso
    cases hall : allSome fun j => encSearch (encDigits (Layout.labs T u)
        (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
    | none => simp [hall] at h
    | some found =>
      simp only [hall, List.append_nil, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨jh, -, hjh⟩ := List.mem_map.mp h
        have h1 := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hjh)).1).2
        cases Sum.inl.inj (Sum.inr.inj h1)
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
        unfold layerCoords at hcl
        simp only [List.append_nil, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hcl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact chainAtom_ne_enc _ _ _ _ _ _ (enc_of_mem_atomCoords hcl)
        · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hcl
          obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hl
          exact pathAtom_ne_enc _ _ _ _ _ _ _ (enc_of_mem_atomCoords hcl)

/-- The encodings that the tail of a signature reveals are those of the keys on the path of its
index. -/
theorem enc_of_mem_tailCoords {T : (hypertree hp S).Table N} {u u' : Fin N}
    {index : Fin (2 ^ p.totalHeight)} {selected : F.Selection} {key : KeyAt p} {c : Counter}
    (h : encC u' key c ∈ tailCoords hF T u index selected) :
    u' = u ∧ ∃ j, key = keyOn index.val index.isLt j := by
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp (enc_mem_search_of_mem_tailCoords h)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨k, hk⟩ := of_mem_searchCoords T u _ _ _ _ hcl
  obtain ⟨h1, h2, -⟩ := encC_inj hk
  exact ⟨h1, j, h2⟩

/-! ## The search of a counter -/

/-- A search that finds no counter: no encoding is valid. -/
theorem encSearch_eq_none (valid : Counter → Option (Fin p.chains → ℕ)) :
    ∀ (attempts counter : ℕ), encSearch valid attempts counter = none →
      ∀ k, counter ≤ k → k < counter + attempts → valid (BitVec.ofNat 32 k) = none
  | 0, _, _, k, h1, h2 => by omega
  | attempts + 1, counter, h, k, h1, h2 => by
    rw [encSearch] at h
    cases hv : valid (BitVec.ofNat 32 counter) with
    | some d => simp [hv] at h
    | none =>
      simp only [hv] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hv
      · exact encSearch_eq_none valid attempts (counter + 1) h k hlt (by omega)

variable {known : ∀ c, Option ((hypertree hp S).Val N c)} {T : (hypertree hp S).Table N}
  {u : Fin N} {key : KeyAt p}

/-- The search of the counter of a key, when what it reveals has the values of a table: the
encoding with the counter that it finds is the first valid one. -/
theorem firstValid_of_encSearch {c : Counter} {digit : Fin p.chains → ℕ}
    (hsearch : encSearch (encDigits (Layout.labs T u) key) WotsC.counterLimit 0 =
      some (c, digit))
    (hknown : ∀ c' ∈ searchCoords T u key WotsC.counterLimit 0, known c' = some (T c')) :
    FirstValid known u key c (T (encC u key c)) := by
  obtain ⟨k0, -, hk0, rfl, hvalid, hbelow⟩ := encSearch_spec _ _ _ hsearch
  have hk0' : (BitVec.ofNat 32 k0).toNat = k0 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [WotsC.counterLimit] using hk0)
  have hmem : ∀ k ≤ k0,
      encC u key (BitVec.ofNat 32 k) ∈ searchCoords T u key WotsC.counterLimit 0 :=
    fun k hk => mem_searchCoords T u key _ 0 k (Nat.zero_le _) (by omega)
      fun k' _ hk' => hbelow k' (Nat.zero_le _) (by omega)
  refine ⟨hknown _ (hmem k0 le_rfl), ?_, fun k hk => ?_⟩
  · rw [validDigits_enc, hvalid]
    rfl
  · rw [hk0'] at hk
    exact ⟨_, hknown _ (hmem k hk.le), by
      rw [validDigits_enc]
      exact hbelow k (Nat.zero_le _) hk⟩

/-- When what the search of the counter of a key reveals is revealed, the search is over. -/
theorem searched_of_searchCoords
    (hknown : ∀ c' ∈ searchCoords T u key WotsC.counterLimit 0, known c' = some (T c')) :
    Searched known u key := by
  cases hsearch : encSearch (encDigits (Layout.labs T u) key) WotsC.counterLimit 0 with
  | some found =>
    exact Or.inl ⟨found.1, _, firstValid_of_encSearch (digit := found.2) hsearch hknown⟩
  | none =>
    refine Or.inr fun k hk => ?_
    have hnone := encSearch_eq_none _ _ _ hsearch
    have hmem : encC u key (BitVec.ofNat 32 k) ∈ searchCoords T u key WotsC.counterLimit 0 :=
      mem_searchCoords T u key _ 0 k (Nat.zero_le _) (by omega)
        fun k' _ hk' => hnone k' (Nat.zero_le _) (by omega)
    exact ⟨_, hknown _ hmem, by
      rw [validDigits_enc]
      exact hnone k (Nat.zero_le _) (by omega)⟩

/-! ## The queries to the keys -/

omit known T u key in
/-- The walk of the randomizers of a message keeps the invariant. -/
theorem KInv.walk (h : KInv hG pk O z) (u : Fin N) (message : Message)
    {w : (Digest × Digest) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message)).run z)) :
    KInv hG pk O w.2 := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hw₁ := of_mem_lazy_revealWalk hw hT₁
  have hlog : w.2.1 = z.1 := congrArg (fun a => a.2.1) hw₁
  have hst : w.2.2 = revealAllT T₁ (walkCoords u message) z.2 := congrArg (fun a => a.2.2) hw₁
  refine ⟨fun x hx => ?_, h.params.mono hle, fun T hT => ?_, h.landed, fun e he j => ?_,
    fun u' key c hc => ?_⟩
  · rw [hlog] at hx
    rw [hst, revealAllT_base]
    exact h.fresh x hx
  · have hstT : w.2.2 = revealAllT T (walkCoords u message) z.2 :=
      congrArg (fun a => a.2.2) (of_mem_lazy_revealWalk hw hT)
    intro c hc
    rw [hstT] at hc
    rcases isSome_known_revealAllT T _ _ c hc with hold | hmem
    · exact h.priv T (hT.of_le hle) c hold
    · exact pub_walkCoords hG u message c hmem
  · obtain ⟨c, d, hfv⟩ := h.searched e he j
    exact ⟨c, d, hfv.mono hle⟩
  · have hc' := hc
    rw [hst] at hc'
    rcases isSome_known_revealAllT T₁ _ _ _ hc' with hold | hmem
    · exact (h.enc u' key c hold).mono hle
    · exfalso
      unfold walkCoords at hmem
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h' | h' <;> cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h')).1).2

omit known T u key in
/-- **The tail of a signature keeps the invariant**: its index is opened when the tail is
there. The searches of the counters of the keys on its path are over, by a first valid encoding
when the tail is there. -/
theorem KInv.tail (h : KInv hG pk O z) (u : Fin N) (index : Fin (2 ^ p.totalHeight))
    (selected : F.Selection) (hland : Merkle.Landed p (pk u).parameter index.val)
    {w : Tail p F × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (revealTail hF u index selected)).run z)) :
    KInv hG pk (O ++ (w.1.map fun _ => (u, index, selected)).toList) w.2 := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hw₁ := of_mem_lazy_revealTail hw hT₁
  have hlog : w.2.1 = z.1 := congrArg (fun a => a.2.1) hw₁
  have hst : w.2.2 = revealAllT T₁ (tailCoords hF T₁ u index selected) z.2 :=
    congrArg (fun a => a.2.2) hw₁
  have hval : w.1 = tableTail hF T₁ u index selected := congrArg Prod.fst hw₁
  have hsub : ∀ e ∈ O, e ∈ O ++ (w.1.map fun _ => (u, index, selected)).toList :=
    fun e he => List.mem_append_left _ he
  have hnew : ∀ e ∈ O ++ (w.1.map fun _ => (u, index, selected)).toList,
      e ∈ O ∨ (e = (u, index, selected) ∧ w.1.isSome = true) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl he
    · cases hw1 : w.1 with
      | none =>
        rw [hw1] at he
        simp at he
      | some t =>
        rw [hw1] at he
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at he
        exact Or.inr ⟨he, rfl⟩
  have hknown : ∀ c ∈ tailCoords hF T₁ u index selected, w.2.2.known c = some (T₁ c) := by
    intro c hc
    rw [hst]
    exact revealAllT_known_of_mem (hT₁.of_le hle) hc
  have hsearch : ∀ j, ∀ c ∈ searchCoords T₁ u (keyOn index.val index.isLt j)
      WotsC.counterLimit 0, w.2.2.known c = some (T₁ c) := by
    intro j c hc
    refine hknown c ?_
    unfold tailCoords
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hc⟩)
  refine ⟨fun x hx => ?_, h.params.mono hle, fun T hT => ?_, fun e he => ?_, fun e he j => ?_,
    fun u' key c hc => ?_⟩
  · rw [hlog] at hx
    rw [hst, revealAllT_base]
    exact h.fresh x hx
  · have hwT := of_mem_lazy_revealTail hw hT
    have hstT : w.2.2 = revealAllT T (tailCoords hF T u index selected) z.2 :=
      congrArg (fun a => a.2.2) hwT
    have hvalT : w.1 = tableTail hF T u index selected := congrArg Prod.fst hwT
    have hT' := hT.of_le hle
    intro c hc
    rw [hstT] at hc
    rcases isSome_known_revealAllT T _ _ c hc with hold | hmem
    · exact PubT.mono hG hsub c (h.priv T hT' c hold)
    · refine pub_tailCoords hG hp (fun hsome => ⟨?_, ?_⟩) c hmem
      · rw [h.param_eq hT']
        exact hland
      · refine List.mem_append_right _ ?_
        rw [hvalT]
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
        rw [ht]
        simp
  · rcases hnew e he with he | ⟨rfl, -⟩
    · exact h.landed e he
    · exact hland
  · rcases hnew e he with he | ⟨rfl, hsome⟩
    · obtain ⟨c, d, hfv⟩ := h.searched e he j
      exact ⟨c, d, hfv.mono hle⟩
    · rw [hval, tableTail_eq] at hsome
      cases hall : allSome fun j => encSearch (encDigits (Layout.labs T₁ u)
          (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
      | none =>
        rw [hall] at hsome
        simp at hsome
      | some found =>
        exact ⟨(found j).1, _, firstValid_of_encSearch (T := T₁) (digit := (found j).2)
          (allSome_eq_some.mp hall j) (hsearch j)⟩
  · have hc' := hc
    rw [hst] at hc'
    rcases isSome_known_revealAllT T₁ _ _ _ hc' with hold | hmem
    · exact (h.enc u' key c hold).mono hle
    · obtain ⟨rfl, j, rfl⟩ := enc_of_mem_tailCoords hmem
      exact searched_of_searchCoords (T := T₁) (hsearch j)

omit known T u key in
/-- **A signature of the game keeps the invariant**: the index of its digest lands, and it is
opened when the signature is there. -/
theorem KInv.signVia (h : KInv hG pk O z) (u : Fin N) (message : Message)
    {r : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame hF) (signVia hp (pk u) u message)).run z)) :
    KInv hG pk (O ++ (r.1.map fun s => (u, s.2)).toList) r.2 := by
  unfold LeanSphincs.signVia at hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨r1, hr1, hr⟩ := hr
  -- the walk of the randomizers
  have hwalk : simulateQ (lazyGame (hp := hp) hF) (askWalk u message) =
      simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message) := simulateQ_spec_query _ _
  rw [hwalk] at hr1
  have h1 := h.walk u message hr1
  -- the search for a randomizer
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨found, z2⟩, hr2, hr⟩ := hr
  obtain ⟨h2, hlog2, hval2⟩ := h1.trace (agrees_grind p _ _ _ _ _) hr2
  cases found with
  | none =>
    dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simpa using h2
  | some randomizer =>
    dsimp only at hr
    -- the digest
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨digest, z3⟩, hr3, hr⟩ := hr
    obtain ⟨h3, hlog3, hval3⟩ := h2.trace (MessageDigest.agrees_digest p F _ _ _) hr3
    dsimp only at hr
    -- the tail
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r4, hr4, hr⟩ := hr
    have htail : simulateQ (lazyGame (hp := hp) hF) (askTail u
        ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
        (MessageDigest.selection p F digest)) =
        simulateQ (lazySim (keyGraph hp S N)) (revealTail hF u
          ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
          (MessageDigest.selection p F digest)) :=
      simulateQ_spec_query _ _
    rw [htail] at hr4
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    -- the index of the digest lands
    have hland : Merkle.Landed p (pk u).parameter (MessageDigest.index p digest) := by
      have hext : ∀ x' y', z3.1.log x' = some y' → logFun z3.1.log x' = y' :=
        fun x' y' hxy => logFun_of_some hxy
      have hg := (hval2 (logFun z3.1.log) fun x' y' hxy => hext x' y' (hlog3 x' y' hxy)).1
      have hd : digest = eval (logFun z3.1.log) (MessageDigest.digest p F (pk u) message
          randomizer) := (hval3 (logFun z3.1.log) hext).1
      have hl := eval_grind_some (H := logFun z3.1.log) (p := p)
        (SecretKey.ofPublic (pk u)) message _ _ _ hg.symm
      rw [hd, index_eval_digest (logFun z3.1.log) p F hp]
      exact hl
    have h4 := h3.tail u ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
      (MessageDigest.selection p F digest) hland hr4
    dsimp only
    rw [Option.map_map]
    exact h4

/-! ## The game -/

omit known T u key

/-- **What the game with the lazy table keeps true**: the invariant of the simulator, for the
indices that the game opened. -/
def LInv (hG : S.Guards hF Snd) (pk : Fin N → PublicKey)
    (s : GameState p F N × SimState hp S N) : Prop :=
  KInv hG pk s.1.opened s.2

/-- The hash calls and the samples of the adversary and of the verification keep the
invariant. -/
theorem preservesInv_lazyWorld (qH : ℕ) :
    QueryImpl.PreservesInv (lazyWorld (hp := hp) (N := N) hF qH) (LInv hG pk) := by
  rintro (n | x) ⟨g, z⟩ h out hout
  · rw [lazyWorld_sample_run, support_map] at hout
    obtain ⟨w, hw, rfl⟩ := hout
    exact KInv.sample h n hw
  · rw [lazyWorld_hash_run] at hout
    by_cases hlt : g.hashes < qH
    · rw [if_pos hlt, support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      exact KInv.hash h x hw
    · rw [if_neg hlt, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h

/-- **Every query of the adversary keeps the invariant.** -/
theorem preservesInv_lazyStack (qH r : ℕ) :
    QueryImpl.PreservesInv (lazyStack (hp := hp) (N := N) hF qH r pk) (LInv hG pk) := by
  rintro (t | request) ⟨g, z⟩ h out hout
  · exact preservesInv_lazyWorld (hG := hG) qH t (g, z) h out hout
  · rw [lazyStack_sign_run] at hout
    cases hans : g.answer request with
    | some answer =>
      rw [hans] at hout
      dsimp only at hout
      rw [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h
    | none =>
      rw [hans] at hout
      dsimp only at hout
      by_cases hlt : g.requests request.user < r
      · rw [if_pos hlt, support_map] at hout
        obtain ⟨w, hw, rfl⟩ := hout
        exact KInv.signVia h request.user request.message hw
      · rw [if_neg hlt, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h

/-- **The invariant holds once the public keys are revealed**, when the public keys of the
users are different. -/
theorem kinv_start {w : (Fin N → PublicKey) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (sequenceFin N fun u => revealPublicKey u)).run
        ((State.init : State Bytes HashOutput), Hidden.State.init ∅)))
    (hinj : Function.Injective w.1) : KInv hG w.1 [] w.2 := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hinit : ∀ T : (hypertree hp S).Table N,
      KnownT T (Hidden.State.init (κ := (hypertree hp S).Coord N)
        (R := (hypertree hp S).Val N) (∅ : Eager.Cache Bytes HashOutput)).known :=
    fun T c v hcv => absurd hcv (by simp [Hidden.State.init])
  have hw₁ := of_mem_lazy_publicKeys hw hT₁
  have hst : w.2.2 = revealAllT T₁ (List.ofFn fun u => pkCoords T₁ u).flatten
      (Hidden.State.init ∅) := congrArg (fun a => a.2.2) hw₁
  have hval : w.1 = fun u => tablePublicKey T₁ u := congrArg Prod.fst hw₁
  have hmemT : ∀ (T : (hypertree hp S).Table N) c,
      c ∈ (List.ofFn fun u => pkCoords T u).flatten → ∃ u, c ∈ pkCoords T u := by
    intro T c hc
    obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hcs
    exact ⟨u, hc⟩
  refine ⟨fun x hx => ?_, ⟨hinj, fun u => ?_⟩, fun T hT => ?_,
    fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil,
    fun u key c hc => ?_⟩
  · rw [hst, revealAllT_base]
    rfl
  · have hmem : Layout.halfC (Layout.paramNode u) 0 ∈
        (List.ofFn fun u => pkCoords T₁ u).flatten := by
      refine List.mem_flatten.mpr ⟨pkCoords T₁ u, List.mem_ofFn.mpr ⟨u, rfl⟩, ?_⟩
      unfold pkCoords
      simp
    rw [hst, revealAllT_known_of_mem (hinit T₁) hmem, hval]
    rfl
  · have hstT : w.2.2 = revealAllT T (List.ofFn fun u => pkCoords T u).flatten
        (Hidden.State.init ∅) := congrArg (fun a => a.2.2) (of_mem_lazy_publicKeys hw hT)
    intro c hc
    rw [hstT] at hc
    rcases isSome_known_revealAllT T _ _ c hc with hold | hmem
    · exact absurd hold (by simp [Hidden.State.init])
    · obtain ⟨u, hu⟩ := hmemT T c hmem
      exact pub_pkCoords hG hp u c hu
  · exfalso
    rw [hst] at hc
    rcases isSome_known_revealAllT T₁ _ _ _ hc with hold | hmem
    · exact absurd hold (by simp [Hidden.State.init])
    · obtain ⟨u', hu'⟩ := hmemT T₁ _ hmem
      unfold pkCoords at hu'
      rw [List.append_nil, List.mem_append, List.mem_singleton] at hu'
      rcases hu' with h' | h'
      · cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h')).1).2
      · exact spineAtom_ne_enc _ _ _ _ _ (enc_of_mem_atomCoords h')

end Sphincs.LeanSphincs
