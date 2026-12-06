import Sphincs.Proof.Reduction.Game

/-!
# The keys of a table, by reveals

The two queries to the keys can be answered without secret keys, from the table of the keys: the
walk of the randomizers of a message is the label of its node, and the tail of a signature is
made of halves of labels. `keysImpl` answers them by revealing these halves, and no others: the
search of a counter reveals the encodings up to the first valid one only, and the tail of a
signature that the signer does not find reveals encodings only.

When the reveals are answered by a table, the answers are those that the table says
(`simulateQ_revealWalk`, `simulateQ_revealTail`), which are those of the secret keys of the
table under an oracle that follows it (`Reduction/Keys.lean`).
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden

/-! ## Sequences of computations -/

section Sequence

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem sequenceFin_pure {α : Type} : ∀ (size : ℕ) (v : Fin size → α),
    sequenceFin (m := m) size (fun i => pure (v i)) = pure v
  | 0, v => by
    rw [sequenceFin]
    exact congrArg pure (funext fun i => i.elim0)
  | size + 1, v => by
    rw [sequenceFin, pure_bind, sequenceFin_pure size, pure_bind]
    exact congrArg pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)

theorem sequenceOption_pure : ∀ {size : ℕ} {α : Fin size → Type}
    (v : (i : Fin size) → Option (α i)),
    sequenceOption (m := m) (fun i => pure (v i)) = pure (allSome v)
  | 0, _, _ => rfl
  | size + 1, α, v => by
    rw [sequenceOption, pure_bind, allSome]
    cases v 0 with
    | none => rfl
    | some first =>
      simp only []
      rw [sequenceOption_pure (fun i => v i.succ), pure_bind]
      cases allSome fun i => v i.succ <;> rfl

theorem simulateQ_sequenceFin {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec m)
    {α : Type} : ∀ (size : ℕ) (f : Fin size → OracleComp spec α),
    simulateQ impl (sequenceFin size f) = sequenceFin size fun i => simulateQ impl (f i)
  | 0, _ => rfl
  | size + 1, f => by
    rw [sequenceFin, sequenceFin, simulateQ_bind]
    refine bind_congr fun first => ?_
    rw [simulateQ_bind, simulateQ_sequenceFin impl size]
    exact bind_congr fun rest => simulateQ_pure _ _

theorem simulateQ_sequenceOption {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec m) :
    ∀ {size : ℕ} {α : Fin size → Type} (f : (i : Fin size) → OracleComp spec (Option (α i))),
    simulateQ impl (sequenceOption f) = sequenceOption fun i => simulateQ impl (f i)
  | 0, _, _ => rfl
  | size + 1, α, f => by
    rw [sequenceOption, sequenceOption, simulateQ_bind]
    refine bind_congr fun first => ?_
    cases first with
    | none => exact simulateQ_pure _ _
    | some first =>
      simp only []
      rw [simulateQ_bind, simulateQ_sequenceOption impl fun i => f i.succ]
      refine bind_congr fun rest => ?_
      cases rest <;> exact simulateQ_pure _ _

end Sequence

/-! ## Reveals -/

/-- A reveal is a query to the table. -/
theorem simulateQ_reveal {κ D Rng : Type} {R : κ → Type} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl (World D Rng + Access κ R) m) (c : κ) :
    simulateQ impl (reveal c) = impl (.inr (.inl c)) :=
  simulateQ_spec_query _ _

section Reveal

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

/-- The programs with the random-oracle world and access to the table of `N` keys. -/
abbrev KeyProg (hp : p.Valid) (S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)) (N : ℕ) :=
  Prog Bytes HashOutput ((hypertree hp S).Coord N) ((hypertree hp S).Val N)

/-- Reveal a half of the label of a node. -/
noncomputable def revealHalf (b : (hypertree hp S).Node N) (h : Fin 2) : KeyProg hp S N Digest :=
  reveal (Layout.halfC b h)

/-- Reveal the value of a part of the key of a user. -/
noncomputable def revealAtom (u : Fin N) : Atom (Ix p S) → KeyProg hp S N Digest
  | .half i h => revealHalf (Layout.twNode (L := hypertree hp S) u i) h
  | _ => pure 0

/-- The public key of a user. -/
noncomputable def revealPublicKey (u : Fin N) : KeyProg hp S N PublicKey := do
  let parameter ← revealHalf (Layout.paramNode u) 0
  let root ← revealAtom u (spineAtom p parameter (p.topHeight - p.keptTopHeight))
  return { parameter, root }

/-- The walk of the randomizers of a message of a user. -/
noncomputable def revealWalk (u : Fin N) (message : Message) : KeyProg hp S N (Digest × Digest) := do
  let start ← revealHalf (Layout.randNode u message) 0
  let step ← revealHalf (Layout.randNode u message) 1
  return (start, step ||| 1)

/-- The digits of an encoding, if they sum to `T`. -/
def validDigits (p : Params) (encoding : Digest) : Option (Fin p.chains → ℕ) :=
  if ∑ i, WotsC.digits p encoding i = p.targetSum then some (WotsC.digits p encoding) else none

/-- The search of the counter of a key: reveal the encodings one by one, up to the first valid
one. -/
noncomputable def revealSearch (u : Fin N) (key : KeyAt p) :
    ℕ → ℕ → KeyProg hp S N (Option (Counter × (Fin p.chains → ℕ)))
  | 0, _ => pure none
  | attempts + 1, counter => do
    let encoding ← revealHalf
      (Layout.twNode (L := hypertree hp S) u (.inl (.enc key (BitVec.ofNat 32 counter)))) 0
    match validDigits p encoding with
    | some digit => pure (some (BitVec.ofNat 32 counter, digit))
    | none => revealSearch u key attempts (counter + 1)

/-- The signature of a layer on the path of an index, once its counter and its digits are
found: the values of the chains at the digits, and the path. -/
noncomputable def revealLayer (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (j : Fin p.layers)
    (found : Counter × (Fin p.chains → ℕ)) : KeyProg hp S N (LayerSignature p j) := do
  let chainValues ← sequenceFin p.chains fun i =>
    revealAtom u (chainAtom p (keyOn index.val index.isLt j) i (found.2 i))
  let path ← sequenceFin (p.layerHeight j.val) fun z =>
    revealAtom u (pathAtom j.val (treeAt p index.val j.val) (leafAt p index.val j.val) z.val)
  return { counter := found.1, chainValues, path }

/-- The halves that the opening of a selection is made of. -/
noncomputable def openedCoords (hF : S.Describes F) (u : Fin N) (index : Fin (2 ^ p.totalHeight))
    (selected : F.Selection) : List ((hypertree hp S).Coord N) :=
  (hF.opened ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
    ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected).map fun jh =>
      Layout.halfC (Layout.twNode (L := hypertree hp S) u (.inr jh.1)) jh.2

/-- The opening of a selection in the instance of an index. -/
noncomputable def revealOpening (hF : S.Describes F) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) : KeyProg hp S N F.Opening := do
  let g ← readAll (openedCoords hF u index selected) fun _ => default
  return hF.opening (Layout.labs g u ∘ Sum.inr) ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
    ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected

/-- The tail of a signature of a user: first the searches of the counters of all layers; the
opening and the layers only if every counter is found. -/
noncomputable def revealTail (hF : S.Describes F) (u : Fin N) (index : Fin (2 ^ p.totalHeight))
    (selected : F.Selection) : KeyProg hp S N (Tail p F) := do
  let found ← sequenceFin p.layers fun j =>
    revealSearch u (keyOn index.val index.isLt j) WotsC.counterLimit 0
  match allSome found with
  | none => return none
  | some found => do
    let opening ← revealOpening hF u index selected
    let layers ← sequenceOption fun j => some <$> revealLayer u index j (found j)
    return layers.map fun layers => (opening, layers)

/-- The queries of the game with the keys of the table: those to the keys are answered by
reveals. -/
noncomputable def keysImpl (hF : S.Describes F) : QueryImpl (GameSpec p F N) (KeyProg hp S N)
  | .inl (.inl n) => sample n
  | .inl (.inr x) => oracle x
  | .inr (.inl (u, message)) => revealWalk u message
  | .inr (.inr (u, index, selected)) => revealTail hF u index selected

/-! ## The reveals of a table -/

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (impl : QueryImpl (World Bytes HashOutput + Access ((hypertree hp S).Coord N)
    ((hypertree hp S).Val N)) m)
  {T : (hypertree hp S).Table N}

theorem simulateQ_revealHalf (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c))
    (b : (hypertree hp S).Node N) (h : Fin 2) :
    simulateQ impl (revealHalf b h) = pure (Layout.halfOf T b h) :=
  (simulateQ_reveal impl (Layout.halfC b h)).trans (himpl _)

theorem simulateQ_revealAtom (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c)) (u : Fin N)
    (atom : Atom (Ix p S)) :
    simulateQ impl (revealAtom (hp := hp) u atom) = pure (atom.value (Layout.labs T u)) := by
  cases atom with
  | half i h =>
    rw [revealAtom, simulateQ_revealHalf impl himpl]
    exact congrArg pure (Layout.halfAt_lab T _ h).symm
  | seed => exact simulateQ_pure _ _
  | const value => exact simulateQ_pure _ _

theorem simulateQ_revealPublicKey (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c)) (u : Fin N) :
    simulateQ impl (revealPublicKey (hp := hp) (S := S) u) = pure (tablePublicKey T u) := by
  unfold revealPublicKey
  rw [simulateQ_bind, simulateQ_revealHalf impl himpl, pure_bind, simulateQ_bind,
    simulateQ_revealAtom impl himpl, pure_bind, simulateQ_pure]
  rfl

theorem simulateQ_revealWalk (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c)) (u : Fin N)
    (message : Message) :
    simulateQ impl (revealWalk (hp := hp) (S := S) u message) = pure (tableWalk T u message) := by
  unfold revealWalk
  rw [simulateQ_bind, simulateQ_revealHalf impl himpl, pure_bind, simulateQ_bind,
    simulateQ_revealHalf impl himpl, pure_bind, simulateQ_pure]
  rfl

theorem simulateQ_revealSearch (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c)) (u : Fin N)
    (key : KeyAt p) : ∀ attempts counter : ℕ,
    simulateQ impl (revealSearch (hp := hp) (S := S) u key attempts counter) =
      pure (encSearch (encDigits (Layout.labs T u) key) attempts counter)
  | 0, _ => simulateQ_pure _ _
  | attempts + 1, counter => by
    rw [revealSearch, simulateQ_bind, simulateQ_revealHalf impl himpl, pure_bind, encSearch]
    have hd : encDigits (S := S) (Layout.labs T u) key (BitVec.ofNat 32 counter) =
        validDigits p (Layout.halfOf T (Layout.twNode (L := hypertree hp S) u
          (.inl (.enc key (BitVec.ofNat 32 counter)))) 0) := by
      unfold encDigits validDigits
      rw [show firstHalf (Layout.labs T u (.inl (.enc key (BitVec.ofNat 32 counter)))) =
        Layout.halfOf T (Layout.twNode (L := hypertree hp S) u
          (.inl (.enc key (BitVec.ofNat 32 counter)))) 0 from Layout.firstHalf_lab T _]
    rw [hd]
    cases validDigits p (Layout.halfOf T (Layout.twNode (L := hypertree hp S) u
        (.inl (.enc key (BitVec.ofNat 32 counter)))) 0) with
    | some digit => exact simulateQ_pure _ _
    | none => exact simulateQ_revealSearch himpl u key attempts (counter + 1)

/-- The signature of a layer that the table says, for a counter and digits. -/
noncomputable def layerOf (lab : Ix p S → HashOutput) (index : Fin (2 ^ p.totalHeight))
    (j : Fin p.layers) (found : Counter × (Fin p.chains → ℕ)) : LayerSignature p j where
  counter := found.1
  chainValues := fun i => (chainAtom p (keyOn index.val index.isLt j) i (found.2 i)).value lab
  path := fun z =>
    (pathAtom j.val (treeAt p index.val j.val) (leafAt p index.val j.val) z.val :
      Atom (Ix p S)).value lab

theorem simulateQ_revealLayer (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c)) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (j : Fin p.layers)
    (found : Counter × (Fin p.chains → ℕ)) :
    simulateQ impl (revealLayer (hp := hp) (S := S) u index j found) =
      pure (layerOf (Layout.labs T u) index j found) := by
  unfold revealLayer layerOf
  simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_revealAtom impl himpl,
    sequenceFin_pure, pure_bind, simulateQ_pure]
  rfl

theorem simulateQ_readAll (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c)) :
    ∀ (cs : List ((hypertree hp S).Coord N)) (g : (hypertree hp S).Table N),
    ∃ g' : (hypertree hp S).Table N, simulateQ impl (readAll cs g) = pure g' ∧
      (∀ c ∈ cs, g' c = T c) ∧ ∀ c, c ∉ cs → g' c = g c
  | [], g => ⟨g, simulateQ_pure _ _, fun c hc => absurd hc (by simp), fun _ _ => rfl⟩
  | c :: cs, g => by
    obtain ⟨g', hrun, hin, hout⟩ := simulateQ_readAll himpl cs (Function.update g c (T c))
    refine ⟨g', ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [readAll, simulateQ_bind, simulateQ_reveal, himpl, pure_bind]
      exact hrun
    · by_cases hmem : d ∈ cs
      · exact hin d hmem
      · have hdc : d = c := by simpa [hmem] using hd
        subst hdc
        rw [hout d hmem, Function.update_self]
    · rw [List.mem_cons, not_or] at hd
      rw [hout d hd.2, Function.update_of_ne hd.1]

theorem simulateQ_revealOpening (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c))
    (hF : S.Describes F) (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    simulateQ impl (revealOpening (hp := hp) hF u index selected) =
      pure (hF.opening (Layout.labs T u ∘ Sum.inr) ⟨treeAt p index.val 0, treeAt_lt index.isLt 0⟩
        ⟨leafAt p index.val 0, leafAt_lt p index.val 0⟩ selected) := by
  obtain ⟨g, hrun, hin, -⟩ := simulateQ_readAll impl himpl
    (openedCoords hF u index selected) fun _ => default
  unfold revealOpening
  rw [simulateQ_bind, hrun, pure_bind, simulateQ_pure]
  refine congrArg pure (hF.opening_congr _ _ _ _ _ fun jh hjh => ?_)
  change halfAt jh.2 (Layout.lab g (Layout.twNode (L := hypertree hp S) u (.inr jh.1))) =
    halfAt jh.2 (Layout.lab T (Layout.twNode (L := hypertree hp S) u (.inr jh.1)))
  rw [Layout.halfAt_lab, Layout.halfAt_lab]
  exact hin _ (List.mem_map.mpr ⟨jh, hjh, rfl⟩)

/-- **The tail by reveals is the tail of the table.** -/
theorem simulateQ_revealTail (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c))
    (hF : S.Describes F) (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    simulateQ impl (revealTail (hp := hp) hF u index selected) =
      pure (tableTail hF T u index selected) := by
  have hmap : (allSome fun j => layerSignature (Layout.labs T u) index.val index.isLt j) =
      (allSome fun j => encSearch (encDigits (Layout.labs T u) (keyOn index.val index.isLt j))
        WotsC.counterLimit 0).map fun found j => layerOf (Layout.labs T u) index j (found j) :=
    allSome_map _ _
  unfold revealTail tableTail
  rw [simulateQ_bind, simulateQ_sequenceFin]
  simp only [simulateQ_revealSearch impl himpl]
  rw [sequenceFin_pure, pure_bind, hmap]
  cases allSome fun j => encSearch (encDigits (Layout.labs T u)
      (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
  | none => exact simulateQ_pure _ _
  | some found =>
    simp only [simulateQ_bind, simulateQ_revealOpening impl himpl, pure_bind,
      simulateQ_sequenceOption, simulateQ_map, simulateQ_revealLayer impl himpl, map_pure,
      sequenceOption_pure, allSome_some, simulateQ_pure, Option.map_some]

end Reveal

end Sphincs.LeanSphincs
