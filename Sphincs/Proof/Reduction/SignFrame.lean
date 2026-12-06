import Sphincs.Proof.Reduction.CoverGame

/-!
# A signature of the game, stage by stage

A signature of the game is the walk of the randomizers of its message, the search for a
randomizer whose index lands, the digest, and the tail (`signVia_stages`). This file collects
what the potential of the covered digests needs to know about these stages:

* the walk of the randomizers of a message is revealed by a signature of this message only, so
  it is still hidden when the message is signed for the first time (`Rand`, kept by every query:
  `preservesInv_lazyStack_cinv`);
* a signature asks the random oracle for calls of the digests of its message only
  (`log_of_mem_signVia`);
* when the tail of a signature is not there, its instance is dead (`dead_of_tail_none`).

With the invariant `CInv`, a potential bounds the game as in `Reduction/LazyPotential.lean`
(`expectedValue_lazy_play_le_cinv`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}
  {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}

/-! ## The state of the game after a signing request -/

/-- The state of the game after the answer to a new signing request. -/
def GameState.after (g : GameState p F N) (request : SignRequest Message N)
    (found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)) :
    GameState p F N :=
  { g with
    signed := g.signed ++ [(request, found.map Prod.fst)]
    opened := g.opened ++ (found.map fun s => (request.user, s.2)).toList }

theorem GameState.answer_after (g : GameState p F N) (request : SignRequest Message N)
    (found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection))
    (req : SignRequest Message N) :
    (g.after request found).answer req =
      (g.answer req).or (if request = req then some (found.map Prod.fst) else none) := by
  unfold GameState.answer GameState.after
  dsimp only
  rw [List.find?_append]
  cases hfind : g.signed.find? fun entry => decide (entry.1 = req) with
  | some e => simp
  | none =>
    by_cases h : request = req
    · simp [h]
    · simp [h]

theorem GameState.isSome_answer_after {g : GameState p F N} {request : SignRequest Message N}
    {found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)}
    {req : SignRequest Message N} (h : (g.answer req).isSome = true) :
    ((g.after request found).answer req).isSome = true := by
  rw [GameState.answer_after]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [ha]
  rfl

theorem GameState.isSome_answer_after_self (g : GameState p F N)
    (request : SignRequest Message N)
    (found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)) :
    ((g.after request found).answer request).isSome = true := by
  rw [GameState.answer_after, if_pos rfl]
  cases g.answer request <;> rfl

theorem GameState.answer_after_eq_none {g : GameState p F N} {request : SignRequest Message N}
    {found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)}
    {req : SignRequest Message N} (h : (g.after request found).answer req = none) :
    request ≠ req ∧ g.answer req = none := by
  rw [GameState.answer_after] at h
  cases hg : g.answer req with
  | some a =>
    rw [hg] at h
    exact absurd h (by simp)
  | none =>
    refine ⟨fun heq => ?_, rfl⟩
    rw [hg, if_pos heq] at h
    exact absurd h (by simp)

theorem GameState.requests_after (g : GameState p F N) (request : SignRequest Message N)
    (found : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)) (v : Fin N) :
    (g.after request found).requests v = g.requests v + if request.user = v then 1 else 0 := by
  unfold GameState.requests GameState.after
  dsimp only
  rw [List.countP_append]
  by_cases h : request.user = v <;> simp [h]

/-! ## The coordinates of the randomizers -/

/-- What the tail of a signature reveals are halves of labels of the nodes of the key. -/
theorem tw_of_mem_atomCoords {u : Fin N} {atom : Atom (Ix p S)}
    {c : (hypertree hp S).Coord N} (h : c ∈ atomCoords (hp := hp) u atom) :
    ∃ i h', c = Layout.halfC (Layout.twNode (L := hypertree hp S) u i) h' := by
  cases atom with
  | half i h' => exact ⟨i, h', List.mem_singleton.mp h⟩
  | seed => simp [atomCoords] at h
  | const v => simp [atomCoords] at h

theorem tw_of_mem_tailCoords {T : (hypertree hp S).Table N} {u : Fin N}
    {index : Fin (2 ^ p.totalHeight)} {selected : F.Selection} {c : (hypertree hp S).Coord N}
    (h : c ∈ tailCoords hF T u index selected) :
    ∃ i h', c = Layout.halfC (Layout.twNode (L := hypertree hp S) u i) h' := by
  unfold tailCoords at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcs
    obtain ⟨k, rfl⟩ := of_mem_searchCoords T u _ _ _ c hc
    exact ⟨_, _, rfl⟩
  · cases hall : allSome fun j => encSearch (encDigits (Layout.labs T u)
        (keyOn index.val index.isLt j)) WotsC.counterLimit 0 with
    | none =>
      rw [hall] at h
      simp at h
    | some found =>
      rw [hall] at h
      rcases List.mem_append.mp h with h | h
      · unfold openedCoords at h
        obtain ⟨jh, -, rfl⟩ := List.mem_map.mp h
        exact ⟨_, _, rfl⟩
      · rw [List.append_nil] at h
        obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp h
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcs
        unfold layerCoords at hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨cs', hcs', hc⟩ := List.mem_flatten.mp hc
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs'
          exact tw_of_mem_atomCoords hc
        · rw [List.append_nil] at hc
          obtain ⟨cs', hcs', hc⟩ := List.mem_flatten.mp hc
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs'
          exact tw_of_mem_atomCoords hc

theorem rand_ne_tw (u u' : Fin N) (m : Message) (h h' : Fin 2) (i : (hypertree hp S).Idx) :
    Layout.halfC (Layout.randNode (L := hypertree hp S) u m) h ≠
      Layout.halfC (Layout.twNode u' i) h' := by
  intro heq
  cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).1).2

/-- **A hash call does not reveal the walk of the randomizers of a message**: its input holds
the key of the randomizers, which is never revealed. -/
theorem rand_of_mem_lazyHash {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}
    {z : SimState hp S N} (h : KInv hG pk O z) {x : Bytes} {w : HashOutput × SimState hp S N}
    (hw : w ∈ support ((lazyHash (keyGraph hp S N) x).run z)) {u : Fin N} {m : Message}
    {h' : Fin 2}
    (hc : (w.2.2.known (Layout.halfC (Layout.randNode u m) h')).isSome = true) :
    (z.2.known (Layout.halfC (Layout.randNode u m) h')).isSome = true := by
  rcases known_of_mem_lazyHash _ hw hc with hold | ⟨b, hfind, hmem⟩
  · exact hold
  · exfalso
    obtain ⟨T₀, -, hins⟩ := Builder.build_of_findL _ hfind
    have hb : b = Layout.randNode u m := by
      have hmem' : Layout.halfC (Layout.randNode (L := hypertree hp S) u m) h' ∈
          [Layout.halfC b 0, Layout.halfC b 1] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
      rcases hmem' with e | e <;> exact (Prod.mk.inj (Sum.inr.inj e)).1.symm
    subst hb
    have hprf : (z.2.known (Layout.halfC (Layout.prfNode (L := hypertree hp S) u) 0)).isSome =
        true := by
      rw [hins _ (by
        change _ ∈ [Layout.halfC (Layout.paramNode u) 0, Layout.halfC (Layout.prfNode u) 0,
          Layout.halfC (Layout.prfNode u) 1]
        simp)]
      rfl
    obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ z.2.known :=
      ⟨_, knownT_overlay _ fun _ => default⟩
    have hpub := h.priv T₁ hT₁ _ hprf
    change (1 : Fin 2) = 0 at hpub
    exact absurd hpub (by decide)

/-! ## The stages of a signature -/

/-- **A signature of the game, stage by stage**: the walk of the randomizers, the search for a
randomizer, and then, if one is found, the digest and the tail. -/
theorem signVia_stages {pk₀ : PublicKey} {u : Fin N} {m : Message} {z : SimState hp S N}
    {r : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame hF) (signVia hp pk₀ u m)).run z)) :
    ∃ r1 ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (revealWalk u m)).run z),
    ∃ r2 ∈ support ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld
        (grind p (SecretKey.ofPublic pk₀) m r1.1.2 attemptLimit r1.1.1))).run r1.2),
      (r2.1 = none ∧ r = (none, r2.2)) ∨
      ∃ R, r2.1 = some R ∧
        ∃ r3 ∈ support ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld
          (MessageDigest.digest p F pk₀ m R))).run r2.2),
        ∃ r4 ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (revealTail hF u
            ⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩
            (MessageDigest.selection p F r3.1))).run r3.2),
          r = (r4.1.map fun tail =>
            (({ randomizer := R, opening := tail.1, layers := tail.2 } : Signature p F),
              (⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩ :
                Fin (2 ^ p.totalHeight)),
              MessageDigest.selection p F r3.1), r4.2) := by
  unfold LeanSphincs.signVia at hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨r1, hr1, hr⟩ := hr
  have hwalk : simulateQ (lazyGame (hp := hp) hF) (askWalk u m) =
      simulateQ (lazySim (keyGraph hp S N)) (revealWalk u m) := simulateQ_spec_query _ _
  rw [hwalk] at hr1
  refine ⟨r1, hr1, ?_⟩
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨found, z2⟩, hr2, hr⟩ := hr
  refine ⟨(found, z2), hr2, ?_⟩
  cases found with
  | none =>
    dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    exact Or.inl ⟨rfl, hr⟩
  | some randomizer =>
    dsimp only at hr
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨digest, z3⟩, hr3, hr⟩ := hr
    dsimp only at hr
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
    exact Or.inr ⟨randomizer, rfl, (digest, z3), hr3, r4, hr4, hr⟩

/-- **A signature reveals the walk of the randomizers of its message only.** -/
theorem rand_of_mem_signVia {pk₀ : PublicKey} {u : Fin N} {m : Message} {z : SimState hp S N}
    {r : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame hF) (signVia hp pk₀ u m)).run z)) {u' : Fin N}
    {m' : Message} {h' : Fin 2}
    (hc : (r.2.2.known (Layout.halfC (Layout.randNode u' m') h')).isSome = true) :
    (z.2.known (Layout.halfC (Layout.randNode u' m') h')).isSome = true ∨ (u' = u ∧ m' = m) := by
  obtain ⟨r1, hr1, r2, hr2, hcase⟩ := signVia_stages hr
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ r1.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have h1 : r1.2.2 = revealAllT T₁ (walkCoords u m) z.2 :=
    congrArg (fun a => a.2.2) (of_mem_lazy_revealWalk hr1 hT₁)
  have hwalk : (r1.2.2.known (Layout.halfC (Layout.randNode u' m') h')).isSome = true →
      (z.2.known (Layout.halfC (Layout.randNode u' m') h')).isSome = true ∨
        (u' = u ∧ m' = m) := by
    intro hc1
    rw [h1] at hc1
    rcases isSome_known_revealAllT T₁ _ _ _ hc1 with hold | hmem
    · exact Or.inl hold
    · refine Or.inr ?_
      unfold walkCoords at hmem
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with e | e
      all_goals
        have hnode := (Prod.mk.inj (Sum.inr.inj e)).1
        exact ⟨(Prod.mk.inj hnode).1, Sum.inr.inj (Sum.inr.inj (Prod.mk.inj hnode).2)⟩
  have h2 := digestFrame_of_mem_liftWorld (agrees_grind p _ _ _ _ _)
    (fun H input hin => isDigestInput_of_mem_log_grind _ _ _ _ _ _ hin) hr2
  rcases hcase with ⟨-, rfl⟩ | ⟨R, -, r3, hr3, r4, hr4, rfl⟩
  · exact hwalk (by rw [← h2.known]; exact hc)
  · have h3 := digestFrame_of_mem_liftWorld (MessageDigest.agrees_digest p F _ _ _)
      (fun H input hin => isDigestInput_of_mem_log_digest _ _ _ _ hin) hr3
    obtain ⟨T₄, hT₄⟩ : ∃ T₄ : (hypertree hp S).Table N, KnownT T₄ r4.2.2.known :=
      ⟨_, knownT_overlay _ fun _ => default⟩
    have h4 : r4.2.2 = revealAllT T₄ (tailCoords hF T₄ u _ _) r3.2.2 :=
      congrArg (fun a => a.2.2) (of_mem_lazy_revealTail hr4 hT₄)
    change (r4.2.2.known _).isSome = true at hc
    rw [h4] at hc
    rcases isSome_known_revealAllT T₄ _ _ _ hc with hold | hmem
    · exact hwalk (by rw [← h2.known, ← h3.known]; exact hold)
    · obtain ⟨i, h'', e⟩ := tw_of_mem_tailCoords hmem
      exact absurd e (rand_ne_tw _ _ _ _ _ _)

/-! ## The inputs that a signature hashes -/

/-- **A program with hash calls only changes the log at the inputs that it hashes.** -/
theorem logFrame_of_mem_liftWorld {α : Type} {x : OracleComp OracleWorld α} {y : Det α}
    (hxy : Agrees x y) (P : Bytes → Prop) (hP : ∀ (H : HashFun), ∀ input ∈ log H y, P input)
    {z : SimState hp S N} {r : α × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld x)).run z))
    {x' : Bytes} (hx' : ¬ P x') : r.2.1.log x' = z.1.log x' := by
  rw [simulateQ_liftWorld] at hr
  have hstep : ∀ input (s : SimState hp S N), P input →
      (∀ x', ¬ P x' → s.1.log x' = z.1.log x') →
      ∀ r : HashOutput × SimState hp S N,
        r ∈ support ((lazyGame (hp := hp) (N := N) hF (.inl (.inr input))).run s) →
        (∀ x', ¬ P x' → r.2.1.log x' = z.1.log x') ∧
          (∀ x' y', s.1.log x' = some y' → r.2.1.log x' = some y') ∧
          r.2.1.log input = some r.1 := by
    intro input s hin hs r hr
    rw [lazyGame_hash] at hr
    refine ⟨fun x' hx' => ?_, (log_of_mem_lazyHash (keyGraph hp S N) hr).1,
      (log_of_mem_lazyHash (keyGraph hp S N) hr).2⟩
    have hne : x' ≠ input := fun heq => hx' (by rw [heq]; exact hin)
    rw [log_eq_of_mem_lazyHash (keyGraph hp S N) hr hne, hs x' hx']
  exact (hxy.trace_of (fun t => lazyGame (hp := hp) (N := N) hF (.inl t))
    (fun s => ∀ x', ¬ P x' → s.1.log x' = z.1.log x') (fun s => s.1.log) P hstep
    (fun _ _ => rfl) (fun H _ => hP H) hr).1 x' hx'

/-- The search for a randomizer hashes first calls of the digests of its message. -/
theorem mem_log_grind {H : HashFun} (sk : SecretKey) (message : Message) (step : Digest) :
    ∀ (attempts : ℕ) (start : Digest) (input : Bytes),
      input ∈ log H (grind p sk message step attempts start) →
      ∃ R, input = Hashing.digestInput sk.publicKey message 0 R
  | 0, _, input, h => by
    rw [grind, log_pure] at h
    exact absurd h (by simp)
  | attempts + 1, start, input, h => by
    rw [grind, log_bind, log_call, log_ite, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact ⟨_, rfl⟩
    · split at h
      · rw [log_pure] at h
        exact absurd h (by simp)
      · exact mem_log_grind sk message step attempts _ input h

/-- The message digest hashes its calls. -/
theorem mem_log_digest {H : HashFun} (pk₀ : PublicKey) (message : Message)
    (randomizer : Digest) (input : Bytes)
    (h : input ∈ log H (MessageDigest.digest p F pk₀ message randomizer)) :
    ∃ i : Fin (digestCalls p F), input = Hashing.digestInput pk₀ message i.val randomizer := by
  rw [MessageDigest.digest, log_bind, log_pure, List.append_nil, mem_log_sequenceFin] at h
  obtain ⟨i, hi⟩ := h
  rw [log_call, List.mem_singleton] at hi
  exact ⟨i, hi⟩

/-- **A signature asks the random oracle for calls of the digests of its message only.** -/
theorem log_of_mem_signVia (hpos : 0 < digestCalls p F) {u : Fin N} {m : Message}
    {z : SimState hp S N}
    {r : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame hF) (signVia hp (pk u) u m)).run z)) {x' : Bytes}
    (hx' : ∀ (R : Digest) (i : Fin (digestCalls p F)), x' ≠ dIn pk (u, m, R) i.val) :
    r.2.1.log x' = z.1.log x' := by
  obtain ⟨r1, hr1, r2, hr2, hcase⟩ := signVia_stages hr
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ r1.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have h1 : r1.2.1 = z.1 := congrArg (fun a => a.2.1) (of_mem_lazy_revealWalk hr1 hT₁)
  have hP : ¬ ∃ (R : Digest) (i : Fin (digestCalls p F)), x' = dIn pk (u, m, R) i.val :=
    fun ⟨R, i, e⟩ => hx' R i e
  have h2 : r2.2.1.log x' = r1.2.1.log x' :=
    logFrame_of_mem_liftWorld (agrees_grind p _ _ _ _ _)
      (fun x => ∃ (R : Digest) (i : Fin (digestCalls p F)), x = dIn pk (u, m, R) i.val)
      (fun H input hin => by
        obtain ⟨R, rfl⟩ := mem_log_grind _ _ _ _ _ _ hin
        exact ⟨R, ⟨0, hpos⟩, rfl⟩) hr2 hP
  rcases hcase with ⟨-, rfl⟩ | ⟨R, -, r3, hr3, r4, hr4, rfl⟩
  · rw [h2, h1]
  · have h3 : r3.2.1.log x' = r2.2.1.log x' :=
      logFrame_of_mem_liftWorld (MessageDigest.agrees_digest p F _ _ _)
        (fun x => ∃ (R : Digest) (i : Fin (digestCalls p F)), x = dIn pk (u, m, R) i.val)
        (fun H input hin => by
          obtain ⟨i, rfl⟩ := mem_log_digest _ _ _ _ hin
          exact ⟨R, i, rfl⟩) hr3 hP
    obtain ⟨T₄, hT₄⟩ : ∃ T₄ : (hypertree hp S).Table N, KnownT T₄ r4.2.2.known :=
      ⟨_, knownT_overlay _ fun _ => default⟩
    have h4 : r4.2.1 = r3.2.1 := congrArg (fun a => a.2.1) (of_mem_lazy_revealTail hr4 hT₄)
    change r4.2.1.log x' = z.1.log x'
    rw [h4, h3, h2, h1]

/-! ## A tail that is not there -/

/-- **When the tail of a signature is not there, its instance is dead**: the search of the
counter of a key on its path found no valid encoding. -/
theorem dead_of_tail_none {u : Fin N} {index : Fin (2 ^ p.totalHeight)}
    {selected : F.Selection} {z : SimState hp S N} {w : Tail p F × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (revealTail hF u index selected)).run z)) (hnone : w.1 = none) :
    Dead w.2.2.known u index := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hw₁ := of_mem_lazy_revealTail hw hT₁
  have hst : w.2.2 = revealAllT T₁ (tailCoords hF T₁ u index selected) z.2 :=
    congrArg (fun a => a.2.2) hw₁
  have hval : w.1 = tableTail hF T₁ u index selected := congrArg Prod.fst hw₁
  have hknown : ∀ c ∈ tailCoords hF T₁ u index selected, w.2.2.known c = some (T₁ c) := by
    intro c hc
    rw [hst]
    exact revealAllT_known_of_mem (hT₁.of_le hle) hc
  rw [hval, tableTail_eq, Option.map_eq_none_iff] at hnone
  obtain ⟨j, hj⟩ : ∃ j, encSearch (encDigits (Layout.labs T₁ u)
      (keyOn index.val index.isLt j)) WotsC.counterLimit 0 = none := by
    by_contra hno
    simp only [not_exists] at hno
    have hsome : ∀ j, ∃ found, encSearch (encDigits (Layout.labs T₁ u)
        (keyOn index.val index.isLt j)) WotsC.counterLimit 0 = some found :=
      fun j => Option.ne_none_iff_exists'.mp (hno j)
    choose f hf using hsome
    rw [allSome_eq_some.mpr hf] at hnone
    exact absurd hnone (by simp)
  refine ⟨j, fun k hk => ?_⟩
  have hnone' := encSearch_eq_none _ _ _ hj
  have hmem : encC u (keyOn index.val index.isLt j) (BitVec.ofNat 32 k) ∈
      searchCoords T₁ u (keyOn index.val index.isLt j) WotsC.counterLimit 0 :=
    mem_searchCoords T₁ u _ _ 0 k (Nat.zero_le _) (by omega)
      fun k' _ hk' => hnone' k' (Nat.zero_le _) (by omega)
  refine ⟨_, hknown _ ?_, by
    rw [validDigits_enc]
    exact hnone' k (Nat.zero_le _) (by omega)⟩
  unfold tailCoords
  exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hmem⟩)

/-! ## The invariant with the walks of the randomizers -/

/-- **The walk of the randomizers of a message is hidden until the message is signed.** -/
def Rand (s : GameState p F N × SimState hp S N) : Prop :=
  ∀ (u : Fin N) (m : Message) (h : Fin 2),
    (s.2.2.known (Layout.halfC (Layout.randNode u m) h)).isSome = true →
      (s.1.answer ⟨u, m⟩).isSome = true

/-- What the game with the lazy table keeps true, with the walks of the randomizers. -/
def CInv (hG : S.Guards hF Snd) (pk : Fin N → PublicKey)
    (s : GameState p F N × SimState hp S N) : Prop :=
  LInv hG pk s ∧ Rand s

theorem preservesInv_lazyWorld_cinv (qH : ℕ) :
    QueryImpl.PreservesInv (lazyWorld (hp := hp) (N := N) hF qH) (CInv hG pk) := by
  rintro t ⟨g, z⟩ h out hout
  refine ⟨preservesInv_lazyWorld (hG := hG) qH t (g, z) h.1 out hout, ?_⟩
  rcases t with n | x
  · rw [lazyWorld_sample_run, support_map] at hout
    obtain ⟨w, hw, rfl⟩ := hout
    rw [lazySample_run, support_map] at hw
    obtain ⟨a, -, rfl⟩ := hw
    exact h.2
  · rw [lazyWorld_hash_run] at hout
    by_cases hlt : g.hashes < qH
    · rw [if_pos hlt, support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      intro u m h' hc
      exact h.2 u m h' (rand_of_mem_lazyHash h.1 hw hc)
    · rw [if_neg hlt, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h.2

/-- **Every query of the adversary keeps the invariant.** -/
theorem preservesInv_lazyStack_cinv (qH r : ℕ) :
    QueryImpl.PreservesInv (lazyStack (hp := hp) (N := N) hF qH r pk) (CInv hG pk) := by
  rintro (t | request) ⟨g, z⟩ h out hout
  · exact preservesInv_lazyWorld_cinv (hG := hG) qH t (g, z) h out hout
  · refine ⟨preservesInv_lazyStack (hG := hG) qH r (.inr request) (g, z) h.1 out hout, ?_⟩
    rw [lazyStack_sign_run] at hout
    cases hans : g.answer request with
    | some answer =>
      rw [hans] at hout
      dsimp only at hout
      rw [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h.2
    | none =>
      rw [hans] at hout
      dsimp only at hout
      by_cases hlt : g.requests request.user < r
      · rw [if_pos hlt, support_map] at hout
        obtain ⟨w, hw, rfl⟩ := hout
        intro u m h' hc
        rcases rand_of_mem_signVia hw hc with hold | ⟨rfl, rfl⟩
        · exact GameState.isSome_answer_after (request := request) (found := w.1)
            (h.2 u m h' hold)
        · exact GameState.isSome_answer_after_self g request w.1
      · rw [if_neg hlt, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h.2

/-- **The steps of a potential**, with the invariant `CInv`. -/
theorem expectedValue_lazyStack_le_cinv (qH r : ℕ)
    (Φ : GameState p F N × SimState hp S N → ℝ≥0∞)
    (hhash : ∀ (x : Bytes) (g : GameState p F N) (z : SimState hp S N), CInv hG pk (g, z) →
      g.hashes < qH →
      expectedValue ((lazyHash (keyGraph hp S N) x).run z)
        (fun w => Φ (({ g with hashes := g.hashes + 1 } : GameState p F N), w.2)) ≤ Φ (g, z))
    (hover : ∀ (g : GameState p F N) (z : SimState hp S N), CInv hG pk (g, z) →
      Φ (({ g with over := true } : GameState p F N), z) ≤ Φ (g, z))
    (hsign : ∀ (request : SignRequest Message N) (g : GameState p F N) (z : SimState hp S N),
      CInv hG pk (g, z) → g.answer request = none → g.requests request.user < r →
      expectedValue ((simulateQ (lazyGame hF)
          (signVia hp (pk request.user) request.user request.message)).run z)
        (fun w => Φ (g.after request w.1, w.2)) ≤ Φ (g, z)) :
    ∀ t s, CInv hG pk s →
      expectedValue ((lazyStack hF qH r pk t).run s) (fun w => Φ w.2) ≤ Φ s := by
  rintro ((n | x) | request) ⟨g, z⟩ h
  · rw [lazyStack_world, lazyWorld_sample_run, expectedValue_map, lazySample_run,
      Eager.sampleStep_run]
    simp only [Functor.map_map, expectedValue_map]
    exact expectedValue_le_of_le _ fun _ => le_rfl
  · rw [lazyStack_world, lazyWorld_hash_run]
    by_cases hlt : g.hashes < qH
    · rw [if_pos hlt, expectedValue_map]
      exact hhash x g z h hlt
    · rw [if_neg hlt, expectedValue_pure]
      exact hover g z h
  · rw [lazyStack_sign_run]
    cases hans : g.answer request with
    | some answer =>
      dsimp only
      rw [expectedValue_pure]
    | none =>
      dsimp only
      by_cases hlt : g.requests request.user < r
      · rw [if_pos hlt, expectedValue_map]
        exact hsign request g z h hans hlt
      · rw [if_neg hlt, expectedValue_pure]
        exact hover g z h

/-- **A potential bounds the game**, with the invariant `CInv`. -/
theorem expectedValue_lazy_play_le_cinv (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (Φ : GameState p F N × SimState hp S N → ℝ≥0∞)
    (hstep : ∀ t s, CInv hG pk s →
      expectedValue ((lazyStack hF qH r pk t).run s) (fun w => Φ w.2) ≤ Φ s)
    {z : SimState hp S N} (hz : CInv hG pk ({}, z))
    (f : Outcome p F N × SimState hp S N → ℝ≥0∞)
    (hf : ∀ (forgery : Forgery Message (Signature p F) N) (verified : Bool)
      (s : GameState p F N × SimState hp S N), CInv hG pk s →
      f (((forgery, verified), s.1), s.2) ≤ Φ s) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z) f ≤
      Φ ({}, z) := by
  rw [expectedValue_lazy_play]
  refine expectedValue_simulateQ_le_of_inv' (lazyStack hF qH r pk) (CInv hG pk)
    (preservesInv_lazyStack_cinv qH r) Φ hstep (adversary.main pk) ({}, z) hz _ fun a ha => ?_
  exact expectedValue_simulateQ_le_of_inv' (lazyWorld hF qH) (CInv hG pk)
    (preservesInv_lazyWorld_cinv qH) Φ (fun t s hs => hstep (.inl t) s hs) _ a.2 ha _
    fun b hb => hf a.1 b.1 b.2 hb

end Sphincs.LeanSphincs
