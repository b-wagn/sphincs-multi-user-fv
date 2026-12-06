import Sphincs.Proof.Reduction.Runners
import Sphincs.Proof.Completeness.Algorithms

/-!
# The game of the model and the game of the reduction, query by query

While the budgets hold in the game of the model, every query is answered alike in the two games,
or exceeds a budget in the game of the model:

* a hash call within the budget is answered alike, and the hash call beyond the budget of the
  game of the reduction exceeds the bound in the game of the model;
* a signing request that the game of the reduction answered before is signed again in the model.
  The signer calls the hash oracle only, and every answer that it needs is in the cache, so it
  returns the same signature and changes nothing (`Agrees.replay`);
* a new signing request within the budget of its user is signed alike, and beyond that budget it
  exceeds the bound in the game of the model.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof

variable {p : Params} {F : FewTime} {N : ℕ}

/-! ## The budgets in the game of the model -/

/-- The budgets hold in a state of the game of the model: the hash calls of the adversary and of
the verification, and the signing requests of every user. -/
def ModelOk (qH r : ℕ) (s : ModelState p F N) : Prop :=
  s.1.1 .adversary + s.1.1 .verifier ≤ qH ∧ ∀ u, SigningTranscript.requests s.1.2 u ≤ r

/-- Nothing that the budgets bound is smaller in the second state. -/
def ModelLe (s s' : ModelState p F N) : Prop :=
  s.1.1 .adversary + s.1.1 .verifier ≤ s'.1.1 .adversary + s'.1.1 .verifier ∧
    ∀ u, SigningTranscript.requests s.1.2 u ≤ SigningTranscript.requests s'.1.2 u

theorem ModelLe.not_ok {qH r : ℕ} {s s' : ModelState p F N} (h : ModelLe s s')
    (hs : ¬ ModelOk qH r s) : ¬ ModelOk qH r s' :=
  fun hok => hs ⟨h.1.trans hok.1, fun u => (h.2 u).trans (hok.2 u)⟩

theorem modelLe_world (src : HashSource) (k : ℕ) (s : ModelState p F N)
    (c : Eager.Cache Bytes HashOutput) :
    ModelLe s ((s.1.1 + HashCounts.single src k, s.1.2), c) := by
  refine ⟨?_, fun u => le_rfl⟩
  simp only [Pi.add_apply]
  omega

theorem requests_append (log : QueryLog (SigningSpec Message (Signature p F) N))
    (e : (t : SignRequest Message N) × (SigningSpec Message (Signature p F) N).Range t)
    (u : Fin N) :
    SigningTranscript.requests (log ++ [e]) u =
      SigningTranscript.requests log u + if e.1.user = u then 1 else 0 := by
  simp [SigningTranscript.requests, List.countP_append, List.countP_cons]

theorem modelLe_sign (s : ModelState p F N) (k : HashCounts)
    (e : (t : SignRequest Message N) × (SigningSpec Message (Signature p F) N).Range t)
    (c : Eager.Cache Bytes HashOutput) :
    ModelLe s ((s.1.1 + k, s.1.2 ++ [e]), c) := by
  refine ⟨?_, fun u => ?_⟩
  · simp only [Pi.add_apply]
    omega
  · rw [requests_append]
    exact Nat.le_add_right _ _

/-- A budget that is exceeded in the game of the model stays exceeded. -/
theorem not_modelOk_step (cost : OracleWorld.Domain → ℕ) (sk : Fin N → SecretKey) (qH r : ℕ)
    (t : (OracleWorld + SigningSpec Message (Signature p F) N).Domain) (s : ModelState p F N)
    (hs : ¬ ModelOk qH r s) :
    ∀ w ∈ support (modelRunner.run (adversaryOracles cost (scheme p F) sk t) s),
      ¬ ModelOk qH r w.2 := by
  intro w hw
  rcases t with t | request
  · rw [modelRunner_run_world, support_map] at hw
    obtain ⟨z, -, rfl⟩ := hw
    exact (modelLe_world _ _ s _).not_ok hs
  · rw [modelRunner_run_sign, support_map] at hw
    obtain ⟨z, -, rfl⟩ := hw
    exact (modelLe_sign s _ _ _).not_ok hs

/-- The same for the verification. -/
theorem not_modelOk_verify (cost : OracleWorld.Domain → ℕ) (qH r : ℕ) (t : OracleWorld.Domain)
    (s : ModelState p F N) (hs : ¬ ModelOk qH r s) :
    ∀ w ∈ support ((verifyRunner (p := p) (F := F) (N := N)).run
      (addCostOracle (fun t => HashCounts.single .verifier (cost t)) t) s),
      ¬ ModelOk qH r w.2 := by
  intro w hw
  rw [verifyRunner_run, support_map] at hw
  obtain ⟨z, -, rfl⟩ := hw
  exact (modelLe_world _ _ s _).not_ok hs

/-! ## The states of the two games -/

/-- The states of the two games correspond: one cache; the game of the reduction counted no more
hash calls and no more signing requests, exceeded no budget, and recorded only what the table of
the model holds; and every request in that table is signed again with the same answer from every
later cache. -/
structure Related (sk : Fin N → SecretKey) (s₁ : ModelState p F N)
    (s₂ : GameState p F N × Eager.Cache Bytes HashOutput) : Prop where
  cache : s₁.2 = s₂.2
  hashes : s₂.1.hashes ≤ s₁.1.1 .adversary + s₁.1.1 .verifier
  over : s₂.1.over = false
  signed : ∀ e ∈ s₂.1.signed,
    (⟨e.1, e.2⟩ : (t : SignRequest Message N) × (SigningSpec Message (Signature p F) N).Range t) ∈
      s₁.1.2
  requests : ∀ u, s₂.1.requests u ≤ SigningTranscript.requests s₁.1.2 u
  replay : ∀ e ∈ s₁.1.2, ∀ c', s₁.2 ≤ c' →
    (simulateQ (impl Bytes HashOutput) (sign p F (sk e.1.user) e.1.message)).run c' =
      pure ((e.2 : Option (Signature p F)), c')

/-- The games start in states that correspond. -/
theorem related_init (sk : Fin N → SecretKey) (c : Eager.Cache Bytes HashOutput) :
    Related (p := p) (F := F) sk ((0, []), c) ({}, c) where
  cache := rfl
  hashes := Nat.zero_le _
  over := rfl
  signed := fun e he => by simp at he
  requests := fun u => Nat.zero_le _
  replay := fun e he => by simp at he

/-- A query to the random oracle only adds to its cache. -/
theorem le_of_mem_support_impl (t : OracleWorld.Domain) (c : Eager.Cache Bytes HashOutput)
    (w : OracleWorld.Range t × Eager.Cache Bytes HashOutput)
    (hw : w ∈ support ((impl Bytes HashOutput t).run c)) : c ≤ w.2 := by
  rcases t with n | x
  · change w ∈ support ((Eager.sampleStep n).run c) at hw
    rw [Eager.sampleStep_run, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact le_rfl
  · change w ∈ support ((Eager.hashStep x).run c) at hw
    rw [Eager.hashStep_run] at hw
    rcases hc : c x with _ | u
    · rw [hc] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact QueryCache.le_cacheQuery c hc
    · rw [hc] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact le_rfl

/-! ## A hash call or a sample -/

/-- **A hash call or a sample, in the two games.** It is counted for the adversary or for the
verification in the game of the model. -/
theorem world_step (sk : Fin N → SecretKey) (qH r : ℕ) (src : HashSource)
    (hsrc : src = .adversary ∨ src = .verifier) (t : OracleWorld.Domain)
    {s₁ : ModelState p F N} {s₂ : GameState p F N × Eager.Cache Bytes HashOutput}
    (hR : Related sk s₁ s₂) (X₁ : ProbComp (OracleWorld.Range t × ModelState p F N))
    (hX₁ : X₁ = (fun w => (w.1, ((s₁.1.1 +
        HashCounts.single src (hashCost Bytes HashOutput t), s₁.1.2), w.2))) <$>
      (impl Bytes HashOutput t).run s₁.2) :
    (∀ w ∈ support X₁, ¬ ModelOk qH r w.2) ∨
      ∃ J : ProbComp (OracleWorld.Range t × ModelState p F N ×
          (GameState p F N × Eager.Cache Bytes HashOutput)),
        (∀ f : OracleWorld.Range t × ModelState p F N → ℝ≥0∞,
          expectedValue X₁ f = expectedValue J fun j => f (j.1, j.2.1)) ∧
        (∀ f : OracleWorld.Range t × (GameState p F N × Eager.Cache Bytes HashOutput) → ℝ≥0∞,
          expectedValue ((gameRunner sk).run (worldHandler qH t) s₂) f =
            expectedValue J fun j => f (j.1, j.2.2)) ∧
        ∀ j ∈ support J, Related sk j.2.1 j.2.2 := by
  subst hX₁
  have hsum : ∀ k : ℕ, (s₁.1.1 + HashCounts.single src k) .adversary +
      (s₁.1.1 + HashCounts.single src k) .verifier =
        s₁.1.1 .adversary + s₁.1.1 .verifier + k := by
    intro k
    rcases hsrc with rfl | rfl <;> simp [HashCounts.single] <;> omega
  rcases t with n | x
  · refine Or.inr ⟨(fun w => (w.1, ((s₁.1.1 + HashCounts.single src
      (hashCost Bytes HashOutput (.inl n)), s₁.1.2), w.2), (s₂.1, w.2))) <$>
        (impl Bytes HashOutput (.inl n)).run s₁.2, ?_, ?_, ?_⟩
    · intro f
      simp only [expectedValue_map]
    · intro f
      rw [gameRunner_run_sample, ← hR.cache]
      simp only [expectedValue_map]
    · intro j hj
      rw [support_map] at hj
      obtain ⟨w, hw, rfl⟩ := hj
      exact {
        cache := rfl
        hashes := by
          have := hR.hashes
          have := hsum (hashCost Bytes HashOutput (.inl n))
          dsimp only
          omega
        over := hR.over
        signed := hR.signed
        requests := hR.requests
        replay := fun e he c' hc' =>
          hR.replay e he c' ((le_of_mem_support_impl _ _ w hw).trans hc') }
  · have hcost : hashCost Bytes HashOutput (.inr x) = 1 := rfl
    by_cases h : s₂.1.hashes < qH
    · refine Or.inr ⟨(fun w => (w.1, ((s₁.1.1 + HashCounts.single src
        (hashCost Bytes HashOutput (.inr x)), s₁.1.2), w.2),
          ({ s₂.1 with hashes := s₂.1.hashes + 1 }, w.2))) <$>
          (impl Bytes HashOutput (.inr x)).run s₁.2, ?_, ?_, ?_⟩
      · intro f
        simp only [expectedValue_map]
      · intro f
        rw [gameRunner_run_hash, if_pos h, ← hR.cache]
        simp only [expectedValue_map]
      · intro j hj
        rw [support_map] at hj
        obtain ⟨w, hw, rfl⟩ := hj
        exact {
          cache := rfl
          hashes := by
            have := hR.hashes
            have := hsum (hashCost Bytes HashOutput (.inr x))
            dsimp only
            omega
          over := hR.over
          signed := hR.signed
          requests := hR.requests
          replay := fun e he c' hc' =>
            hR.replay e he c' ((le_of_mem_support_impl _ _ w hw).trans hc') }
    · refine Or.inl fun w hw hok => ?_
      rw [support_map] at hw
      obtain ⟨z, -, rfl⟩ := hw
      have h1 := hok.1
      have h2 := hR.hashes
      have h3 := hsum (hashCost Bytes HashOutput (.inr x))
      dsimp only at h1
      omega

/-! ## A signing request -/

/-- Without the counts, a computation that counts its queries is the computation. -/
theorem run_countQueries {β ω : Type} [AddCommMonoid ω] (cost : OracleWorld.Domain → ω)
    (X : OracleComp OracleWorld β) (c : Eager.Cache Bytes HashOutput) :
    (simulateQ (impl Bytes HashOutput) X).run c =
      (fun w => (w.1.1, w.2)) <$> (simulateQ (impl Bytes HashOutput) (countQueries cost X)).run c := by
  have h : Prod.fst <$> countQueries cost X = X := by
    unfold countQueries
    rw [Functor.map_map]
    exact fst_map_run_simulateQ_addCostOracle cost X
  conv_lhs => rw [← h]
  rw [simulateQ_map, StateT.run_map]

/-- Counting the queries of a computation does not depend on what is made of its result. -/
theorem countQueries_map {β γ ω : Type} [AddCommMonoid ω] (cost : OracleWorld.Domain → ω)
    (g : β → γ) (X : OracleComp OracleWorld β) :
    countQueries cost (g <$> X) = (fun w => (g w.1, w.2)) <$> countQueries cost X := by
  unfold countQueries
  rw [simulateQ_map, WriterT.run_map, Functor.map_map, Functor.map_map]

/-- An answer of the game of the reduction is recorded. -/
theorem mem_signed_of_answer {g : GameState p F N} {request : SignRequest Message N}
    {answer : Option (Signature p F)} (h : g.answer request = some answer) :
    (request, answer) ∈ g.signed := by
  unfold GameState.answer at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  have h3 : e.1 = request := of_decide_eq_true h1
  rw [← h3]
  exact h2

/-- **A signing request, in the two games.** The public keys are those of the secret keys. -/
theorem sign_step (hp : p.Valid) (hA : F.Agrees) (pk : Fin N → PublicKey)
    (sk : Fin N → SecretKey) (hkeys : ∀ u, pk u = (sk u).publicKey) (qH r : ℕ)
    (cost : OracleWorld.Domain → ℕ) (request : SignRequest Message N)
    {s₁ : ModelState p F N} {s₂ : GameState p F N × Eager.Cache Bytes HashOutput}
    (hR : Related sk s₁ s₂) :
    (∀ w ∈ support (modelRunner.run (adversaryOracles cost (scheme p F) sk (.inr request)) s₁),
        ¬ ModelOk qH r w.2) ∨
      ∃ J : ProbComp (Option (Signature p F) × ModelState p F N ×
          (GameState p F N × Eager.Cache Bytes HashOutput)),
        (∀ f : Option (Signature p F) × ModelState p F N → ℝ≥0∞,
          expectedValue (modelRunner.run
            (adversaryOracles cost (scheme p F) sk (.inr request)) s₁) f =
              expectedValue J fun j => f (j.1, j.2.1)) ∧
        (∀ f : Option (Signature p F) × (GameState p F N × Eager.Cache Bytes HashOutput) → ℝ≥0∞,
          expectedValue ((gameRunner sk).run (signHandler hp r pk request) s₂) f =
            expectedValue J fun j => f (j.1, j.2.2)) ∧
        ∀ j ∈ support J, Related sk j.2.1 j.2.2 := by
  obtain ⟨⟨n, log⟩, c⟩ := s₁
  obtain ⟨g, c₂⟩ := s₂
  obtain rfl : c = c₂ := hR.cache
  obtain ⟨X, hX⟩ : ∃ X, X = (simulateQ (impl Bytes HashOutput) (countQueries
      (fun t => HashCounts.single .signer (cost t))
      (sign p F (sk request.user) request.message))).run c := ⟨_, rfl⟩
  have hM : modelRunner.run (adversaryOracles cost (scheme p F) sk (.inr request)) ((n, log), c) =
      (fun w => (w.1.1, ((n + w.1.2, log ++ [⟨request, w.1.1⟩]), w.2))) <$> X := by
    rw [hX]
    exact modelRunner_run_sign cost sk request ((n, log), c)
  have hsignX : (simulateQ (impl Bytes HashOutput)
      (sign p F (sk request.user) request.message)).run c = (fun w => (w.1.1, w.2)) <$> X := by
    rw [hX]
    exact run_countQueries _ _ c
  rcases ha : g.answer request with _ | answer
  · by_cases hlt : g.requests request.user < r
    · -- a new request within the budget
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (simulateQ (impl Bytes HashOutput) (countQueries
          (fun t => HashCounts.single .signer (cost t)) (simulateQ (realImpl sk)
            (signVia (F := F) hp (pk request.user) request.user request.message)))).run c :=
        ⟨_, rfl⟩
      have hXY : X = (fun w => ((w.1.1.map Prod.fst, w.1.2), w.2)) <$> Y := by
        rw [hX, hY, ← simulateQ_realImpl_signVia hp sk request.user request.message, ← hkeys,
          countQueries_map, simulateQ_map, StateT.run_map]
      refine Or.inr ⟨(fun w => (w.1.1.map Prod.fst,
          ((n + w.1.2, log ++ [⟨request, w.1.1.map Prod.fst⟩]), w.2),
          ({ g with
              signed := g.signed ++ [(request, w.1.1.map Prod.fst)],
              opened := g.opened ++ (w.1.1.map fun x => (request.user, x.2)).toList }, w.2))) <$> Y,
        ?_, ?_, ?_⟩
      · intro f
        rw [hM, hXY]
        simp only [expectedValue_map]
      · intro f
        rw [gameRunner_run_sign]
        simp only [ha, if_pos hlt]
        rw [run_countQueries (fun t => HashCounts.single .signer (cost t)) _ c, ← hY]
        simp only [expectedValue_map]
      · intro j hj
        rw [support_map] at hj
        obtain ⟨w, hw, rfl⟩ := hj
        have hmem : (w.1.1.map Prod.fst, w.2) ∈ support ((simulateQ (impl Bytes HashOutput)
            (sign p F (sk request.user) request.message)).run c) := by
          rw [hsignX, hXY, Functor.map_map, support_map]
          exact ⟨w, hw, rfl⟩
        obtain ⟨hle, hrep⟩ := (agrees_sign p hA (sk request.user) request.message).replay c _ hmem
        exact {
          cache := rfl
          hashes := by
            have := hR.hashes
            simp only [Pi.add_apply]
            dsimp only at this
            omega
          over := hR.over
          signed := by
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact List.mem_append_left _ (hR.signed e he)
            · rw [List.mem_singleton] at he
              subst he
              exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          requests := by
            intro u
            have := hR.requests u
            rw [requests_append]
            simp only [GameState.requests, List.countP_append, List.countP_cons, List.countP_nil]
              at this ⊢
            split_ifs <;> simp_all
          replay := by
            intro e he c' hc'
            rcases List.mem_append.mp he with he | he
            · exact hR.replay e he c' (hle.trans hc')
            · rw [List.mem_singleton] at he
              subst he
              exact hrep c' hc' }
    · -- a new request beyond the budget
      refine Or.inl fun w hw hok => ?_
      rw [hM, support_map] at hw
      obtain ⟨z, -, rfl⟩ := hw
      have h1 := hok.2 request.user
      have h2 := hR.requests request.user
      rw [requests_append, if_pos rfl] at h1
      dsimp only at h2
      omega
  · -- a request that was answered before
    have hmemL : (⟨request, answer⟩ : (t : SignRequest Message N) ×
        (SigningSpec Message (Signature p F) N).Range t) ∈ log :=
      hR.signed _ (mem_signed_of_answer ha)
    have hpure := hR.replay _ hmemL
    have hsupp : ∀ w ∈ support X, w.1.1 = answer ∧ w.2 = c := by
      intro w hw
      have hmem : (w.1.1, w.2) ∈ support ((simulateQ (impl Bytes HashOutput)
          (sign p F (sk request.user) request.message)).run c) := by
        rw [hsignX, support_map]
        exact ⟨w, hw, rfl⟩
      rw [hpure c le_rfl, support_pure, Set.mem_singleton_iff] at hmem
      exact Prod.mk.inj hmem
    refine Or.inr ⟨(fun w => (w.1.1, ((n + w.1.2, log ++ [⟨request, w.1.1⟩]), w.2), (g, c))) <$> X,
      ?_, ?_, ?_⟩
    · intro f
      rw [hM]
      simp only [expectedValue_map]
    · intro f
      rw [gameRunner_run_sign]
      simp only [ha]
      rw [expectedValue_pure, expectedValue_map]
      rw [expectedValue_congr_of_support (h := fun _ => f (answer, (g, c))) fun w hw => by
        rw [(hsupp w hw).1]]
      exact (expectedValue_const (by simp) _).symm
    · intro j hj
      rw [support_map] at hj
      obtain ⟨w, hw, rfl⟩ := hj
      obtain ⟨h1, h2⟩ := hsupp w hw
      exact {
        cache := h2
        hashes := by
          have := hR.hashes
          simp only [Pi.add_apply]
          dsimp only at this
          omega
        over := hR.over
        signed := fun e he => List.mem_append_left _ (hR.signed e he)
        requests := by
          intro u
          have := hR.requests u
          rw [requests_append]
          dsimp only at this ⊢
          omega
        replay := by
          intro e he c' hc'
          rw [h2] at hc'
          rcases List.mem_append.mp he with he | he
          · exact hR.replay e he c' hc'
          · rw [List.mem_singleton] at he
            subst he
            rw [h1]
            exact hpure c' hc' }

end Sphincs.LeanSphincs
