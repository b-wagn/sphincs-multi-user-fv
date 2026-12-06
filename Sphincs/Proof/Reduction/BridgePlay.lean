import Sphincs.Proof.Reduction.BridgeSteps

/-!
# The game of the model and the game of the reduction, after key generation

With the keys fixed, a run of the game of the model in which the forgery verifies, is new, and
no budget is exceeded, is matched by a run of the game of the reduction that is won
(`modelValue_le`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof

variable {p : Params} {F : FewTime} {N : ℕ}

/-- The queries of the adversary, in the two games. -/
theorem expectedValue_adversary_le (hp : p.Valid) (hA : F.Agrees) (pk : Fin N → PublicKey)
    (sk : Fin N → SecretKey) (hkeys : ∀ u, pk u = (sk u).publicKey) (qH r : ℕ) {α : Type}
    (oa : OracleComp (OracleWorld + SigningSpec Message (Signature p F) N) α)
    (g₁ : α × ModelState p F N → ℝ≥0∞)
    (g₂ : α × (GameState p F N × Eager.Cache Bytes HashOutput) → ℝ≥0∞)
    (hg0 : ∀ w, ¬ ModelOk qH r w.2 → g₁ w = 0)
    (hg : ∀ a s₁ s₂, Related sk s₁ s₂ → ModelOk qH r s₁ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (s₁ : ModelState p F N) (s₂ : GameState p F N × Eager.Cache Bytes HashOutput)
    (hR : Related sk s₁ s₂) :
    expectedValue (modelRunner.run (simulateQ
        (adversaryOracles (hashCost Bytes HashOutput) (scheme p F) sk) oa) s₁) g₁ ≤
      expectedValue ((gameRunner sk).run (simulateQ
        (worldHandler (p := p) (F := F) (N := N) qH + signHandler (F := F) hp r pk) oa) s₂) g₂ :=
  expectedValue_run_le_of_coupled modelRunner (gameRunner sk) _ _ (Related sk) (ModelOk qH r)
    (fun t s hs => not_modelOk_step _ sk qH r t s hs)
    (fun t s₁ s₂ hR _ => by
      rcases t with t | request
      · exact world_step sk qH r .adversary (Or.inl rfl) t hR _ (modelRunner_run_world _ sk t s₁)
      · exact sign_step hp hA pk sk hkeys qH r _ request hR)
    g₁ g₂ hg0 hg oa s₁ s₂ hR

/-- The hash calls of the verification, in the two games. -/
theorem expectedValue_verify_le (sk : Fin N → SecretKey) (qH r : ℕ) {α : Type}
    (oa : OracleComp OracleWorld α) (g₁ : α × ModelState p F N → ℝ≥0∞)
    (g₂ : α × (GameState p F N × Eager.Cache Bytes HashOutput) → ℝ≥0∞)
    (hg0 : ∀ w, ¬ ModelOk qH r w.2 → g₁ w = 0)
    (hg : ∀ a s₁ s₂, Related sk s₁ s₂ → ModelOk qH r s₁ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (s₁ : ModelState p F N) (s₂ : GameState p F N × Eager.Cache Bytes HashOutput)
    (hR : Related sk s₁ s₂) :
    expectedValue (verifyRunner.run (simulateQ (addCostOracle
        fun t => HashCounts.single .verifier (hashCost Bytes HashOutput t)) oa) s₁) g₁ ≤
      expectedValue ((gameRunner sk).run (simulateQ
        (worldHandler (p := p) (F := F) (N := N) qH) oa) s₂) g₂ :=
  expectedValue_run_le_of_coupled verifyRunner (gameRunner sk) _ _ (Related sk) (ModelOk qH r)
    (fun t s hs => not_modelOk_verify _ qH r t s hs)
    (fun t s₁ _ hR _ =>
      world_step sk qH r .verifier (Or.inr rfl) t hR _ (verifyRunner_run _ t s₁))
    g₁ g₂ hg0 hg oa s₁ s₂ hR

/-- The game of the model after key generation: how often the forgery verifies and is new while
the budgets hold. -/
noncomputable def modelValue (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (keys : Fin N → PublicKey × SecretKey) (c : Eager.Cache Bytes HashOutput) : ℝ≥0∞ :=
  expectedValue (modelRunner.run (simulateQ
      (adversaryOracles (hashCost Bytes HashOutput) (scheme p F) fun u => (keys u).2)
      (adversary.main fun u => (keys u).1)) ((0, []), c)) fun fb =>
    expectedValue (verifyRunner.run (simulateQ (addCostOracle
        fun t => HashCounts.single .verifier (hashCost Bytes HashOutput t))
        (verify p F (keys fb.1.user).1 fb.1.message fb.1.signature)) fb.2) fun vc =>
      open Classical in
      if vc.1 = true ∧ ¬ SigningTranscript.Contains vc.2.1.2 fb.1 ∧ ModelOk qH r vc.2 then 1
      else 0

/-- **After key generation, the game of the reduction is won at least as often.** -/
theorem modelValue_le (hp : p.Valid) (hA : F.Agrees) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (keys : Fin N → PublicKey × SecretKey) (hkeys : ∀ u, (keys u).1 = (keys u).2.publicKey)
    (c : Eager.Cache Bytes HashOutput) :
    modelValue qH r adversary keys c ≤
      Pr[fun z => Won z.1 | (simulateQ (impl Bytes HashOutput)
        (simulateQ (realImpl fun u => (keys u).2)
          (play hp qH r adversary fun u => (keys u).1))).run c] := by
  classical
  rw [← expectedValue_ite_one]
  have hplay : expectedValue ((simulateQ (impl Bytes HashOutput)
      (simulateQ (realImpl fun u => (keys u).2)
        (play hp qH r adversary fun u => (keys u).1))).run c)
        (fun z => if Won z.1 then (1 : ℝ≥0∞) else 0) =
      expectedValue ((gameRunner fun u => (keys u).2).run (simulateQ
        (worldHandler (p := p) (F := F) (N := N) qH +
          signHandler (F := F) hp r fun u => (keys u).1)
        (adversary.main fun u => (keys u).1)) ({}, c)) fun fb =>
        expectedValue ((gameRunner fun u => (keys u).2).run (simulateQ
          (worldHandler (p := p) (F := F) (N := N) qH)
          (verify p F (keys fb.1.user).1 fb.1.message fb.1.signature)) fb.2) fun vc =>
          if Won ((fb.1, vc.1), vc.2.1) then (1 : ℝ≥0∞) else 0 := by
    have h : ∀ (X : StateT (GameState p F N) (OracleComp (GameSpec p F N))
        (Forgery Message (Signature p F) N × Bool)),
        expectedValue ((simulateQ (impl Bytes HashOutput)
          (simulateQ (realImpl fun u => (keys u).2) (X.run {}))).run c)
          (fun z => if Won z.1 then (1 : ℝ≥0∞) else 0) =
        expectedValue ((gameRunner fun u => (keys u).2).run X ({}, c))
          (fun w => if Won (w.1, w.2.1) then (1 : ℝ≥0∞) else 0) := by
      intro X
      simp only [gameRunner, expectedValue_map]
    unfold play
    rw [h]
    simp only [(gameRunner fun u => (keys u).2).run_bind, (gameRunner fun u => (keys u).2).run_pure,
      expectedValue_bind, expectedValue_pure]
  rw [hplay]
  unfold modelValue
  refine expectedValue_adversary_le hp hA _ _ hkeys qH r _ _ _ ?_ ?_ _ _ (related_init _ c)
  · intro w hw
    exact Runner.expectedValue_eq_zero verifyRunner _ (ModelOk qH r)
      (fun t s hs => not_modelOk_verify _ qH r t s hs) _
      (fun z hz => if_neg fun h => hz h.2.2) _ w.2 hw
  · intro forgery s₁ s₂ hR _
    refine expectedValue_verify_le _ qH r _ _ _ (fun z hz => if_neg fun h => hz h.2.2) ?_ s₁ s₂ hR
    intro verified t₁ t₂ hT _
    by_cases hwin : verified = true ∧ ¬ SigningTranscript.Contains t₁.1.2 forgery ∧ ModelOk qH r t₁
    · rw [if_pos hwin, if_pos]
      refine ⟨hwin.1, hT.over, ?_⟩
      rintro ⟨entry, hentry, h1, h2⟩
      exact hwin.2.1 ⟨⟨entry.1, entry.2⟩, hT.signed entry hentry, h1, h2⟩
    · rw [if_neg hwin]
      exact bot_le

end Sphincs.LeanSphincs
