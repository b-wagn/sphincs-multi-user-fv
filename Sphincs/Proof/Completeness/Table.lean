import Sphincs.Proof.Infrastructure.Eager

/-!
# A run with a table is a run under one hash function

When the answers of the random oracle on a set `P` of inputs are those of a table and the other
inputs are answered lazily, every result of a run is a result under one hash function: the table
on `P`, and elsewhere what the run cached.
-/

open OracleComp OracleSpec

namespace Sphincs.Proof.Eager

open Sphincs.RandomOracleModel

variable {D R α : Type} [DecidableEq D] [SampleableType R] (P : D → Prop) [DecidablePred P]

/-- The run with the hash oracle answered by one function. -/
noncomputable def answerImpl (H : D → R) : QueryImpl (World D R) ProbComp :=
  OracleComp.unifFwdAnswerImpl (fun x => (H x : Id R))

omit [DecidableEq D] [SampleableType R] in
theorem answerImpl_hash (H : D → R) (x : D) : answerImpl H (.inr x) = pure (H x) := rfl

omit [DecidableEq D] [SampleableType R] in
theorem mem_support_answerImpl_sample (H : D → R) (n : ℕ) (u : Fin (n + 1)) :
    u ∈ support (answerImpl H (.inl n)) := by
  simp [answerImpl, OracleComp.unifFwdAnswerImpl]

/-- A run with a table keeps what is cached, and each of its results is a result under every
hash function that extends the table and the final cache. -/
theorem mem_support_answerImpl_of_mem_support_eager (g : {x // P x} → R)
    (oa : OracleComp (World D R) α) :
    ∀ (c : Cache D R) (z : α × Cache D R),
      z ∈ support ((simulateQ (eagerImpl P g) oa).run c) →
        (∀ x y, c x = some y → z.2 x = some y) ∧
          ∀ H : D → R, (∀ a : {x // P x}, H a.1 = g a) →
            (∀ x y, ¬P x → z.2 x = some y → H x = y) →
              z.1 ∈ support (simulateQ (answerImpl H) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ _ _ => by simp⟩
  | query_bind t oa ih =>
    intro c z hz
    rw [Sphincs.Proof.simulateQ_run_query_bind, support_bind] at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨⟨u, c₁⟩, hstep, hz⟩ := hz
    obtain ⟨hmono, hfun⟩ := ih u c₁ z hz
    rcases t with n | x
    · -- a uniform sample
      have hc : c₁ = c := by
        change (u, c₁) ∈ support ((sampleStep n).run c) at hstep
        rw [sampleStep_run, support_map] at hstep
        obtain ⟨u', -, h⟩ := hstep
        exact (congrArg Prod.snd h).symm
      subst hc
      refine ⟨hmono, fun H hg hc => ?_⟩
      rw [simulateQ_bind, simulateQ_spec_query, support_bind]
      simp only [Set.mem_iUnion]
      exact ⟨u, mem_support_answerImpl_sample H n u, hfun H hg hc⟩
    · -- a hash call
      change (u, c₁) ∈ support ((hashEager P g x).run c) at hstep
      have key : (∀ x' y, c x' = some y → c₁ x' = some y) ∧
          ∀ H : D → R, (∀ a : {x // P x}, H a.1 = g a) →
            (∀ x' y, ¬P x' → c₁ x' = some y → H x' = y) → H x = u := by
        by_cases hx : P x
        · rw [hashEager, dif_pos hx, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact ⟨fun _ _ h => h, fun H hg _ => hg ⟨x, hx⟩⟩
        · rw [hashEager, dif_neg hx, hashStep_run] at hstep
          rcases hcx : c x with _ | v
          · rw [hcx] at hstep
            simp only [support_map, Set.mem_image] at hstep
            obtain ⟨u', -, h⟩ := hstep
            rw [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨fun x' y h => ?_, fun H _ hc => hc x u' hx (by simp)⟩
            by_cases hxx : x' = x
            · subst hxx
              rw [hcx] at h
              exact absurd h (by simp)
            · rw [QueryCache.cacheQuery_of_ne _ _ hxx]
              exact h
          · rw [hcx] at hstep
            simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            exact ⟨fun _ _ h => h, fun H _ hc => hc x u hx hcx⟩
      refine ⟨fun x' y h => hmono x' y (key.1 x' y h), fun H hg hc => ?_⟩
      have hu : H x = u := key.2 H hg fun x' y hx' h => hc x' y hx' (hmono x' y h)
      rw [simulateQ_bind, simulateQ_spec_query, answerImpl_hash, pure_bind, hu]
      exact hfun H hg hc

variable [Inhabited R]

/-- The hash function of a table and a cache: the table on `P`, the cache elsewhere. -/
def extend (g : {x // P x} → R) (c : Cache D R) : D → R :=
  fun x => if h : P x then g ⟨x, h⟩ else (c x).getD default

omit [DecidableEq D] [SampleableType R] in
theorem extend_of_mem (g : {x // P x} → R) (c : Cache D R) (a : {x // P x}) :
    extend P g c a.1 = g a := by
  simp [extend, a.2]

/-- **A run with a table is a run under one hash function** that extends the table. -/
theorem exists_mem_support_answerImpl (g : {x // P x} → R) (oa : OracleComp (World D R) α)
    (c : Cache D R) {z : α × Cache D R}
    (hz : z ∈ support ((simulateQ (eagerImpl P g) oa).run c)) :
    ∃ H : D → R, (∀ a : {x // P x}, H a.1 = g a) ∧
      z.1 ∈ support (simulateQ (answerImpl H) oa) :=
  ⟨extend P g z.2, extend_of_mem P g z.2,
    (mem_support_answerImpl_of_mem_support_eager P g oa c z hz).2 _ (extend_of_mem P g z.2)
      fun x y hx h => by simp [extend, hx, h]⟩

end Sphincs.Proof.Eager
