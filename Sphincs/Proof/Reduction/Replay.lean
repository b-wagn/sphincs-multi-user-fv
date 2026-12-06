import Sphincs.Proof.Completeness.Agrees
import Sphincs.Proof.Infrastructure.Eager

/-!
# A program with hash calls only, run again

A program that calls the hash oracle and nothing else only adds to the cache of the lazy random
oracle. Run again from a cache that holds what its first run left, it finds every answer in the
cache: it returns the same value and leaves the cache as it is.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.RandomOracleModel Sphincs.Proof

variable {α : Type}

/-- A hash call and its continuation, under the lazy random oracle. -/
theorem run_hash_bind (input : Bytes) (rest : HashOutput → OracleComp OracleWorld α)
    (c : Eager.Cache Bytes HashOutput) :
    (simulateQ (impl Bytes HashOutput) (Hashing.hash input >>= rest)).run c =
      (Eager.hashStep input).run c >>= fun z =>
        (simulateQ (impl Bytes HashOutput) (rest z.1)).run z.2 := by
  rw [simulateQ_bind, simulateQ_hash, StateT.run_bind]
  rfl

/-- **A program with hash calls only, run again.** A run only adds to the cache, and from every
cache that holds what the run left the program returns the same value and changes nothing. -/
theorem Agrees.replay {x : OracleComp OracleWorld α} {y : Det α} (h : Agrees x y)
    (c : Eager.Cache Bytes HashOutput) (w : α × Eager.Cache Bytes HashOutput)
    (hw : w ∈ support ((simulateQ (impl Bytes HashOutput) x).run c)) :
    c ≤ w.2 ∧ ∀ c', w.2 ≤ c' →
      (simulateQ (impl Bytes HashOutput) x).run c' = Pure.pure (w.1, c') := by
  obtain ⟨program, rfl, -⟩ := h
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw ⊢
    subst hw
    exact ⟨le_rfl, fun c' _ => rfl⟩
  | query_bind input rest ih =>
    have hstep : simulateQ (hashImpl (OracleComp OracleWorld))
        (liftM (HashSpec.query input) >>= rest) =
          Hashing.hash input >>= fun u => simulateQ (hashImpl (OracleComp OracleWorld)) (rest u) := by
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [hstep] at hw ⊢
    rw [run_hash_bind, Eager.hashStep_run] at hw
    have key : ∀ u : HashOutput, ∀ c₁ : Eager.Cache Bytes HashOutput, c ≤ c₁ → c₁ input = some u →
        w ∈ support ((simulateQ (impl Bytes HashOutput)
          (simulateQ (hashImpl (OracleComp OracleWorld)) (rest u))).run c₁) →
        c ≤ w.2 ∧ ∀ c', w.2 ≤ c' →
          (simulateQ (impl Bytes HashOutput) (Hashing.hash input >>= fun u =>
            simulateQ (hashImpl (OracleComp OracleWorld)) (rest u))).run c' =
              Pure.pure (w.1, c') := by
      intro u c₁ hc hu hw'
      obtain ⟨hle, hrun⟩ := ih u c₁ hw'
      refine ⟨hc.trans hle, fun c' hc' => ?_⟩
      rw [run_hash_bind, Eager.hashStep_run, hc' (hle hu)]
      exact (pure_bind _ _).trans (hrun c' hc')
    rcases hc : c input with _ | u
    · rw [hc] at hw
      simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hw
      obtain ⟨z, ⟨u, -, rfl⟩, hw⟩ := hw
      exact key u _ (QueryCache.le_cacheQuery c hc) (QueryCache.cacheQuery_self c input u) hw
    · rw [hc] at hw
      simp only [pure_bind] at hw
      exact key u c le_rfl hc hw

end Sphincs.LeanSphincs
