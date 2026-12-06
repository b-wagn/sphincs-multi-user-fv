import Sphincs.Proof.Infrastructure.Coupled
import Sphincs.Proof.Reduction.Replay
import Sphincs.Proof.Reduction.TableGame

/-!
# The two games, run query by query

The game of the model counts the hash calls of every source and keeps the table of the signing
requests; it signs every request with the secret key. The game of the reduction (`play`) keeps
its own state and has budgets.

Both run, from a state and a cache of the lazy random oracle, as probabilistic computations.
This file gives the two ways to run (`modelRunner` with `verifyRunner` for the verification, and
`gameRunner`), and what one query does in each.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof

variable {p : Params} {F : FewTime} {N : ℕ}

/-- The state of the game of the model: the hash counts, the table of the signing requests, and
the cache of the random oracle. -/
abbrev ModelState (p : Params) (F : FewTime) (N : ℕ) :=
  (HashCounts × QueryLog (SigningSpec Message (Signature p F) N)) × Eager.Cache Bytes HashOutput

/-- The oracles of the adversary in the model, run from a state. -/
noncomputable def modelRunner :
    Runner (CountedRun OracleWorld Message (Signature p F) N) (ModelState p F N) where
  run x s := (fun w => (w.1.1.1, ((s.1.1 + Multiplicative.toAdd w.1.1.2, w.1.2), w.2))) <$>
    (simulateQ (impl Bytes HashOutput) ((WriterT.run x).run s.1.2)).run s.2
  run_pure a s := by
    simp
  run_bind x f s := by
    simp only [WriterT.run_bind, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left,
      simulateQ_map, StateT.run_map, Functor.map_map]
    refine bind_congr fun w => ?_
    simp [add_assoc]

/-- A computation that counts its hash calls, as the verification in the model, run from a
state. -/
noncomputable def verifyRunner :
    Runner (AddWriterT HashCounts (OracleComp OracleWorld)) (ModelState p F N) where
  run x s := (fun w => (w.1.1, ((s.1.1 + Multiplicative.toAdd w.1.2, s.1.2), w.2))) <$>
    (simulateQ (impl Bytes HashOutput) (WriterT.run x)).run s.2
  run_pure a s := by
    simp
  run_bind x f s := by
    simp only [WriterT.run_bind, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left,
      simulateQ_map, StateT.run_map, Functor.map_map]
    refine bind_congr fun w => ?_
    simp [add_assoc]

/-- The game of the reduction with secret keys, run from a state. -/
noncomputable def gameRunner (sk : Fin N → SecretKey) :
    Runner (StateT (GameState p F N) (OracleComp (GameSpec p F N)))
      (GameState p F N × Eager.Cache Bytes HashOutput) where
  run x s := (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (impl Bytes HashOutput) (simulateQ (realImpl sk) (x.run s.1))).run s.2
  run_pure a s := by
    simp
  run_bind x f s := by
    simp only [StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

/-! ## One query in the model -/

/-- A hash call or a sample of the adversary: it is counted and answered. -/
theorem modelRunner_run_world (cost : OracleWorld.Domain → ℕ) (sk : Fin N → SecretKey)
    (t : OracleWorld.Domain) (s : ModelState p F N) :
    modelRunner.run (adversaryOracles cost (scheme p F) sk (.inl t)) s =
      (fun w => (w.1, ((s.1.1 + HashCounts.single .adversary (cost t), s.1.2), w.2))) <$>
        (impl Bytes HashOutput t).run s.2 := by
  have h : adversaryOracles cost (scheme p F) sk (.inl t) =
      (do AddWriterT.addTell (HashCounts.single .adversary (cost t))
          liftM (liftM (OracleWorld.query t) :
            StateT (QueryLog (SigningSpec Message (Signature p F) N))
              (OracleComp OracleWorld) _)) := by
    rfl
  rw [h]
  simp [modelRunner]

/-- A hash call or a sample of the verification: it is counted and answered. -/
theorem verifyRunner_run (cost : OracleWorld.Domain → ℕ) (t : OracleWorld.Domain)
    (s : ModelState p F N) :
    (verifyRunner (p := p) (F := F) (N := N)).run
        (addCostOracle (fun t => HashCounts.single .verifier (cost t)) t) s =
      (fun w => (w.1, ((s.1.1 + HashCounts.single .verifier (cost t), s.1.2), w.2))) <$>
        (impl Bytes HashOutput t).run s.2 := by
  simp [verifyRunner, addCostOracle]

theorem run_liftM_counted {β : Type} (X : OracleComp OracleWorld β)
    (log : QueryLog (SigningSpec Message (Signature p F) N)) :
    (WriterT.run (liftM X : CountedRun OracleWorld Message (Signature p F) N β)).run log =
      (fun a => ((a, 1), log)) <$> X := by
  have h : WriterT.run (liftM X : CountedRun OracleWorld Message (Signature p F) N β) =
      (fun a => (a, 1)) <$> (liftM X : StateT (QueryLog (SigningSpec Message (Signature p F) N))
        (OracleComp OracleWorld) β) := rfl
  rw [h]
  simp

theorem run_modify_counted (g : QueryLog (SigningSpec Message (Signature p F) N) →
      QueryLog (SigningSpec Message (Signature p F) N))
    (log : QueryLog (SigningSpec Message (Signature p F) N)) :
    (WriterT.run (modify g : CountedRun OracleWorld Message (Signature p F) N PUnit)).run log =
      pure ((⟨⟩, 1), g log) := by
  have h : WriterT.run (modify g : CountedRun OracleWorld Message (Signature p F) N PUnit) =
      (fun a => (a, 1)) <$> (modify g : StateT (QueryLog (SigningSpec Message (Signature p F) N))
        (OracleComp OracleWorld) PUnit) := rfl
  rw [h]
  simp

/-- A signing request: the signer signs and its hash calls are counted, and the request is
recorded with its answer. -/
theorem modelRunner_run_sign (cost : OracleWorld.Domain → ℕ) (sk : Fin N → SecretKey)
    (request : SignRequest Message N) (s : ModelState p F N) :
    modelRunner.run (adversaryOracles cost (scheme p F) sk (.inr request)) s =
      (fun w => (w.1.1, ((s.1.1 + w.1.2, s.1.2 ++ [⟨request, w.1.1⟩]), w.2))) <$>
        (simulateQ (impl Bytes HashOutput) (countQueries
          (fun t => HashCounts.single .signer (cost t))
          (sign p F (sk request.user) request.message))).run s.2 := by
  have h : adversaryOracles cost (scheme p F) sk (.inr request) =
      signingOracle cost (scheme p F) sk request := rfl
  rw [h]
  simp [modelRunner, signingOracle, run_liftM_counted, run_modify_counted]
  rfl

/-! ## One query in the game of the reduction -/

theorem simulateQ_impl_realImpl_inl (sk : Fin N → SecretKey) (t : OracleWorld.Domain) :
    simulateQ (impl Bytes HashOutput) (realImpl (p := p) (F := F) sk (.inl t)) =
      impl Bytes HashOutput t :=
  simulateQ_spec_query _ _

/-- A sample is answered. -/
theorem gameRunner_run_sample (sk : Fin N → SecretKey) (qH : ℕ) (n : ℕ)
    (s : GameState p F N × Eager.Cache Bytes HashOutput) :
    (gameRunner sk).run (worldHandler qH (.inl n)) s =
      (fun w => (w.1, (s.1, w.2))) <$> (impl Bytes HashOutput (.inl n)).run s.2 := by
  simp [gameRunner, worldHandler]
  rw [simulateQ_impl_realImpl_inl]

/-- A hash call is counted and answered within the budget, and not answered beyond it. -/
theorem gameRunner_run_hash (sk : Fin N → SecretKey) (qH : ℕ) (x : Bytes)
    (s : GameState p F N × Eager.Cache Bytes HashOutput) :
    (gameRunner sk).run (worldHandler qH (.inr x)) s =
      if s.1.hashes < qH then
        (fun w => (w.1, ({ s.1 with hashes := s.1.hashes + 1 }, w.2))) <$>
          (impl Bytes HashOutput (.inr x)).run s.2
      else pure (default, ({ s.1 with over := true }, s.2)) := by
  by_cases h : s.1.hashes < qH
  · simp [gameRunner, worldHandler, h]
    rw [simulateQ_impl_realImpl_inl]
  · simp [gameRunner, worldHandler, h]

/-- A signing request: answered from memory, or signed within the budget of its user, or not
answered beyond it. -/
theorem gameRunner_run_sign (hp : p.Valid) (r : ℕ) (pk : Fin N → PublicKey)
    (sk : Fin N → SecretKey) (request : SignRequest Message N)
    (s : GameState p F N × Eager.Cache Bytes HashOutput) :
    (gameRunner sk).run (signHandler hp r pk request) s =
      match s.1.answer request with
      | some answer => pure (answer, s)
      | none =>
        if s.1.requests request.user < r then
          (fun w => (w.1.map Prod.fst, ({ s.1 with
              signed := s.1.signed ++ [(request, w.1.map Prod.fst)],
              opened := s.1.opened ++ (w.1.map fun x => (request.user, x.2)).toList }, w.2))) <$>
            (simulateQ (impl Bytes HashOutput) (simulateQ (realImpl sk)
              (signVia hp (pk request.user) request.user request.message))).run s.2
        else pure (none, ({ s.1 with over := true }, s.2)) := by
  rcases ha : s.1.answer request with _ | answer
  · by_cases h : s.1.requests request.user < r
    · simp [gameRunner, signHandler, ha, h]
    · simp [gameRunner, signHandler, ha, h]
  · simp [gameRunner, signHandler, ha]

end Sphincs.LeanSphincs
