import Sphincs.Proof.Reduction.Won
import Sphincs.Proof.Simulator.LazyReveal
import Sphincs.Proof.Infrastructure.Guarded

/-!
# The game of the keys of the lazy table

The game with revealed keys, under the simulator with the lazy table: the public keys are
revealed, then every query of the adversary and every hash call of the verification is one step
of a handler on the state of the game and of the simulator (`lazyStack`). What the game returns
is averaged step by step (`expectedValue_lazy_tableGame`, `expectedValue_lazy_play`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {N : ℕ}

/-- The queries of the game with revealed keys, answered by the simulator with the lazy
table. -/
noncomputable def lazyGame (hF : S.Describes F) :
    QueryImpl (GameSpec p F N) (StateT (SimState hp S N) ProbComp) :=
  fun t => simulateQ (lazySim (keyGraph hp S N)) (keysImpl hF t)

/-- The game with revealed keys under the simulator is the game under `lazyGame`. -/
theorem simulateQ_lazyGame {α : Type} (X : OracleComp (GameSpec p F N) α) :
    simulateQ (lazySim (keyGraph hp S N)) (simulateQ (keysImpl hF) X) =
      simulateQ (lazyGame hF) X :=
  simulateQ_comp _ _ _

theorem lazyGame_sample (n : ℕ) :
    lazyGame (hp := hp) (N := N) hF (.inl (.inl n)) = lazySample (keyGraph hp S N) n :=
  simulateQ_spec_query _ _

theorem lazyGame_hash (x : Bytes) :
    lazyGame (hp := hp) (N := N) hF (.inl (.inr x)) = lazyHash (keyGraph hp S N) x :=
  simulateQ_spec_query _ _

theorem lazyGame_walk (u : Fin N) (message : Message) :
    lazyGame (hp := hp) hF (.inr (.inl (u, message))) =
      simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message) := rfl

theorem lazyGame_tail (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    lazyGame (hp := hp) hF (.inr (.inr (u, index, selected))) =
      simulateQ (lazySim (keyGraph hp S N)) (revealTail hF u index selected) := rfl

/-- The queries of the adversary, answered by the game with revealed keys and the lazy table: a
handler on the state of the game and of the simulator. -/
noncomputable def lazyStack (hF : S.Describes F) (qH r : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (OracleWorld + SigningSpec Message (Signature p F) N)
      (StateT (GameState p F N × SimState hp S N) ProbComp) :=
  stack (worldHandler (p := p) (F := F) (N := N) qH + signHandler (F := F) hp r pk) (lazyGame hF)

/-- The hash calls of the verification, answered in the same way. -/
noncomputable def lazyWorld (hF : S.Describes F) (qH : ℕ) :
    QueryImpl OracleWorld (StateT (GameState p F N × SimState hp S N) ProbComp) :=
  stack (worldHandler (p := p) (F := F) (N := N) qH) (lazyGame hF)

/-- The hash calls and the samples of the adversary are answered as those of the
verification. -/
theorem lazyStack_world (qH r : ℕ) (pk : Fin N → PublicKey) (t : ℕ ⊕ Bytes) :
    lazyStack (hp := hp) hF qH r pk (.inl t) = lazyWorld hF qH t := rfl

/-- A sample of the adversary or of the verification. -/
theorem lazyWorld_sample_run (qH n : ℕ) (g : GameState p F N) (z : SimState hp S N) :
    (lazyWorld hF qH (.inl n)).run (g, z) =
      (fun w : Fin (n + 1) × SimState hp S N => (w.1, (g, w.2))) <$>
        (lazySample (keyGraph hp S N) n).run z := by
  change (fun a : (Fin (n + 1) × GameState p F N) × SimState hp S N => (a.1.1, (a.1.2, a.2))) <$>
      (simulateQ (lazyGame hF)
        ((liftM ((GameSpec p F N).query (.inl (.inl n))) : OracleComp (GameSpec p F N) _) >>=
          fun a => pure (a, g))).run z = _
  rw [simulateQ_bind, simulateQ_spec_query, lazyGame_sample, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- A hash call of the adversary or of the verification: within the budget, a hash call with
the lazy table. -/
theorem lazyWorld_hash_run (qH : ℕ) (x : Bytes) (g : GameState p F N) (z : SimState hp S N) :
    (lazyWorld hF qH (.inr x)).run (g, z) =
      if g.hashes < qH then
        (fun w : HashOutput × SimState hp S N =>
            (w.1, (({ g with hashes := g.hashes + 1 } : GameState p F N), w.2))) <$>
          (lazyHash (keyGraph hp S N) x).run z
      else pure (default, (({ g with over := true } : GameState p F N), z)) := by
  change (fun a : (HashOutput × GameState p F N) × SimState hp S N => (a.1.1, (a.1.2, a.2))) <$>
      (simulateQ (lazyGame hF)
        (if g.hashes < qH then
          (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
            (liftM ((GameSpec p F N).query (.inl (.inr x))) :
              OracleComp (GameSpec p F N) HashOutput)
        else pure (default, { g with over := true }))).run z = _
  by_cases hlt : g.hashes < qH
  · rw [if_pos hlt, if_pos hlt, simulateQ_map, simulateQ_spec_query, lazyGame_hash,
      StateT.run_map, Functor.map_map]
  · rw [if_neg hlt, if_neg hlt, simulateQ_pure, StateT.run_pure, map_pure]

/-- A signing request: answered before, the same answer; within the budget of its user, a
signature with two queries to the key; no answer otherwise. -/
theorem lazyStack_sign_run (qH r : ℕ) (pk : Fin N → PublicKey)
    (request : SignRequest Message N) (g : GameState p F N) (z : SimState hp S N) :
    (lazyStack hF qH r pk (.inr request)).run (g, z) =
      match g.answer request with
      | some answer => pure (answer, (g, z))
      | none =>
        if g.requests request.user < r then
          (fun w : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) ×
              SimState hp S N =>
            (w.1.map Prod.fst, (({ g with
              signed := g.signed ++ [(request, w.1.map Prod.fst)],
              opened := g.opened ++ (w.1.map fun s => (request.user, s.2)).toList } :
                GameState p F N), w.2))) <$>
            (simulateQ (lazyGame hF)
              (signVia hp (pk request.user) request.user request.message)).run z
        else pure (none, (({ g with over := true } : GameState p F N), z)) := by
  change (fun a : (Option (Signature p F) × GameState p F N) × SimState hp S N =>
      (a.1.1, (a.1.2, a.2))) <$> (simulateQ (lazyGame hF)
      (match g.answer request with
      | some answer => pure (answer, g)
      | none =>
        if g.requests request.user < r then
          (fun found => (found.map Prod.fst, { g with
              signed := g.signed ++ [(request, found.map Prod.fst)],
              opened := g.opened ++ (found.map fun s => (request.user, s.2)).toList })) <$>
            LeanSphincs.signVia hp (pk request.user) request.user request.message
        else pure (none, { g with over := true }))).run z = _
  cases hans : g.answer request with
  | some answer =>
    dsimp only
    rw [simulateQ_pure, StateT.run_pure, map_pure]
  | none =>
    dsimp only
    by_cases hlt : g.requests request.user < r
    · rw [if_pos hlt, if_pos hlt, simulateQ_map, StateT.run_map, Functor.map_map]
    · rw [if_neg hlt, if_neg hlt, simulateQ_pure, StateT.run_pure, map_pure]

/-- **The game with given public keys, step by step**: the run of the adversary, then the
verification of its forgery. -/
theorem expectedValue_lazy_play (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (pk : Fin N → PublicKey) (z : SimState hp S N)
    (f : Outcome p F N × SimState hp S N → ℝ≥0∞) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z) f =
      expectedValue ((simulateQ (lazyStack hF qH r pk) (adversary.main pk)).run ({}, z))
        fun a => expectedValue ((simulateQ (lazyWorld hF qH)
            (verify p F (pk a.1.user) a.1.message a.1.signature)).run a.2)
          fun b => f (((a.1, b.1), b.2.1), b.2.2) := by
  unfold play
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, expectedValue_bind]
  unfold lazyStack
  rw [simulateQ_stack, expectedValue_map]
  refine congrArg (expectedValue _) (funext fun a => ?_)
  dsimp only
  rw [StateT.run_bind]
  simp only [StateT.run_pure, bind_pure_comp]
  unfold lazyWorld
  rw [simulateQ_map, StateT.run_map, simulateQ_stack, Functor.map_map, expectedValue_map]

/-- **The game with revealed keys, step by step**: the reveal of the public keys, then the game
with these keys if they differ. -/
theorem expectedValue_lazy_tableGame (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (z : SimState hp S N)
    (f : Option ((Fin N → PublicKey) × Outcome p F N) × SimState hp S N → ℝ≥0∞) :
    expectedValue ((simulateQ (lazySim (keyGraph hp S N)) (tableGame hF qH r adversary)).run z) f =
      expectedValue ((simulateQ (lazySim (keyGraph hp S N))
          (sequenceFin N fun u => revealPublicKey u)).run z)
        fun a => open Classical in
          if Function.Injective a.1 then
            expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary a.1)).run a.2)
              fun b => f (some (a.1, b.1), b.2)
          else f (none, a.2) := by
  unfold tableGame
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine congrArg (expectedValue _) (funext fun a => ?_)
  by_cases hinj : Function.Injective a.1
  · rw [if_pos hinj, if_pos hinj, simulateQ_map, StateT.run_map, expectedValue_map,
      simulateQ_lazyGame]
  · rw [if_neg hinj, if_neg hinj, simulateQ_pure, StateT.run_pure, expectedValue_pure]

end Sphincs.LeanSphincs
