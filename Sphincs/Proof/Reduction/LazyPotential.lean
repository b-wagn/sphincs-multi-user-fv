import Sphincs.Proof.Reduction.LazySign

/-!
# Potentials of the game with the lazy table

A potential of the game is a function of its state whose expectation no query of the adversary
raises, as long as the invariant holds. Its value at the start then bounds the expectation of
whatever it bounds at the end (`expectedValue_lazy_play_le`). The queries are: a hash call within
the budget, a query beyond a budget, and a signature (`expectedValue_lazyStack_le`).

Two potentials:

* the cost of the guesses, plus `2N / 2^256 + 2 · sharing pk / 2^128` per hash call that the
  adversary still has (`costPot`);
* the flag, plus `sharing pk / 2^128` per hash call that the adversary still has (`flagPot`).

Here `sharing pk` bounds the number of users with one parameter (`Reduction/LazyHash.lean`).

A signature changes neither: its hash calls are calls of the message digest.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}
  {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}

/-! ## The steps of a potential -/

/-- **The steps of a potential.** A function of the state that a hash call within the budget, a
query beyond a budget and a signature do not raise in expectation is not raised by any query of
the adversary. -/
theorem expectedValue_lazyStack_le (qH r : ℕ)
    (Φ : GameState p F N × SimState hp S N → ℝ≥0∞)
    (hhash : ∀ (x : Bytes) (g : GameState p F N) (z : SimState hp S N), LInv hG pk (g, z) →
      g.hashes < qH →
      expectedValue ((lazyHash (keyGraph hp S N) x).run z)
        (fun w => Φ (({ g with hashes := g.hashes + 1 } : GameState p F N), w.2)) ≤ Φ (g, z))
    (hover : ∀ (g : GameState p F N) (z : SimState hp S N), LInv hG pk (g, z) →
      Φ (({ g with over := true } : GameState p F N), z) ≤ Φ (g, z))
    (hsign : ∀ (request : SignRequest Message N) (g : GameState p F N) (z : SimState hp S N),
      LInv hG pk (g, z) → g.answer request = none → g.requests request.user < r →
      expectedValue ((simulateQ (lazyGame hF)
          (signVia hp (pk request.user) request.user request.message)).run z)
        (fun w => Φ (({ g with
          signed := g.signed ++ [(request, w.1.map Prod.fst)],
          opened := g.opened ++ (w.1.map fun s => (request.user, s.2)).toList } :
            GameState p F N), w.2)) ≤ Φ (g, z)) :
    ∀ t s, LInv hG pk s →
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

/-- **A potential bounds the game.** A function of the state that no query of the adversary
raises in expectation bounds, at the start, the expectation of every function of the outcome
that it bounds at the end. -/
theorem expectedValue_lazy_play_le (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (Φ : GameState p F N × SimState hp S N → ℝ≥0∞)
    (hstep : ∀ t s, LInv hG pk s →
      expectedValue ((lazyStack hF qH r pk t).run s) (fun w => Φ w.2) ≤ Φ s)
    {z : SimState hp S N} (hz : KInv hG pk [] z)
    (f : Outcome p F N × SimState hp S N → ℝ≥0∞)
    (hf : ∀ (forgery : Forgery Message (Signature p F) N) (verified : Bool)
      (s : GameState p F N × SimState hp S N), LInv hG pk s →
      f (((forgery, verified), s.1), s.2) ≤ Φ s) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z) f ≤
      Φ ({}, z) := by
  rw [expectedValue_lazy_play]
  refine expectedValue_simulateQ_le_of_inv' (lazyStack hF qH r pk) (LInv hG pk)
    (preservesInv_lazyStack qH r) Φ hstep (adversary.main pk) ({}, z) hz _ fun a ha => ?_
  exact expectedValue_simulateQ_le_of_inv' (lazyWorld hF qH) (LInv hG pk)
    (preservesInv_lazyWorld qH) Φ (fun t s hs => hstep (.inl t) s hs) _ a.2 ha _
    fun b hb => hf a.1 b.1 b.2 hb

/-- The budget that is left, one hash call later. -/
theorem budget_succ {qH n : ℕ} (h : n < qH) (c : ℝ≥0∞) :
    ((qH - n : ℕ) : ℝ≥0∞) * c = ((qH - (n + 1) : ℕ) : ℝ≥0∞) * c + c := by
  obtain ⟨k, hk⟩ : ∃ k, qH - n = k + 1 := ⟨qH - n - 1, by omega⟩
  have hk' : qH - (n + 1) = k := by omega
  rw [hk, hk', Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! ## The cost of the guesses -/

/-- The potential of the cost of the guesses: the cost so far, and what the hash calls that the
adversary still has can add. -/
noncomputable def costPot (pk : Fin N → PublicKey) (qH : ℕ)
    (s : GameState p F N × SimState hp S N) : ℝ≥0∞ :=
  s.2.2.cost + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (2 * N / 2 ^ 256 + 2 * sharing pk / 2 ^ 128)

theorem costPot_step (qH r : ℕ) :
    ∀ t (s : GameState p F N × SimState hp S N), LInv hG pk s →
      expectedValue ((lazyStack hF qH r pk t).run s) (fun w => costPot pk qH w.2) ≤
        costPot pk qH s := by
  refine expectedValue_lazyStack_le qH r (costPot pk qH) (fun x g z h hlt => ?_)
    (fun g z _ => le_rfl)
    (fun request g z h _ _ => ?_)
  · refine expectedValue_le_of_support fun w hw => ?_
    have hcost := Layout.cost_le_of_mem_lazyHash h.params hw
    change w.2.2.cost + ((qH - (g.hashes + 1) : ℕ) : ℝ≥0∞) * _ ≤
      z.2.cost + ((qH - g.hashes : ℕ) : ℝ≥0∞) * _
    rw [budget_succ hlt, ← add_assoc, add_right_comm]
    exact add_le_add_left hcost _
  · refine expectedValue_le_of_support fun w hw => ?_
    change w.2.2.cost + _ ≤ z.2.cost + _
    rw [(cost_flag_of_mem_signVia hw).1]

/-- **The cost of the guesses in the game**: at most `2N / 2^256 + 2 · sharing pk / 2^128` per
hash call of the adversary and of the verification. -/
theorem expectedValue_cost_le (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    {z : SimState hp S N} (hz : KInv hG pk [] z) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z)
        (fun b => b.2.2.cost) ≤
      z.2.cost + (qH : ℝ≥0∞) * (2 * N / 2 ^ 256 + 2 * sharing pk / 2 ^ 128) :=
  expectedValue_lazy_play_le qH r adversary (costPot pk qH) (costPot_step qH r) hz _
    fun _ _ _ _ => le_self_add

/-! ## The flag -/

/-- The potential of the flag: the flag, and the chance of the hash calls that the adversary
still has to set it. -/
noncomputable def flagPot (pk : Fin N → PublicKey) (qH : ℕ)
    (s : GameState p F N × SimState hp S N) : ℝ≥0∞ :=
  (if s.2.1.flag = true then 1 else 0) + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)

theorem flagPot_step (qH r : ℕ) :
    ∀ t (s : GameState p F N × SimState hp S N), LInv hG pk s →
      expectedValue ((lazyStack hF qH r pk t).run s) (fun w => flagPot pk qH w.2) ≤
        flagPot pk qH s := by
  refine expectedValue_lazyStack_le qH r (flagPot pk qH) (fun x g z h hlt => ?_)
    (fun g z _ => le_rfl)
    (fun request g z h _ _ => ?_)
  · change expectedValue _ (fun w : HashOutput × SimState hp S N =>
        (if w.2.1.flag = true then (1 : ℝ≥0∞) else 0) +
        ((qH - (g.hashes + 1) : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)) ≤
      (if z.1.flag = true then 1 else 0) +
        ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)
    rw [expectedValue_add, budget_succ hlt, ← add_assoc, add_right_comm]
    exact add_le_add (Layout.expectedValue_flag_lazyHash_le h.params h.fresh x)
      (expectedValue_le_of_le _ fun _ => le_rfl)
  · refine expectedValue_le_of_support fun w hw => ?_
    change (if w.2.1.flag = true then (1 : ℝ≥0∞) else 0) + _ ≤
      (if z.1.flag = true then 1 else 0) + _
    rw [(cost_flag_of_mem_signVia hw).2]

/-- **The flag in the game**: set with probability at most `sharing pk / 2^128` per hash call
of the adversary and of the verification. -/
theorem expectedValue_flag_le (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    {z : SimState hp S N} (hz : KInv hG pk [] z) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z)
        (fun b => if b.2.1.flag = true then 1 else 0) ≤
      (if z.1.flag = true then 1 else 0) + (qH : ℝ≥0∞) * (sharing pk / 2 ^ 128) :=
  expectedValue_lazy_play_le qH r adversary (flagPot pk qH) (flagPot_step qH r) hz _
    fun _ _ _ _ => le_self_add

end Sphincs.LeanSphincs
