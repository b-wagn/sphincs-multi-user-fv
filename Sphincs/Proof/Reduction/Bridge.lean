import Sphincs.Proof.Reduction.BridgeKeys
import Sphincs.Proof.Reduction.LazyBound

/-!
# From the game of the model to the game of the reduction

The advantage in the game of the model, for an adversary whose own hash calls and whose forgery's
verification together take at most `qH` hash calls and who asks every user for at most `r`
signatures, is at most the probability to win the game of the reduction with these budgets, on
the average over the seeds of the keys (`advantage_le_average_seededGame`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof Sphincs.Cover

variable {p : Params} {F : FewTime} {N : ℕ}

/-- The experiment of the model, phase by phase. -/
theorem experiment_eq (cost : OracleWorld.Domain → ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N) :
    experiment cost (scheme p F) adversary =
      (countQueries (fun t => HashCounts.single .keygen (cost t))
          (Vector.ofFnM fun _ : Fin N => keygen p) >>= fun ka =>
        (simulateQ (adversaryOracles cost (scheme p F) fun user => ka.1[user].2)
            (adversary.main fun user => ka.1[user].1)).run.run [] >>= fun fb =>
          countQueries (fun t => HashCounts.single .verifier (cost t))
              (verify p F ka.1[fb.1.1.user].1 fb.1.1.message fb.1.1.signature) >>= fun vc =>
            pure {
              wins := vc.1 && decide (¬SigningTranscript.Contains fb.2 fb.1.1)
              requests := SigningTranscript.requests fb.2
              hashes := ka.2 + Multiplicative.toAdd fb.1.2 + vc.2 }) :=
  rfl

/-- The runs of the experiment in which the forgery verifies and is new and the bounds hold, by
the keys. -/
theorem expectedValue_experiment_le (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (c : Eager.Cache Bytes HashOutput) :
    expectedValue ((simulateQ (impl Bytes HashOutput)
        (experiment (hashCost Bytes HashOutput) (scheme p F) adversary)).run c)
      (fun w => open Classical in
        if w.1.wins = true ∧
          (∑ source ∈ ({.adversary, .verifier} : Finset HashSource), w.1.hashes source ≤ qH) ∧
            ∀ u, w.1.requests u ≤ r then (1 : ℝ≥0∞) else 0) ≤
      expectedValue ((simulateQ (impl Bytes HashOutput)
          (Vector.ofFnM fun _ : Fin N => keygen p)).run c)
        fun ka => modelValue qH r adversary (fun u => ka.1[u]) ka.2 := by
  classical
  rw [experiment_eq, run_countQueries
    (fun t => HashCounts.single .keygen (hashCost Bytes HashOutput t))
    (Vector.ofFnM fun _ : Fin N => keygen p) c]
  simp only [simulateQ_bind, StateT.run_bind, expectedValue_bind, simulateQ_pure, StateT.run_pure,
    expectedValue_pure, expectedValue_map]
  refine expectedValue_mono _ fun ka => ?_
  simp only [modelValue, modelRunner, verifyRunner, countQueries, simulateQ_map, StateT.run_map,
    expectedValue_map]
  refine expectedValue_mono _ fun fb => ?_
  refine expectedValue_mono _ fun vc => ?_
  by_cases h : (vc.1.1 && decide ¬SigningTranscript.Contains fb.1.2 fb.1.1.1) = true ∧
      (∑ x ∈ ({.adversary, .verifier} : Finset HashSource),
        (ka.1.2 + Multiplicative.toAdd fb.1.1.2 + Multiplicative.toAdd vc.1.2) x ≤ qH) ∧
      ∀ u : Fin N, SigningTranscript.requests fb.1.2 u ≤ r
  · rw [if_pos h, if_pos]
    obtain ⟨hw, hh, hr⟩ := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨hw.1, hw.2, And.intro ?_ hr⟩
    rw [Finset.sum_pair (by decide)] at hh
    simp only [Pi.add_apply, zero_add] at hh ⊢
    omega
  · rw [if_neg h]
    exact bot_le

/-- **From the game of the model to the game of the reduction.** For an adversary whose own
hash calls and the verification of whose forgery take at most `qH` hash calls, and who asks
every user for at most `r` signatures, the advantage is at most the probability to win the game
with budgets from uniform seeds. -/
theorem advantage_le_average_seededGame (hp : p.Valid) (hA : F.Agrees) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (hH : HasHashBound (scheme p F) {.adversary, .verifier} adversary qH)
    (hR : HasRequestBound (scheme p F) adversary r) :
    advantage (scheme p F) adversary ≤ average fun seeds : Fin N → Seed =>
      Pr[fun z => Won z.1 | (simulateQ (impl Bytes HashOutput)
        (seededGame hp qH r adversary seeds)).run ∅] := by
  classical
  unfold HasHashBound at hH
  unfold HasRequestBound at hR
  unfold advantage
  rw [probOutput_true_eq_probEvent] at hH hR ⊢
  have hH' := (probEvent_eq_one_iff.mp hH).2
  have hR' := (probEvent_eq_one_iff.mp hR).2
  have h1 : Pr[fun o : MultiUser.Outcome N => o.wins = true | game (scheme p F) adversary] ≤
      Pr[fun o : MultiUser.Outcome N => o.wins = true ∧
        (∑ source ∈ ({.adversary, .verifier} : Finset HashSource), o.hashes source ≤ qH) ∧
          ∀ u, o.requests u ≤ r | game (scheme p F) adversary] :=
    probEvent_mono fun o ho hw => ⟨hw, hH' o ho, hR' o ho⟩
  refine h1.trans ?_
  unfold game RandomOracleModel.run
  rw [StateT.run'_eq, probEvent_map, ← expectedValue_ite_one]
  refine (expectedValue_experiment_le qH r adversary ∅).trans ?_
  rw [ofFnM_eq_sequenceFin, simulateQ_map, StateT.run_map, expectedValue_map, expectedValue_keygen]
  refine average_mono fun seeds => ?_
  unfold seededGame
  rw [simulateQ_bind, StateT.run_bind, ← expectedValue_ite_one, expectedValue_bind]
  refine expectedValue_mono_of_support fun w hw => ?_
  rw [expectedValue_ite_one]
  have key := modelValue_le hp hA qH r adversary w.1
    (publicKey_of_mem_support_sequenceFin N seeds ∅ w hw) w.2
  simpa using key

/-- **The advantage among `N` users, for a few-time scheme that its shape describes.** For an
adversary whose own hash calls and the verification of whose forgery take at most `qH` hash
calls, and who asks every user for at most `r` signatures:

* `qH · coverMax`: a digest that the opened sets cover, by the cover game of `N` users;
* `qH · 2 / 2^128`: the randomizers of a signature meet a digest that the adversary asked for;
* `qH · (4 / 2^128 + 2N / 2^256)`: targets, collisions with signed encodings, guesses;
* `N (N - 1) / 2 · 4 qH / 2^256`: the same for a second user with the same parameter;
* `N (N - 1) / 2 · (2 + |sep| + 2 · keys · 2^32) / 2^256`: two users share a seed, or share a
  parameter and a half of a label, or an encoding of the one is the first valid encoding of
  the other. -/
theorem advantage_le_bound {hp : p.Valid}
    {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)} [Fintype F.Selection]
    {hF : S.Describes F} {Snd : F.Sound} (hA : F.Agrees) (hG : S.Guards hF Snd)
    (hB : Balanced hp F) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (hH : HasHashBound (scheme p F) {.adversary, .verifier} adversary qH)
    (hR : HasRequestBound (scheme p F) adversary r) :
    advantage (scheme p F) adversary ≤
      ((N * (N - 1) / 2 : ℕ) * ((2 + (hypertree hp S).sep.card) / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (2 * (Fintype.card (KeyAt p) * 2 ^ 32) / 2 ^ 256)) +
        (qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r + qH * (2 / 2 ^ 128) +
          qH * (1 / 2 ^ 128) + qH * (1 / 2 ^ 128) + qH * (2 * N / 2 ^ 256 + 2 / 2 ^ 128) +
          (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 128) * (qH * (4 / 2 ^ 128))) :=
  (advantage_le_average_seededGame hp hA qH r adversary hH hR).trans
    (average_seededGame_le_bound hA hG hB qH r adversary)

end Sphincs.LeanSphincs
