import Sphincs.Proof.Completeness.Rare
import Sphincs.Proof.Completeness.Table

/-!
# The signer does not fail

Draw the answers of the random oracle to all short inputs in advance, as one uniform table
(`Infrastructure/Eager.lean`). A run with a table is a run under one hash function
(`Completeness/Table.lean`). Under a table whose walks all land and whose messages all have
counters, the signer returns a signature for every key and every message, so no signing request
of the game is answered by `⊥`, whatever the adversary does. The other tables have probability
at most `completenessError` (`Completeness/Rare.lean`).

With the fact that no returned signature is rejected (`Completeness/Game.lean`), this bounds the
probability that some signing request fails (`failureProbability_le`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Completeness Sphincs.MultiUser Sphincs.Cover Sphincs.Proof

variable (H : HashFun) (p : Params) {F : FewTime} {N : ℕ}

/-! ## Under one hash function -/

/-- When the signer signs every message under `H`, a signing request leaves the flag as it is. -/
theorem simulateQ_signingOracle_run_aborted (hA : F.Agrees)
    (hsign : ∀ sk message, eval H (sign p F sk message) ≠ none)
    (keys : Fin N → PublicKey × SecretKey) (request : SignRequest Message N)
    (s : Completeness.Outcome) :
    ∃ answer s',
      simulateQ (funImpl H) ((Completeness.signingOracle (scheme p F) keys request).run s) =
        pure (answer, s') ∧ s'.aborted = s.aborted := by
  have hsignA := (agrees_sign p hA (keys request.user).2 request.message).simulateQ_funImpl H
  simp only [Completeness.signingOracle, scheme, StateT.run_bind, simulateQ_bind, liftM,
    StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, StateT.run_modify,
    StateT.run_pure, hsignA]
  cases hanswer : eval H (sign p F (keys request.user).2 request.message) with
  | none => exact absurd hanswer (hsign _ _)
  | some signature =>
    have hverify := (agrees_verify p hA (keys request.user).1 request.message
      signature).simulateQ_funImpl H
    simp only [hverify, simulateQ_pure, pure_bind]
    exact ⟨_, _, rfl, by simp⟩

/-- A query of the adversary to its own oracles leaves the flag as it is. -/
theorem aborted_of_mem_support_ambientOracle (cost : OracleWorld.Domain → ℕ)
    (t : OracleWorld.Domain) (s : Completeness.Outcome) :
    ∀ z ∈ support (simulateQ (funImpl H) ((Completeness.ambientOracle cost t).run s)),
      z.2.aborted = s.aborted := by
  intro z hz
  simp only [Completeness.ambientOracle, StateT.run_bind, StateT.run_modify, pure_bind,
    QueryImpl.ofLift_apply, liftM, StateT.run_monadLift, simulateQ_bind, support_bind,
    simulateQ_pure, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

/-- When the signer signs every message under `H`, no query of the adversary sets the flag. -/
theorem aborted_of_mem_support_run (hA : F.Agrees)
    (hsign : ∀ sk message, eval H (sign p F sk message) ≠ none)
    (keys : Fin N → PublicKey × SecretKey) (cost : OracleWorld.Domain → ℕ) {α : Type}
    (oa : OracleComp (OracleWorld + SigningSpec Message (Signature p F) N) α) :
    ∀ (s : Completeness.Outcome), ∀ z ∈ support (simulateQ (funImpl H)
      ((simulateQ (Completeness.adversaryOracles cost (scheme p F) keys) oa).run s)),
      z.2.aborted = s.aborted := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t f ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨⟨u, s'⟩, hstep, hz⟩ := hz
    rw [ih u s' z hz]
    rcases t with t | request
    · exact aborted_of_mem_support_ambientOracle H cost t s _ hstep
    · obtain ⟨answer, s'', h, hs⟩ :=
        simulateQ_signingOracle_run_aborted H p hA hsign keys request s
      rw [show Completeness.adversaryOracles cost (scheme p F) keys (.inr request) =
        Completeness.signingOracle (scheme p F) keys request from rfl, h, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hstep
      rw [hstep.2, hs]

/-- When the signer signs every message under `H`, no signing request of the experiment is
answered by `⊥`. -/
theorem aborted_of_mem_support_experiment (hA : F.Agrees)
    (hsign : ∀ sk message, eval H (sign p F sk message) ≠ none)
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p F) N)
    (cost : OracleWorld.Domain → ℕ) {outcome : Completeness.Outcome}
    (h : outcome ∈ support (simulateQ (funImpl H)
      (Completeness.experiment cost (scheme p F) adversary))) :
    outcome.aborted = false := by
  simp only [Completeness.experiment, simulateQ_bind, support_bind, simulateQ_pure, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨keys, -, ⟨result, final⟩, hrun, rfl⟩ := h
  exact aborted_of_mem_support_run H p hA hsign (fun user => keys[user]) cost _ _ _ hrun

/-! ## In the random-oracle game -/

variable {p}

/-- **The signer returns `⊥` to some request with probability at most `completenessError`**,
whatever the adversary does. -/
theorem probEvent_aborted_le (hp : p.Valid) (hA : F.Agrees) {keyLength : ℕ}
    (hlen : ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ),
      (eval H (F.publicKey parameter seed tree leaf)).length = keyLength)
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p F) N) :
    Pr[fun outcome : Completeness.Outcome => outcome.aborted = true |
      Completeness.game (scheme p F) adversary] ≤ completenessError p keyLength := by
  classical
  unfold Completeness.game RandomOracleModel.run
  rw [StateT.run'_eq, probEvent_map, ← expectedValue_ite_one]
  have heager := Eager.expectedValue_run_eq_average_eager (Short (84 + keyLength))
    (fun outcome : Completeness.Outcome => if outcome.aborted = true then (1 : ℝ≥0∞) else 0)
    (Completeness.experiment (RandomOracleModel.hashCost Bytes HashOutput) (scheme p F) adversary)
  refine (le_of_eq heager).trans ((average_mono fun g => ?_).trans
    (average_badTable_le hp keyLength))
  by_cases hbad : BadTable p keyLength g
  · rw [ind_of hbad, expectedValue_ite_one]
    exact probEvent_le_one
  · rw [ind_of_not hbad, expectedValue_ite_one]
    refine le_of_eq (probEvent_eq_zero fun z hz hz' => ?_)
    obtain ⟨H, hH, hmem⟩ := Eager.exists_mem_support_answerImpl (Short (84 + keyLength)) g _ ∅ hz
    unfold BadTable at hbad
    rw [not_not] at hbad
    obtain ⟨hL, hK, hN⟩ := hbad
    have hagree : ∀ {x : Bytes}, x.length ≤ 84 + keyLength →
        H x = tableFun (84 + keyLength) g x := fun {x} hx => by
      rw [tableFun_of_short g hx]
      exact hH ⟨x, hx⟩
    have hsign : ∀ sk message, eval H (sign p F sk message) ≠ none :=
      eval_sign_ne_none H p hlen (hL.congr fun x hx => hagree (by omega))
        (hK.congr fun x hx => hagree (by omega)) (hN.congr fun x hx => hagree (by omega))
    have := aborted_of_mem_support_experiment H p hA hsign adversary _ hmem
    rw [this] at hz'
    exact absurd hz' (by simp)

/-- **Some signing request fails with probability at most `completenessError`**: a request is
answered by `⊥` with at most this probability, and no returned signature is rejected. -/
theorem failureProbability_le (hp : p.Valid) (hF : F.Correct) (hA : F.Agrees) {keyLength : ℕ}
    (hlen : ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ),
      (eval H (F.publicKey parameter seed tree leaf)).length = keyLength)
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p F) N) :
    failureProbability (scheme p F) adversary ≤ completenessError p keyLength := by
  have hrej := rejectionProbability_eq_zero p hp hF hA adversary
  unfold rejectionProbability at hrej
  unfold failureProbability
  rw [probOutput_true_eq_probEvent] at hrej ⊢
  have hor : Pr[fun outcome : Completeness.Outcome => outcome.failed = true |
      Completeness.game (scheme p F) adversary] ≤
      Pr[fun outcome : Completeness.Outcome => outcome.aborted = true ∨ outcome.rejected = true |
        Completeness.game (scheme p F) adversary] :=
    probEvent_mono fun outcome _ h => by
      simpa [Completeness.Outcome.failed, Bool.or_eq_true] using h
  refine hor.trans ((probEvent_or_le _ _ _).trans ?_)
  rw [hrej, add_zero]
  exact probEvent_aborted_le hp hA hlen adversary

/-- A larger error is an error. -/
theorem hasCompletenessError_mono {ε ε' : ℕ → ℕ → ℕ → ℝ≥0∞}
    (h : HasCompletenessError (scheme p F) ε) (hle : ∀ N qS qH, ε N qS qH ≤ ε' N qS qH) :
    HasCompletenessError (scheme p F) ε' :=
  fun N qS qH adversary hR hH => (h N qS qH adversary hR hH).trans (hle N qS qH)

/-- **The completeness error of the scheme**, for every number of users and every adversary. -/
theorem hasCompletenessError (hp : p.Valid) (hF : F.Correct) (hA : F.Agrees) {keyLength : ℕ}
    (hlen : ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ),
      (eval H (F.publicKey parameter seed tree leaf)).length = keyLength) :
    HasCompletenessError (scheme p F) fun _ _ _ => completenessError p keyLength :=
  fun _ _ _ adversary _ _ => failureProbability_le hp hF hA hlen adversary

end Sphincs.LeanSphincs
