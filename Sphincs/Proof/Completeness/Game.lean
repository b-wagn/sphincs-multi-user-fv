import Sphincs.Model.Completeness
import Sphincs.Proof.Completeness.Algorithms

/-!
# Signatures verify in the random-oracle game

The lazy random oracle can be replaced by any hash function that agrees with its cache. Under one
hash function the signer and the verifier return their values, and a signature that the signer
returns for a generated key verifies. So in the game no returned signature is ever rejected.
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Completeness Sphincs.MultiUser

variable (H : HashFun) (p : Params) {F : FewTime} {N : ℕ}

/-- A key pair that key generation returns under `H`. -/
def IsKeyPair (key : PublicKey × SecretKey) : Prop :=
  ∃ seed, key = eval H (keygenFromSeed p seed)

theorem isKeyPair_of_mem_support {key : PublicKey × SecretKey}
    (h : key ∈ support (simulateQ (funImpl H) (keygen p))) : IsKeyPair H p key := by
  unfold keygen at h
  rw [simulateQ_bind, support_bind] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨seed, -, h⟩ := h
  rw [(agrees_keygenFromSeed p seed).simulateQ_funImpl H, support_pure] at h
  exact ⟨seed, h⟩

/-- The keys that `n` key generations return under `H` are key pairs. -/
theorem isKeyPair_of_mem_support_ofFnM :
    ∀ (n : ℕ) (keys : Vector (PublicKey × SecretKey) n),
      keys ∈ support (simulateQ (funImpl H) (Vector.ofFnM fun _ : Fin n => keygen p)) →
        ∀ i : Fin n, IsKeyPair H p keys[i]
  | 0, _, _, i => i.elim0
  | n + 1, keys, h, i => by
    rw [Vector.ofFnM_succ, simulateQ_bind, support_bind] at h
    simp only [Set.mem_iUnion, simulateQ_bind, support_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨rest, hrest, last, hlast, rfl⟩ := h
    by_cases hi : i.val < n
    · have := isKeyPair_of_mem_support_ofFnM n rest hrest ⟨i.val, hi⟩
      simpa [Vector.getElem_push, hi] using this
    · have hi' : i.val = n := by omega
      have := isKeyPair_of_mem_support H p hlast
      simpa [Vector.getElem_push, hi'] using this

theorem simulateQ_signingOracle_run (hp : p.Valid) (hF : F.Correct) (hA : F.Agrees)
    {keys : Fin N → PublicKey × SecretKey} (hkeys : ∀ user, IsKeyPair H p (keys user))
    (request : SignRequest Message N) (s : Outcome) :
    ∃ answer s', simulateQ (funImpl H) ((Completeness.signingOracle (scheme p F) keys request).run s) =
      pure (answer, s') ∧ s'.rejected = s.rejected := by
  obtain ⟨seed, hseed⟩ := hkeys request.user
  have hsign := (agrees_sign p hA (keys request.user).2 request.message).simulateQ_funImpl H
  simp only [Completeness.signingOracle, scheme, StateT.run_bind, simulateQ_bind, liftM,
    StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, StateT.run_modify,
    StateT.run_pure, hsign]
  cases hanswer : eval H (sign p F (keys request.user).2 request.message) with
  | none =>
    simp only [simulateQ_pure, pure_bind]
    exact ⟨_, _, rfl, by simp⟩
  | some signature =>
    have hverify := (agrees_verify p hA (keys request.user).1 request.message
      signature).simulateQ_funImpl H
    have htrue : eval H (verify p F (keys request.user).1 request.message signature) = true := by
      rw [hseed] at hanswer ⊢
      exact eval_verify_sign_keygenFromSeed H p F hp hF seed request.message hanswer
    simp only [hverify, htrue, simulateQ_pure, pure_bind]
    exact ⟨_, _, rfl, by simp⟩

/-- A query of the adversary to its own oracles leaves the flag as it is. -/
theorem rejected_of_mem_support_ambientOracle (cost : OracleWorld.Domain → ℕ)
    (t : OracleWorld.Domain) (s : Outcome) :
    ∀ z ∈ support (simulateQ (funImpl H) ((ambientOracle cost t).run s)),
      z.2.rejected = s.rejected := by
  intro z hz
  simp only [ambientOracle, StateT.run_bind, StateT.run_modify, pure_bind, QueryImpl.ofLift_apply,
    liftM, StateT.run_monadLift, simulateQ_bind, support_bind, simulateQ_pure, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  rfl

/-- Under one hash function, no query of the adversary sets the flag. -/
theorem rejected_of_mem_support_run (hp : p.Valid) (hF : F.Correct) (hA : F.Agrees)
    {keys : Fin N → PublicKey × SecretKey} (hkeys : ∀ user, IsKeyPair H p (keys user))
    (cost : OracleWorld.Domain → ℕ) {α : Type}
    (oa : OracleComp (OracleWorld + SigningSpec Message (Signature p F) N) α) :
    ∀ (s : Outcome), ∀ z ∈ support (simulateQ (funImpl H)
      ((simulateQ (adversaryOracles cost (scheme p F) keys) oa).run s)),
      z.2.rejected = s.rejected := by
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
    · exact rejected_of_mem_support_ambientOracle H cost t s _ hstep
    · obtain ⟨answer, s'', h, hs⟩ := simulateQ_signingOracle_run H p hp hF hA hkeys request s
      rw [show adversaryOracles cost (scheme p F) keys (.inr request) =
        Completeness.signingOracle (scheme p F) keys request from rfl, h, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hstep
      rw [hstep.2, hs]

/-- Under one hash function, the experiment never sets the flag. -/
theorem rejected_of_mem_support_experiment (hp : p.Valid) (hF : F.Correct) (hA : F.Agrees)
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p F) N)
    (cost : OracleWorld.Domain → ℕ) {outcome : Outcome}
    (h : outcome ∈ support (simulateQ (funImpl H)
      (Completeness.experiment cost (scheme p F) adversary))) :
    outcome.rejected = false := by
  simp only [Completeness.experiment, simulateQ_bind, support_bind, simulateQ_pure, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨keys, hkeys, ⟨result, final⟩, hrun, rfl⟩ := h
  exact rejected_of_mem_support_run H p hp hF hA
    (fun user => isKeyPair_of_mem_support_ofFnM H p N keys hkeys user) cost _ _ _ hrun

/-- **In the random-oracle game, no signature that the signer returns is rejected.** -/
theorem rejectionProbability_eq_zero (hp : p.Valid) (hF : F.Correct) (hA : F.Agrees)
    (adversary : Completeness.Adversary OracleWorld PublicKey Message (Signature p F) N) :
    rejectionProbability (scheme p F) adversary = 0 := by
  unfold rejectionProbability
  refine OracleComp.prEvent_eq_zero_of_forall_mem_support _ _ fun outcome houtcome => ?_
  unfold Completeness.game RandomOracleModel.run at houtcome
  rw [StateT.run'_eq, support_map] at houtcome
  obtain ⟨⟨outcome', cache⟩, hrun, rfl⟩ := houtcome
  obtain ⟨f, -, hf⟩ :=
    (OracleComp.exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff
      (Completeness.experiment (RandomOracleModel.hashCost Bytes HashOutput) (scheme p F)
        adversary) ∅
      outcome').mpr ⟨cache, hrun⟩
  rw [rejected_of_mem_support_experiment (fun input => f input) p hp hF hA adversary _ hf]
  simp

end Sphincs.LeanSphincs
