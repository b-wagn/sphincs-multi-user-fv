import Sphincs.Proof.Reduction.Grind

/-!
# The bound on the covered digests

A signature does not raise the potential `coverPot` in expectation (`coverPot_sign_le`):

* the walk of the randomizers of its message is hidden until the message is signed, so its start
  is uniform and its step is odd (`expectedValue_revealWalk_none`);
* the walk loses at most the cost of the touched points of the request
  (`expectedValue_sign_coverGameX_le`), and these points stop paying once the request is
  answered (`pullSum_after_le`).

So the potential bounds the probability that the digest of the forgery is covered, in the game
with the lazy table (`expectedValue_covered_le`):

`Pr[covered] ≤ qH · coverMax + qH · 2 / 2^128`.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} [Fintype F.Selection] {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}
  {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}

/-! ## The walk of the randomizers of a new message -/

/-- **The walk of the randomizers of a message that was not signed**: a uniform start and a
uniform odd step. -/
theorem expectedValue_revealWalk_none {u : Fin N} {m : Message} {z : SimState hp S N}
    (hc0 : z.2.known (Layout.halfC (Layout.randNode u m) 0) = none)
    (hc1 : z.2.known (Layout.halfC (Layout.randNode u m) 1) = none)
    (f : Digest × Digest → ℝ≥0∞) :
    expectedValue ((simulateQ (lazySim (keyGraph hp S N)) (revealWalk u m)).run z)
        (fun r1 => f r1.1) =
      average fun start : Digest => average fun step : Digest => f (start, step ||| 1) := by
  unfold revealWalk
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind, expectedValue_revealHalf_none hc0]
  refine congrArg average (funext fun start => ?_)
  dsimp only
  have hc1' : Function.update z.2.known (Layout.halfC (Layout.randNode u m) 0) (some start)
      (Layout.halfC (Layout.randNode u m) 1) = none := by
    rw [Function.update_of_ne]
    · exact hc1
    · intro heq
      exact absurd (Prod.mk.inj (Sum.inr.inj heq)).2 (by decide)
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind,
    expectedValue_revealHalf_none (z := (z.1, { z.2 with
      known := Function.update z.2.known (Layout.halfC (Layout.randNode u m) 0)
        (some start) })) hc1']
  refine congrArg average (funext fun step => ?_)
  dsimp only
  rw [simulateQ_pure, StateT.run_pure, expectedValue_pure]

/-! ## The points of the request -/

/-- A sum over the points of a request, as a sum over all points. -/
theorem sum_request (u : Fin N) (m : Message) (f : Pt N → ℝ≥0∞) :
    ∑ R : Digest, f (u, m, R) =
      ∑ π : Pt N, (open Classical in if π.1 = u ∧ π.2.1 = m then f π else 0) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · exact Finset.sum_congr rfl fun R _ => (if_pos ⟨rfl, rfl⟩).symm
    · intro m' _ hm'
      exact Finset.sum_eq_zero fun R _ => if_neg fun h => hm' h.2
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun x _ => if_neg fun h => hu' h.1
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pullWeight_ne_top (p : Params) (m : Meet) : pullWeight p m ≠ ⊤ := by
  cases m with
  | stop => exact pullRate_ne_top p
  | pass => exact ENNReal.div_ne_top one_ne_top (pow_ne_zero _ two_ne_zero)
  | ajar => exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (pow_ne_zero _ two_ne_zero)
  | free => exact ENNReal.zero_ne_top

omit [Fintype F.Selection] in
/-- The points of a request that was not answered are among those that pay. -/
theorem request_le_pullSum {g : GameState p F N} (ℓ : Bytes → Option HashOutput)
    (request : SignRequest Message N) (hans : g.answer request = none) :
    ∑ R : Digest, pullWeight p (meet p F pk ℓ (request.user, request.message, R)) ≤
      pullSum pk g ℓ := by
  classical
  rw [sum_request request.user request.message fun π => pullWeight p (meet p F pk ℓ π)]
  unfold pullSum pullTerm
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hπ : π.1 = request.user ∧ π.2.1 = request.message
  · have hreq : (⟨π.1, π.2.1⟩ : SignRequest Message N) = request := by rw [hπ.1, hπ.2]
    rw [if_pos hπ, hreq, if_pos hans]
  · rw [if_neg hπ]
    exact bot_le

omit [Fintype F.Selection] in
/-- **The points of a request stop paying once it is answered.** -/
theorem pullSum_after_le (hpos : 0 < digestCalls p F) (hle : digestCalls p F ≤ 2 ^ 32)
    {g : GameState p F N} {z : SimState hp S N}
    (hpk : Function.Injective pk) (request : SignRequest Message N)
    (hans : g.answer request = none)
    {w : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazyGame hF)
      (signVia hp (pk request.user) request.user request.message)).run z)) :
    pullSum pk (g.after request w.1) w.2.1.log +
        ∑ R : Digest, pullWeight p (meet p F pk z.1.log (request.user, request.message, R)) ≤
      pullSum pk g z.1.log := by
  classical
  rw [sum_request request.user request.message fun π => pullWeight p (meet p F pk z.1.log π)]
  unfold pullSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  unfold pullTerm
  by_cases hπ : π.1 = request.user ∧ π.2.1 = request.message
  · have hreq : (⟨π.1, π.2.1⟩ : SignRequest Message N) = request := by rw [hπ.1, hπ.2]
    have hsome := GameState.isSome_answer_after_self g request w.1
    have hnot : ¬ (g.after request w.1).answer request = none := fun hnone => by
      rw [hnone] at hsome
      exact absurd hsome (by simp)
    rw [if_pos hπ, hreq, if_pos hans, if_neg hnot, zero_add]
  · rw [if_neg hπ, add_zero]
    by_cases hafter : (g.after request w.1).answer ⟨π.1, π.2.1⟩ = none
    · obtain ⟨hne, hnone⟩ := GameState.answer_after_eq_none hafter
      have hlog : ∀ i : Fin (digestCalls p F),
          w.2.1.log (dIn pk π i.val) = z.1.log (dIn pk π i.val) := fun i =>
        log_of_mem_signVia hpos hw fun R i' heq => hne (by
          have hπR := (dIn_inj hpk (i.isLt.trans_le hle) (i'.isLt.trans_le hle) heq).1
          rw [hπR])
      rw [if_pos hafter, if_pos hnone, meet_congr hpos hlog]
    · rw [if_neg hafter]
      exact bot_le

/-! ## A signature -/

/-- **A signature raises the potential of the covered digests by at most the cost of the
touched points of its request**, in expectation. -/
theorem expectedValue_sign_coverGameX_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    {z : SimState hp S N} (h : CInv hG pk (g, z)) (request : SignRequest Message N)
    (hans : g.answer request = none) (hlt : g.requests request.user < r) :
    expectedValue ((simulateQ (lazyGame hF)
          (signVia hp (pk request.user) request.user request.message)).run z)
        (fun w => min 1 (coverGameX hp Snd pk qH r (g.after request w.1, w.2))) ≤
      min 1 (coverGameX hp Snd pk qH r (g, z)) +
        ∑ R : Digest, pullWeight p (meet p F pk z.1.log (request.user, request.message, R)) := by
  classical
  have hwalk : simulateQ (lazyGame (hp := hp) hF) (askWalk request.user request.message) =
      simulateQ (lazySim (keyGraph hp S N)) (revealWalk request.user request.message) :=
    simulateQ_spec_query _ _
  rw [signVia_eq, simulateQ_bind, StateT.run_bind, expectedValue_bind, hwalk]
  obtain ⟨Fw, hFw⟩ : ∃ Fw : Digest × Digest → ℝ≥0∞, Fw = fun walk =>
      min 1 (coverGameX hp Snd pk qH r (g, z)) +
        walkLoss (1 - landProb p)
          (fun R' => meet p F pk z.1.log (request.user, request.message, R'))
          walk.2 attemptLimit walk.1 := ⟨_, rfl⟩
  refine (expectedValue_mono_of_support (h := fun r1 : (Digest × Digest) × SimState hp S N =>
    Fw r1.1) fun r1 hr1 => ?_).trans ?_
  · rw [hFw]
    dsimp only
    rw [signFrom_eq]
    have h1 : KInv hG pk g.opened r1.2 := h.1.walk request.user request.message hr1
    obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ r1.2.2.known :=
      ⟨_, knownT_overlay _ fun _ => default⟩
    have hw1 := of_mem_lazy_revealWalk hr1 hT₁
    have hodd : r1.1.2.toNat % 2 = 1 := by
      rw [show r1.1 = tableWalk T₁ request.user request.message from congrArg Prod.fst hw1]
      exact toNat_or_one_mod_two _
    have hlog : r1.2.1 = z.1 := congrArg (fun a => a.2.1) hw1
    have hle : KnownLE z.2.known r1.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hr1
    refine (expectedValue_signFrom_le hB qH r request hlt hodd attemptLimit (le_of_eq rfl)
      r1.1.1 r1.2 h1).trans ?_
    rw [hlog]
    refine add_le_add (min_le_min le_rfl ?_) le_rfl
    unfold coverGameX
    dsimp only
    rw [hlog]
    refine coverX_mono le_rfl (fun tape fill => ?_) fun _ => le_rfl
    rintro ⟨π, ht, hex, hd, hc⟩
    exact ⟨π, ht, hex, fun hdead => hd (hdead.mono hle), hc⟩
  · have hc : ∀ h' : Fin 2,
        z.2.known (Layout.halfC (Layout.randNode request.user request.message) h') = none := by
      intro h'
      by_contra hne
      have hsome := h.2 request.user request.message h' (Option.ne_none_iff_isSome.mp hne)
      have hnone : g.answer ⟨request.user, request.message⟩ = none := hans
      rw [hnone] at hsome
      exact absurd hsome (by simp)
    rw [expectedValue_revealWalk_none (hc 0) (hc 1) Fw, hFw, average_comm]
    refine average_le_of_le fun step => ?_
    dsimp only
    rw [average_add, average_const]
    exact add_le_add le_rfl (average_walkLoss_le_pull hp _ (step ||| 1) attemptLimit)

/-- **A signature does not raise the potential in expectation.** -/
theorem coverPot_sign_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    {z : SimState hp S N} (h : CInv hG pk (g, z)) (request : SignRequest Message N)
    (hans : g.answer request = none) (hlt : g.requests request.user < r) :
    expectedValue ((simulateQ (lazyGame hF)
          (signVia hp (pk request.user) request.user request.message)).run z)
        (fun w => coverPot hp Snd pk qH r (g.after request w.1, w.2)) ≤
      coverPot hp Snd pk qH r (g, z) := by
  classical
  have hpk : Function.Injective pk := h.1.params.inj
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ≥0∞, a = ∑ R : Digest,
      pullWeight p (meet p F pk z.1.log (request.user, request.message, R)) := ⟨_, rfl⟩
  have ha : a ≤ pullSum pk g z.1.log := by
    rw [ha_def]
    exact request_le_pullSum z.1.log request hans
  have hatop : a ≠ ⊤ := by
    rw [ha_def]
    exact ENNReal.sum_ne_top.mpr fun R _ => pullWeight_ne_top p _
  have hX : expectedValue ((simulateQ (lazyGame hF)
        (signVia hp (pk request.user) request.user request.message)).run z)
      (fun w => min 1 (coverGameX hp Snd pk qH r (g.after request w.1, w.2))) ≤
      min 1 (coverGameX hp Snd pk qH r (g, z)) + a := by
    rw [ha_def]
    exact expectedValue_sign_coverGameX_le hB qH r h request hans hlt
  refine (expectedValue_mono_of_support (h := fun w =>
    min 1 (coverGameX hp Snd pk qH r (g.after request w.1, w.2)) +
      (pullSum pk g z.1.log - a + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (2 / 2 ^ 128)))
    fun w hw => ?_).trans ?_
  · have hA : pullSum pk (g.after request w.1) w.2.1.log + a ≤ pullSum pk g z.1.log := by
      rw [ha_def]
      exact pullSum_after_le hB.pos hB.le hpk request hans hw
    unfold coverPot
    exact add_le_add le_rfl (add_le_add (ENNReal.le_sub_of_add_le_right hatop hA) le_rfl)
  · rw [expectedValue_add]
    refine (add_le_add hX (expectedValue_le_of_le _ fun _ => le_rfl)).trans (le_of_eq ?_)
    unfold coverPot
    rw [add_assoc, ← add_assoc a, add_tsub_cancel_of_le ha]

/-! ## The bound -/

/-- **The digest of the forgery is covered with probability at most
`qH · coverMax + qH · 2 / 2^128`**, in the game with the lazy table. -/
theorem expectedValue_covered_le (hB : Balanced hp F) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    {z : SimState hp S N} (hz : CInv hG pk ({}, z)) (hlog : ∀ x, z.1.log x = none) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z)
        (fun w => open Classical in
          if Covered Snd pk w.1 w.2.1.log then (1 : ℝ≥0∞) else 0) ≤
      qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r + qH * (2 / 2 ^ 128) := by
  classical
  refine (expectedValue_lazy_play_le_cinv qH r adversary (coverPot hp Snd pk qH r)
    (expectedValue_lazyStack_le_cinv qH r _
      (fun x g z h hlt => coverPot_hash_le hB qH r h.1 hlt x) (fun g z h => le_rfl)
      (fun request g z h hans hlt => coverPot_sign_le hB qH r h request hans hlt))
    hz _ fun forgery verified s hs => ?_).trans (coverPot_start hG.covers_nil qH r hlog)
  dsimp only
  split_ifs with hcov
  · exact one_le_coverPot hB qH r hs.1 forgery verified hcov
  · exact bot_le

end Sphincs.LeanSphincs
