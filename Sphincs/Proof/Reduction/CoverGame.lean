import Sphincs.Proof.Reduction.Land

/-!
# The potential of the covered digests, in the game

The potential `coverPot` of the game with the lazy table:

* the potential of the covered digests (`coverGameX`), at most 1: the points are those whose
  digests the random oracle was asked for, without the points of the signatures of the game and
  without the points in dead instances, where a key has no valid encoding; the signature digests
  of a user are those of the instances that the game opened, then those of the tape, from the
  number of its answered requests on;
* what a signature can lose when its randomizers meet touched points (`pullSum`): for every
  touched point whose request was not answered, `pullRate` when the walk ends at it and the
  weight of one or two candidates otherwise; and the weight of two candidates for every hash
  call that is left.

A hash call within the budget does not raise the potential in expectation
(`coverPot_hash_le`); the potential is at least 1 when the digest of the forgery is covered
(`one_le_coverPot`); it starts at `qH · coverMax + qH · 2 / 2^128` (`coverPot_start`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.Proof.Sim

open Sphincs.Proof Sphincs.RandomOracleModel Sphincs.Proof.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng : Type}
  [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
  [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)]

variable (G : Graph κ R ι D Rng)

/-- A hash call with the lazy table leaves the log at the other inputs. -/
theorem log_eq_of_mem_lazyHash {x : D} {z : State D Rng × HState κ R D Rng}
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyHash G x).run z))
    {x' : D} (hx' : x' ≠ x) : w.2.1.log x' = z.1.log x' := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : findL hs.known (G.claims x) with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      simp [hashFreshL, Function.update_of_ne hx']
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      simp [hashNodeL, Function.update_of_ne hx']
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rfl

end Sphincs.Proof.Sim

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} [Fintype F.Selection] {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}
  {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}

/-! ## The signature digests -/

/-- The signature digests of a user among the opened indices. -/
def openedBy (O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)) (u : Fin N) :
    List (Fin (2 ^ p.totalHeight) × F.Selection) :=
  O.filterMap fun e => if e.1 = u then some e.2 else none

omit [Fintype F.Selection] in
theorem mem_openedBy {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)} {u : Fin N}
    {d : Fin (2 ^ p.totalHeight) × F.Selection} : d ∈ openedBy O u ↔ (u, d) ∈ O := by
  unfold openedBy
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    by_cases hu : e.1 = u
    · rw [if_pos hu] at h
      rw [← hu, ← Option.some.inj h]
      exact he
    · rw [if_neg hu] at h
      exact absurd h (by simp)
  · intro h
    exact ⟨(u, d), h, by simp⟩

variable (hp pk) in
/-- **The signature digests of the users at the end**: those of the opened indices, then those
of the tape, from the slot of the next signature of the user on. -/
def finalL {r : ℕ} (O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)) (ptr : Fin N → ℕ)
    (tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) (u : Fin N) :
    List (Fin (2 ^ p.totalHeight) × F.Selection) :=
  openedBy O u ++
    ((List.ofFn fun n : Fin r => tape (u, n)).drop (ptr u)).map (placeDigest (place hp pk) u)

omit [Fintype F.Selection] in
/-- The signature digests lie in the kept subtrees of their users. -/
theorem landed_of_mem_finalL {r : ℕ} {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}
    (hO : ∀ e ∈ O, Merkle.Landed p (pk e.1).parameter e.2.1.val) {ptr : Fin N → ℕ}
    {tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection} {u : Fin N}
    {d : Fin (2 ^ p.totalHeight) × F.Selection} (hd : d ∈ finalL hp pk O ptr tape u) :
    Merkle.Landed p (pk u).parameter d.1.val := by
  unfold finalL at hd
  rcases List.mem_append.mp hd with hd | hd
  · exact hO (u, d) (mem_openedBy.mp hd)
  · obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
    exact landed_place (hp := hp) pk u d'.1

omit [Fintype F.Selection] in
/-- A digest outside the kept subtree of its user is not covered. -/
theorem not_digestCovered_of_not_landed {covers : List F.Selection → F.Selection → Prop}
    (hnil : ∀ s, ¬ covers [] s) {r : ℕ}
    {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}
    (hO : ∀ e ∈ O, Merkle.Landed p (pk e.1).parameter e.2.1.val) {ptr : Fin N → ℕ}
    {tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection} {u : Fin N}
    {d : Fin (2 ^ p.totalHeight) × F.Selection}
    (hd : ¬ Merkle.Landed p (pk u).parameter d.1.val) :
    ¬ DigestCovered covers (finalL hp pk O ptr tape u) d := by
  have hempty : Cover.openedAt (finalL hp pk O ptr tape u) d.1 = [] := by
    unfold Cover.openedAt
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he
    have hland := landed_of_mem_finalL hO he
    simp only [decide_eq_true_eq]
    intro heq
    rw [heq] at hland
    exact hd hland
  unfold DigestCovered
  rw [hempty]
  exact hnil _

/-! ## The points that do not count -/

/-- The game gave a signature with the randomizer of the point, for the request of the point. -/
def SigPt (g : GameState p F N) (π : Pt N) : Prop :=
  ∃ entry ∈ g.signed, entry.1 = ⟨π.1, π.2.1⟩ ∧
    ∃ sig, entry.2 = some sig ∧ sig.randomizer = π.2.2

/-- **The instance is dead**: a key on its path has no valid encoding, so nothing is ever opened
in it. -/
def Dead (known : ∀ c, Option ((hypertree hp S).Val N c)) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) : Prop :=
  ∃ j : Fin p.layers, ∀ k < WotsC.counterLimit, ∃ d' : Digest,
    known (encC u (keyOn index.val index.isLt j) (BitVec.ofNat 32 k)) = some d' ∧
      validDigits p d' = none

omit [Fintype F.Selection] in
theorem Dead.mono {known known' : ∀ c, Option ((hypertree hp S).Val N c)} {u : Fin N}
    {index : Fin (2 ^ p.totalHeight)} (h : Dead known u index) (hle : KnownLE known known') :
    Dead known' u index := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun k hk => ?_⟩
  obtain ⟨d', hd', hv⟩ := hj k hk
  exact ⟨d', hle _ _ hd', hv⟩

omit [Fintype F.Selection] in
/-- An instance whose keys have a first valid encoding is not dead. -/
theorem not_dead_of_firstValid {known : ∀ c, Option ((hypertree hp S).Val N c)} {u : Fin N}
    {index : Fin (2 ^ p.totalHeight)}
    (h : ∀ j : Fin p.layers, ∃ c d, FirstValid known u (keyOn index.val index.isLt j) c d) :
    ¬ Dead known u index := by
  rintro ⟨j, hj⟩
  obtain ⟨c, d, hfv⟩ := h j
  obtain ⟨d', hd', hv⟩ := hj c.toNat (by unfold WotsC.counterLimit; exact c.isLt)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hfv.1] at hd'
  rw [← Option.some.inj hd'] at hv
  have hsome := hfv.2.1
  rw [hv] at hsome
  exact absurd hsome (by simp)

/-! ## The potential -/

variable (hp Snd pk) in
/-- **The potential of the covered digests in the game.** -/
noncomputable def coverGameX (qH r : ℕ) (s : GameState p F N × SimState hp S N) : ℝ≥0∞ :=
  coverX (r := r) hp Snd.Covers pk s.2.1.log (SigPt s.1) (Dead s.2.2.known)
    (qH - s.1.hashes) (finalL hp pk s.1.opened s.1.requests)

/-- What the walk of the randomizers of a request meets at a point. -/
inductive Meet
  /-- The first call of the digest was answered and its index lands: the walk ends here. -/
  | stop
  /-- The first call was answered and its index does not land: the walk goes on. -/
  | pass
  /-- Another call was answered, the first one was not. -/
  | ajar
  /-- No call was answered. -/
  | free
deriving DecidableEq

variable (p F) in
open Classical in
/-- What the walk of the request of a point meets at the point, by the log. -/
noncomputable def meet (pk : Fin N → PublicKey) (ℓ : Bytes → Option HashOutput) (π : Pt N) :
    Meet :=
  match ℓ (dIn pk π 0) with
  | some y =>
    if Merkle.Landed p (pk π.1).parameter (MessageDigest.index p (bytes 32 y)) then .stop
    else .pass
  | none => if Touched p F pk ℓ π then .ajar else .free

/-- What a point can cost a signature of its request: a point where the walk ends is met by
one of the `1 / landProb` candidates that the walk tries on the average; a point that the walk
passes, or may pass, costs one candidate. -/
noncomputable def pullWeight (p : Params) : Meet → ℝ≥0∞
  | .stop => pullRate p
  | .pass => 1 / 2 ^ 128
  | .ajar => 2 / 2 ^ 128
  | .free => 0

open Classical in
/-- What a point costs while its request was not answered. -/
noncomputable def pullTerm (pk : Fin N → PublicKey) (g : GameState p F N)
    (ℓ : Bytes → Option HashOutput) (π : Pt N) : ℝ≥0∞ :=
  if g.answer ⟨π.1, π.2.1⟩ = none then pullWeight p (meet p F pk ℓ π) else 0

/-- **What the points whose request was not answered can cost.** -/
noncomputable def pullSum (pk : Fin N → PublicKey) (g : GameState p F N)
    (ℓ : Bytes → Option HashOutput) : ℝ≥0∞ :=
  ∑ π : Pt N, pullTerm pk g ℓ π

variable (hp Snd pk) in
/-- **The potential of the covered digests, with the touched points.** -/
noncomputable def coverPot (qH r : ℕ) (s : GameState p F N × SimState hp S N) : ℝ≥0∞ :=
  min 1 (coverGameX hp Snd pk qH r s) +
    (pullSum pk s.1 s.2.1.log + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (2 / 2 ^ 128))

omit [Fintype F.Selection] in
/-- What the walk meets at a point depends on the answers to the calls of its digest. -/
theorem meet_congr (hpos : 0 < digestCalls p F) {ℓ ℓ' : Bytes → Option HashOutput} {π : Pt N}
    (h : ∀ i : Fin (digestCalls p F), ℓ' (dIn pk π i.val) = ℓ (dIn pk π i.val)) :
    meet p F pk ℓ' π = meet p F pk ℓ π := by
  classical
  have h0 : ℓ' (dIn pk π 0) = ℓ (dIn pk π 0) := h ⟨0, hpos⟩
  have ht : Touched p F pk ℓ' π ↔ Touched p F pk ℓ π := touched_congr h
  unfold meet
  rw [h0]
  cases ℓ (dIn pk π 0) with
  | none => exact if_congr ht rfl rfl
  | some y => rfl

omit [Fintype F.Selection] in
theorem pullSum_congr (hpos : 0 < digestCalls p F) (g : GameState p F N)
    {ℓ ℓ' : Bytes → Option HashOutput}
    (h : ∀ (π : Pt N) (i : Fin (digestCalls p F)), ℓ' (dIn pk π i.val) = ℓ (dIn pk π i.val)) :
    pullSum pk g ℓ' = pullSum pk g ℓ := by
  unfold pullSum pullTerm
  exact Finset.sum_congr rfl fun π _ => by rw [meet_congr hpos (h π)]

omit [Fintype F.Selection] in
/-- The cost of the points grows by at most the cost of one point. -/
theorem pullSum_le_add {g g' : GameState p F N} {ℓ ℓ' : Bytes → Option HashOutput} (π₀ : Pt N)
    (c : ℝ≥0∞) (h : ∀ π : Pt N, π ≠ π₀ → pullTerm pk g' ℓ' π ≤ pullTerm pk g ℓ π)
    (h₀ : pullTerm pk g' ℓ' π₀ ≤ pullTerm pk g ℓ π₀ + c) :
    pullSum pk g' ℓ' ≤ pullSum pk g ℓ + c := by
  classical
  unfold pullSum
  calc ∑ π : Pt N, pullTerm pk g' ℓ' π
      ≤ ∑ π : Pt N, (pullTerm pk g ℓ π + if π = π₀ then c else 0) :=
        Finset.sum_le_sum fun π _ => by
          by_cases hπ : π = π₀
          · rw [if_pos hπ, hπ]
            exact h₀
          · rw [if_neg hπ, add_zero]
            exact h π hπ
    _ = ∑ π : Pt N, pullTerm pk g ℓ π + c := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ π₀ fun _ => c,
          if_pos (Finset.mem_univ _)]

/-- What a new answer to call `i` of the digest of a point can add to the cost of the point. -/
noncomputable def pullStep (p : Params) (parameter : Digest) (i : ℕ) (y : HashOutput) : ℝ≥0∞ :=
  if i = 0 then
    (if Merkle.Landed p parameter (MessageDigest.index p (bytes 32 y)) then pullRate p
      else 1 / 2 ^ 128)
  else 2 / 2 ^ 128

omit [Fintype F.Selection] in
/-- **A new answer to a call of the digest of a point** changes the cost of this point only. -/
theorem pullSum_update_le (hpk : Function.Injective pk)
    (hle : digestCalls p F ≤ 2 ^ 32) (hpos : 0 < digestCalls p F) (g : GameState p F N)
    (ℓ : Bytes → Option HashOutput) (π : Pt N) (i : Fin (digestCalls p F)) (y : HashOutput) :
    pullSum pk g (Function.update ℓ (dIn pk π i.val) (some y)) ≤
      pullSum pk g ℓ + pullStep p (pk π.1).parameter i.val y := by
  classical
  refine pullSum_le_add π _ (fun π' hπ' => le_of_eq ?_) ?_
  · unfold pullTerm
    rw [meet_congr hpos fun i' => Function.update_of_ne (fun heq =>
      hπ' (dIn_inj hpk (i'.isLt.trans_le hle) (i.isLt.trans_le hle) heq).1) _ _]
  · unfold pullTerm
    by_cases hans : g.answer ⟨π.1, π.2.1⟩ = none
    · rw [if_pos hans, if_pos hans]
      by_cases hi : i.val = 0
      · -- the first call: the walk ends at the point or passes it
        refine le_trans (le_of_eq ?_) le_add_self
        unfold meet pullStep
        rw [if_pos hi, ← hi, Function.update_self]
        dsimp only
        split_ifs <;> rfl
      · have h0 : Function.update ℓ (dIn pk π i.val) (some y) (dIn pk π 0) = ℓ (dIn pk π 0) :=
          Function.update_of_ne (fun heq => hi
            (dIn_inj hpk (Nat.zero_lt_two.trans_le (by norm_num)) (i.isLt.trans_le hle)
              heq).2.symm) _ _
        rcases h00 : ℓ (dIn pk π 0) with _ | y₀
        · -- the first call is still open
          refine le_trans (le_of_eq ?_) le_add_self
          have ht : Touched p F pk (Function.update ℓ (dIn pk π i.val) (some y)) π :=
            ⟨i, by rw [Function.update_self]; rfl⟩
          unfold meet pullStep
          rw [h0, h00, if_neg hi]
          dsimp only
          rw [if_pos ht]
          rfl
        · -- the first call was answered: nothing changes
          refine le_trans (le_of_eq ?_) le_self_add
          unfold meet
          rw [h0, h00]
    · rw [if_neg hans, if_neg hans]
      exact bot_le

/-- **A new answer costs at most two candidates on the average.** -/
theorem average_pullStep_le (hB : Balanced hp F) (pk : Fin N → PublicKey) (u : Fin N) (i : ℕ) :
    average (fun y : HashOutput => pullStep p (pk u).parameter i y) ≤ 2 / 2 ^ 128 := by
  unfold pullStep
  by_cases hi : i = 0
  · simp only [if_pos hi]
    have hsplit : ∀ y : HashOutput,
        (if Merkle.Landed p (pk u).parameter (MessageDigest.index p (bytes 32 y)) then pullRate p
          else 1 / 2 ^ 128) ≤
        pullRate p * (if Merkle.Landed p (pk u).parameter (MessageDigest.index p (bytes 32 y))
          then (1 : ℝ≥0∞) else 0) + 1 / 2 ^ 128 := by
      intro y
      split_ifs
      · rw [mul_one]
        exact le_self_add
      · exact le_add_self
    refine (average_mono hsplit).trans (le_of_eq ?_)
    rw [average_add, average_const, average_const_mul, average_landed_first hB pk u,
      pullRate_mul_landProb hp, ENNReal.div_add_div_same]
    norm_num
  · simp only [if_neg hi]
    exact le_of_eq (average_const _)

omit [Fintype F.Selection] in
/-- Before the random oracle is asked, no point costs anything. -/
theorem pullSum_of_log_none (g : GameState p F N) {ℓ : Bytes → Option HashOutput}
    (h : ∀ x, ℓ x = none) : pullSum pk g ℓ = 0 := by
  classical
  unfold pullSum
  refine Finset.sum_eq_zero fun π _ => ?_
  have hnot : ¬ Touched p F pk ℓ π := by
    rintro ⟨i, hi⟩
    rw [h] at hi
    exact absurd hi (by simp)
  unfold pullTerm meet
  rw [h]
  dsimp only
  rw [if_neg hnot]
  exact ite_self _

theorem coverPot_le_of {qH r : ℕ} {s s' : GameState p F N × SimState hp S N}
    (hX : coverGameX hp Snd pk qH r s' ≤ coverGameX hp Snd pk qH r s)
    (hpull : pullSum pk s'.1 s'.2.1.log ≤ pullSum pk s.1 s.2.1.log)
    (hhash : s.1.hashes ≤ s'.1.hashes) :
    coverPot hp Snd pk qH r s' ≤ coverPot hp Snd pk qH r s :=
  add_le_add (min_le_min le_rfl hX) (add_le_add hpull
    (mul_le_mul' (Nat.cast_le.mpr (by omega)) le_rfl))

/-! ## A hash call -/

/-- **A hash call within the budget does not raise the potential in expectation.** -/
theorem coverPot_hash_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    {z : SimState hp S N} (h : LInv hG pk (g, z)) (hlt : g.hashes < qH) (x : Bytes) :
    expectedValue ((lazyHash (keyGraph hp S N) x).run z)
        (fun w => coverPot hp Snd pk qH r
          (({ g with hashes := g.hashes + 1 } : GameState p F N), w.2)) ≤
      coverPot hp Snd pk qH r (g, z) := by
  classical
  obtain ⟨s, hs⟩ := z
  have hpk : Function.Injective pk := h.params.inj
  rcases hlog : s.log x with _ | y
  · by_cases hx : ∃ (π : Pt N) (i : Fin (digestCalls p F)), x = dIn pk π i.val
    · -- a new answer to a call of the digest of a point
      obtain ⟨π, i, rfl⟩ := hx
      have hbase : hs.base (dIn pk π i.val) = none := h.fresh _ hlog
      have hrun : (lazyHash (keyGraph hp S N) (dIn pk π i.val)).run (s, hs) =
          (fun y => (y,
            ({ log := Function.update s.log (dIn pk π i.val) (some y), flag := s.flag } :
              State Bytes HashOutput),
            { hs with base := hs.base.cacheQuery (dIn pk π i.val) y })) <$> ($ᵗ HashOutput) :=
        Layout.lazyHash_run_digest (pk π.1) π.2.1 i.val π.2.2 hlog hbase
      rw [hrun, expectedValue_map, expectedValue_uniformSample]
      have hβ : ((qH - g.hashes - 1 : ℕ) : ℝ≥0∞) * (2 / 2 ^ 128) + 2 / 2 ^ 128 =
          ((qH - g.hashes : ℕ) : ℝ≥0∞) * (2 / 2 ^ 128) := by
        have h1 : qH - g.hashes = qH - g.hashes - 1 + 1 := by omega
        conv_rhs => rw [h1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine (average_mono (g := fun y : HashOutput =>
        min 1 (coverX (r := r) hp Snd.Covers pk
          (Function.update s.log (dIn pk π i.val) (some y)) (SigPt g) (Dead hs.known)
          (qH - g.hashes - 1) (finalL hp pk g.opened g.requests)) +
        (pullSum pk g s.log + pullStep p (pk π.1).parameter i.val y +
          ((qH - g.hashes - 1 : ℕ) : ℝ≥0∞) * (2 / 2 ^ 128)))
        fun y => ?_).trans ?_
      · refine add_le_add (min_le_min le_rfl (le_of_eq ?_)) (add_le_add
          (pullSum_update_le hpk hB.le hB.pos g s.log π i y) (le_of_eq ?_))
        · unfold coverGameX
          dsimp only
          rw [Nat.sub_add_eq]
          rfl
        · dsimp only
          rw [Nat.sub_add_eq]
      · rw [average_add, average_add, average_add, average_const, average_const]
        refine add_le_add (le_min (average_le_of_le fun _ => min_le_left _ _)
          ((average_mono fun _ => min_le_right _ _).trans ?_)) ?_
        · exact average_coverX_update_le hB hpk (SigPt g) (Dead hs.known) (by omega) _ hlog
        · rw [add_assoc, add_comm (average _), ← hβ]
          exact add_le_add le_rfl (add_le_add le_rfl (average_pullStep_le hB pk π.1 i.val))
    · -- another input: the log of the calls of the digests stays
      refine expectedValue_le_of_support fun w hw => ?_
      have hle : KnownLE hs.known w.2.2.known :=
        knownLE_of_mem_lazySim (keyGraph hp S N) (.inl (.inr x)) hw
      have hlogw : ∀ (π : Pt N) (i : Fin (digestCalls p F)),
          w.2.1.log (dIn pk π i.val) = s.log (dIn pk π i.val) :=
        fun π i => log_eq_of_mem_lazyHash _ hw fun heq => hx ⟨π, i, heq.symm⟩
      refine coverPot_le_of ?_ ?_ ?_
      · refine coverX_mono (by dsimp only; omega) (fun tape fill => ?_) fun _ => le_rfl
        rintro ⟨π, ht, hex, hd, hc⟩
        rw [outs_congr (hlogw π)] at hd hc
        exact ⟨π, (touched_congr (hlogw π)).mp ht, hex, fun hdead => hd (hdead.mono hle), hc⟩
      · exact le_of_eq (pullSum_congr hB.pos g hlogw)
      · exact Nat.le_succ _
  · -- an input that was answered
    rw [lazyHash_run_logged _ hlog, expectedValue_pure]
    exact coverPot_le_of
      (coverX_mono (by dsimp only; omega) (fun _ _ h => h) fun _ => le_rfl) le_rfl
      (Nat.le_succ _)

/-! ## The end and the start -/

omit [Fintype F.Selection] in
/-- The index and the selection of the digest of a point whose calls were answered. -/
theorem ptD_logFun (ℓ : Bytes → Option HashOutput) (pk : Fin N → PublicKey) (π : Pt N) :
    ptD F hp (fun i => logFun ℓ (dIn pk π i.val)) =
      (⟨digestIndex (logFun ℓ) p F (pk π.1) π.2.1 π.2.2, MessageDigest.index_lt p hp _⟩,
        digestSelection (logFun ℓ) p F (pk π.1) π.2.1 π.2.2) := by
  refine Prod.ext (Fin.ext ?_) ?_
  · change MessageDigest.index p (digestOf p F _) = digestIndex (logFun ℓ) p F _ _ _
    unfold digestIndex
    rw [eval_digest_eq (logFun ℓ) pk π]
  · change MessageDigest.selection p F (digestOf p F _) = digestSelection (logFun ℓ) p F _ _ _
    unfold digestSelection
    rw [eval_digest_eq (logFun ℓ) pk π]

/-- **The potential is at least 1 when the digest of the forgery is covered.** -/
theorem one_le_coverPot (hB : Balanced hp F) (qH r : ℕ)
    {s : GameState p F N × SimState hp S N} (h : LInv hG pk s)
    (forgery : Forgery Message (Signature p F) N) (verified : Bool)
    (hcov : Covered Snd pk ((forgery, verified), s.1) s.2.1.log) :
    1 ≤ coverPot hp Snd pk qH r s := by
  classical
  obtain ⟨g, z⟩ := s
  have : Nonempty F.Selection := ⟨F.select []⟩
  obtain ⟨hlogged, hnosig, hcovers⟩ := hcov
  set π : Pt N := (forgery.user, forgery.message, forgery.signature.randomizer) with hπ
  have hall : ∀ i : Fin (digestCalls p F), (z.1.log (dIn pk π i.val)).isSome = true := by
    intro i
    refine hlogged _ ?_
    rw [MessageDigest.digest, log_bind, log_pure, List.append_nil, mem_log_sequenceFin]
    exact ⟨i, by rw [log_call]; exact List.mem_singleton.mpr rfl⟩
  have hone : ∀ (tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection)
      (fill : Fill p F N), hit hp Snd.Covers pk z.1.log (SigPt g) (Dead z.2.known)
        (finalL hp pk g.opened g.requests tape) fill = 1 := by
    intro tape fill
    unfold hit
    rw [if_pos]
    refine ⟨π, ⟨⟨0, hB.pos⟩, hall _⟩, hnosig, ?_, ?_⟩
    · rw [outs_of_logged hall, ptD_logFun]
      -- an index was opened in the instance, so its keys have a first valid encoding
      have hne : ∃ e ∈ g.opened, e.1 = forgery.user ∧ e.2.1.val =
          digestIndex (logFun z.1.log) p F (pk forgery.user) forgery.message
            forgery.signature.randomizer := by
        by_contra hno
        have hnil : (g.opened.filterMap fun e =>
            if e.1 = forgery.user ∧ e.2.1.val = digestIndex (logFun z.1.log) p F
              (pk forgery.user) forgery.message forgery.signature.randomizer
            then some e.2.2 else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro e he
          rw [if_neg fun hc => hno ⟨e, he, hc⟩]
        exact hG.covers_nil _ (hnil ▸ hcovers)
      obtain ⟨e, he, hu, hidx⟩ := hne
      refine not_dead_of_firstValid fun j => ?_
      obtain ⟨c, d, hfv⟩ := h.searched e he j
      have he2 : e.2.1 = ⟨digestIndex (logFun z.1.log) p F (pk forgery.user) forgery.message
          forgery.signature.randomizer, MessageDigest.index_lt p hp _⟩ := Fin.ext hidx
      rw [hu, he2] at hfv
      exact ⟨c, d, hfv⟩
    · rw [outs_of_logged hall, ptD_logFun]
      change Snd.Covers (Cover.openedAt (finalL hp pk g.opened g.requests tape forgery.user) _) _
      refine hG.covers_mono _ _ _ (fun s hs => ?_) hcovers
      obtain ⟨e, he, hes⟩ := List.mem_filterMap.mp hs
      by_cases hc : e.1 = forgery.user ∧ e.2.1.val = digestIndex (logFun z.1.log) p F
          (pk forgery.user) forgery.message forgery.signature.randomizer
      · rw [if_pos hc] at hes
        unfold Cover.openedAt
        refine List.mem_map.mpr ⟨(e.2.1, e.2.2), List.mem_filter.mpr
          ⟨List.mem_append_left _ (mem_openedBy.mpr ?_), decide_eq_true (Fin.ext hc.2)⟩,
          Option.some.inj hes⟩
        rw [← hc.1]
        exact he
      · rw [if_neg hc] at hes
        exact absurd hes (by simp)
  refine le_trans ?_ le_self_add
  refine le_min le_rfl ?_
  calc (1 : ℝ≥0∞) = average (fun _ : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection =>
        (1 : ℝ≥0∞)) := (average_const 1).symm
    _ ≤ coverGameX hp Snd pk qH r (g, z) := by
        refine average_mono fun tape => le_trans (le_of_eq ?_) le_self_add
        unfold hitAvg
        rw [show (fun fill : Fill p F N => hit hp Snd.Covers pk z.1.log (SigPt g)
          (Dead z.2.known) (finalL hp pk g.opened g.requests tape) fill) = fun _ => 1 from
          funext (hone tape), average_const]

/-- **The potential at the start**, when the random oracle was not asked. -/
theorem coverPot_start (hnil : ∀ s, ¬ Snd.Covers [] s) (qH r : ℕ) {z : SimState hp S N}
    (hlog : ∀ x, z.1.log x = none) :
    coverPot hp Snd pk qH r ({}, z) ≤
      qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r + qH * (2 / 2 ^ 128) := by
  classical
  have hnot : ∀ π : Pt N, ¬ Touched p F pk z.1.log π := by
    rintro π ⟨i, hi⟩
    rw [hlog] at hi
    exact absurd hi (by simp)
  have hpull : pullSum pk ({} : GameState p F N) z.1.log = 0 := pullSum_of_log_none _ hlog
  have hX : coverGameX hp Snd pk qH r (({} : GameState p F N), z) =
      qH * coverMax Snd.Covers p.totalHeight p.keptHeight N r := by
    rw [← average_maxFraction_eq_coverMax Snd.Covers (place hp pk) (place_injective pk) hnil,
      ← average_const_mul]
    unfold coverGameX coverX
    refine congrArg average (funext fun tape => ?_)
    have hh : hitAvg hp Snd.Covers pk z.1.log (SigPt ({} : GameState p F N))
        (Dead z.2.known) (finalL hp pk ({} : GameState p F N).opened
          ({} : GameState p F N).requests tape) = 0 := by
      refine le_antisymm (average_le_of_le fun fill => ?_) bot_le
      unfold hit
      rw [if_neg]
      rintro ⟨π, ht, -⟩
      exact hnot π ht
    rw [hh, zero_add]
    rfl
  unfold coverPot
  rw [hX]
  dsimp only
  rw [hpull, zero_add]
  exact add_le_add (min_le_right _ _) (le_of_eq (by simp))

end Sphincs.LeanSphincs
