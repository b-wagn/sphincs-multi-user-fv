import Sphincs.Proof.Reduction.SignFrame

/-!
# The walk of the randomizers: what it can lose

A signature tries the randomizers `R, R + δ, R + 2δ, …` until the index of a digest lands in the
kept subtree of its user. The start `R` is uniform and the step `δ` is odd.

* The candidates of the walk are different: an odd step does not come back within `2 ^ 128`
  steps (`walk_ne_start`).
* `walkLoss` bounds what the walk loses when candidates are touched points: 1 where the walk
  ends at a touched point, and the loss of the rest of the walk when the candidate does not
  land. A touched point that the walk passes costs nothing by itself, but the walk reaches the
  next candidate for sure. On average over the start the loss is at most the cost `pullWeight`
  of the points of the request (`average_walkLoss_le_pull`): every candidate of the walk is
  uniform, a point where the walk ends is met by one of the `1 / landProb` candidates that the
  walk tries on the average, and a point that the walk passes adds one candidate.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

/-! ## The candidates of a walk are different -/

/-- The step of a walk is odd. -/
theorem toNat_or_one_mod_two (x : Digest) : (x ||| 1).toNat % 2 = 1 := by
  rw [BitVec.toNat_or]
  simp [Nat.or_mod_two_eq_one]

theorem natCast_mul_ne_zero {δ : Digest} (hodd : δ.toNat % 2 = 1) {k : ℕ} (hk0 : 0 < k)
    (hk : k < 2 ^ 128) : (k : Digest) * δ ≠ 0 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.natCast_eq_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at ht
  have hdvd : 2 ^ 128 ∣ k * δ.toNat := Nat.dvd_of_mod_eq_zero ht
  have hcop : Nat.Coprime (2 ^ 128) δ.toNat :=
    Nat.Coprime.pow_left 128 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
  have := hcop.dvd_of_dvd_mul_right hdvd
  exact absurd (Nat.le_of_dvd hk0 this) (by omega)

/-- **A walk with an odd step does not come back** within `2 ^ 128` steps. -/
theorem walk_ne_start {δ : Digest} (hodd : δ.toNat % 2 = 1) (R : Digest) {k : ℕ} (hk0 : 0 < k)
    (hk : k < 2 ^ 128) : R + (k : Digest) * δ ≠ R := fun h =>
  natCast_mul_ne_zero hodd hk0 hk (by simpa using h)

/-! ## The loss of a walk -/

/-- **What a walk can lose** to the candidates that it meets: 1 where it ends at a point whose
first call was answered; the loss of the rest of the walk where it passes such a point; where
only another call of the point was answered, 1 when the candidate lands, with probability
`1 - q`, and otherwise the loss of the rest; and, with the probability `q` that a new candidate
does not land, the loss of the rest of the walk. -/
noncomputable def walkLoss (q : ℝ≥0∞) (κ : Digest → Meet) (δ : Digest) : ℕ → Digest → ℝ≥0∞
  | 0, _ => 0
  | n + 1, R =>
    match κ R with
    | .stop => 1
    | .pass => walkLoss q κ δ n (R + δ)
    | .ajar => (1 - q) + q * walkLoss q κ δ n (R + δ)
    | .free => q * walkLoss q κ δ n (R + δ)

/-- The loss depends on what the walk meets at its candidates only. -/
theorem walkLoss_congr (q : ℝ≥0∞) {κ κ' : Digest → Meet} (δ : Digest) :
    ∀ (n : ℕ) (R : Digest),
      (∀ j < n, κ (R + (j : Digest) * δ) = κ' (R + (j : Digest) * δ)) →
      walkLoss q κ δ n R = walkLoss q κ' δ n R
  | 0, _, _ => rfl
  | n + 1, R, h => by
    have h0 : κ R = κ' R := by simpa using h 0 (Nat.succ_pos n)
    have hrest := walkLoss_congr q (κ := κ) (κ' := κ') δ n (R + δ) fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      have e : R + ((j + 1 : ℕ) : Digest) * δ = R + δ + (j : Digest) * δ := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rwa [e] at this
    rw [walkLoss, walkLoss, hrest, h0]

/-- A walk loses at most everything. -/
theorem walkLoss_le_one {q : ℝ≥0∞} (hq : q ≤ 1) (κ : Digest → Meet) (δ : Digest) :
    ∀ (n : ℕ) (R : Digest), walkLoss q κ δ n R ≤ 1
  | 0, _ => by
    rw [walkLoss]
    exact bot_le
  | n + 1, R => by
    have ih := walkLoss_le_one hq κ δ n (R + δ)
    rw [walkLoss]
    cases κ R with
    | stop => exact le_rfl
    | pass => exact ih
    | ajar =>
      calc (1 - q) + q * walkLoss q κ δ n (R + δ) ≤ (1 - q) + q * 1 :=
            add_le_add le_rfl (mul_le_mul' le_rfl ih)
        _ = 1 := by rw [mul_one, tsub_add_cancel_of_le hq]
    | free =>
      calc q * walkLoss q κ δ n (R + δ) ≤ 1 * 1 := mul_le_mul' hq ih
        _ = 1 := one_mul 1

/-- What a candidate weighs in the loss of a walk whose candidates land with probability `P`. -/
noncomputable def Meet.weight (P : ℝ≥0∞) : Meet → ℝ≥0∞
  | .stop => 1
  | .pass => P
  | .ajar => P
  | .free => 0

/-- The loss of a walk is the weight of its candidate and, with the probability not to land,
the loss of the rest. -/
theorem walkLoss_succ_le {P : ℝ≥0∞} (hP1 : P ≤ 1) (κ : Digest → Meet) (δ : Digest) (n : ℕ)
    (R : Digest) :
    walkLoss (1 - P) κ δ (n + 1) R ≤
      (κ R).weight P + (1 - P) * walkLoss (1 - P) κ δ n (R + δ) := by
  have hle := walkLoss_le_one (tsub_le_self : 1 - P ≤ 1) κ δ n (R + δ)
  rw [walkLoss]
  cases κ R with
  | stop => exact le_self_add
  | pass =>
    calc walkLoss (1 - P) κ δ n (R + δ)
        = P * walkLoss (1 - P) κ δ n (R + δ) + (1 - P) * walkLoss (1 - P) κ δ n (R + δ) := by
          rw [← add_mul, add_tsub_cancel_of_le hP1, one_mul]
      _ ≤ P * 1 + (1 - P) * walkLoss (1 - P) κ δ n (R + δ) :=
          add_le_add (mul_le_mul' le_rfl hle) le_rfl
      _ = _ := by rw [mul_one]; rfl
  | ajar =>
    refine le_of_eq ?_
    rw [ENNReal.sub_sub_cancel one_ne_top hP1]
    rfl
  | free =>
    refine le_of_eq ?_
    change _ = 0 + _
    rw [zero_add]

/-- **The loss of a walk, on average over its start**: the average weight of a candidate,
divided by the probability to land. -/
theorem average_walkLoss_le {P : ℝ≥0∞} (hP0 : P ≠ 0) (hP1 : P ≤ 1) (κ : Digest → Meet)
    (δ : Digest) (n : ℕ) :
    average (fun R : Digest => walkLoss (1 - P) κ δ n R) ≤
      average (fun R : Digest => (κ R).weight P) / P := by
  have hPtop : P ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hP1
  induction n with
  | zero =>
    refine (average_le_of_le (c := 0) fun R => le_of_eq ?_).trans bot_le
    rw [walkLoss]
  | succ n ih =>
    have hshift : average (fun R : Digest => walkLoss (1 - P) κ δ n (R + δ)) =
        average fun R : Digest => walkLoss (1 - P) κ δ n R :=
      average_equiv (Equiv.addRight δ) _
    refine (average_mono fun R => walkLoss_succ_le hP1 κ δ n R).trans ?_
    rw [average_add, average_const_mul, hshift]
    calc average (fun R : Digest => (κ R).weight P) +
          (1 - P) * average (fun R : Digest => walkLoss (1 - P) κ δ n R)
        ≤ average (fun R : Digest => (κ R).weight P) +
          (1 - P) * (average (fun R : Digest => (κ R).weight P) / P) :=
          add_le_add le_rfl (mul_le_mul' le_rfl ih)
      _ = P * (average (fun R : Digest => (κ R).weight P) / P) +
          (1 - P) * (average (fun R : Digest => (κ R).weight P) / P) := by
          rw [ENNReal.mul_div_cancel hP0 hPtop]
      _ = average (fun R : Digest => (κ R).weight P) / P := by
          rw [← add_mul, add_tsub_cancel_of_le hP1, one_mul]

variable {p : Params}

/-- The weight of a candidate, among the `2 ^ 128` starts and by the probability to land, is at
most what its point costs. -/
theorem weight_le_pullWeight (hp : p.Valid) (m : Meet) :
    m.weight (landProb p) * (2 ^ 128 : ℝ≥0∞)⁻¹ * (landProb p)⁻¹ ≤ pullWeight p m := by
  have hP0 := landProb_ne_zero p
  have hPt := landProb_ne_top hp
  have hpass : landProb p * (2 ^ 128 : ℝ≥0∞)⁻¹ * (landProb p)⁻¹ = 1 / 2 ^ 128 := by
    rw [mul_right_comm, ENNReal.mul_inv_cancel hP0 hPt, one_mul, one_div]
  cases m with
  | stop =>
    refine le_of_eq ?_
    change 1 * (2 ^ 128 : ℝ≥0∞)⁻¹ * (landProb p)⁻¹ = pullRate p
    unfold pullRate
    rw [div_eq_mul_inv, div_eq_mul_inv]
  | pass => exact le_of_eq hpass
  | ajar =>
    refine (le_of_eq hpass).trans ?_
    change (1 : ℝ≥0∞) / 2 ^ 128 ≤ 2 / 2 ^ 128
    exact ENNReal.div_le_div_right (by norm_num) _
  | free =>
    change 0 * (2 ^ 128 : ℝ≥0∞)⁻¹ * (landProb p)⁻¹ ≤ _
    rw [zero_mul, zero_mul]
    exact bot_le

/-- **The loss of a walk, on average over its start, is at most the cost of the points of its
candidates.** -/
theorem average_walkLoss_le_pull (hp : p.Valid) (κ : Digest → Meet) (δ : Digest) (n : ℕ) :
    average (fun R : Digest => walkLoss (1 - landProb p) κ δ n R) ≤
      ∑ R : Digest, pullWeight p (κ R) := by
  refine (average_walkLoss_le (landProb_ne_zero p) (landProb_le_one hp) κ δ n).trans ?_
  unfold average
  rw [show Fintype.card Digest = Fintype.card (BitVec 128) from rfl, Fintype.card_bitVec,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun R _ => weight_le_pullWeight hp (κ R)

end Sphincs.LeanSphincs
