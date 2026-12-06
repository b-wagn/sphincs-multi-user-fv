import Sphincs.Proof.Reduction.CoverPotential

/-!
# The probability to land

A signature tries randomizers until the index of a digest lands in the kept subtree of its user.

* A uniform index lands with probability `landProb`, and it is then uniform over the kept
  instances (`average_landed`, `average_landed_first`).
* `pullRate` is what a point whose index lands can cost a signature of its request: the
  probability that the walk of the randomizers meets it.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

/-- The probability that a uniform index lies in the kept subtree. -/
noncomputable def landProb (p : Params) : ℝ≥0∞ := 2 ^ p.keptHeight / 2 ^ p.totalHeight

/-- What a point whose index lands can cost a signature of its request: the probability that
the walk of the randomizers meets it. -/
noncomputable def pullRate (p : Params) : ℝ≥0∞ := 1 / 2 ^ 128 / landProb p

variable {p : Params}

theorem landProb_ne_zero (p : Params) : landProb p ≠ 0 := by
  unfold landProb
  exact ENNReal.div_ne_zero.mpr ⟨pow_ne_zero _ two_ne_zero, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩

theorem landProb_le_one (hp : p.Valid) : landProb p ≤ 1 := by
  unfold landProb
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact pow_le_pow_right₀ (by norm_num) hp.kept_le

theorem landProb_ne_top (hp : p.Valid) : landProb p ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top (landProb_le_one hp)

/-- A point whose index lands is met with probability `2^-128` per candidate. -/
theorem pullRate_mul_landProb (hp : p.Valid) : pullRate p * landProb p = 1 / 2 ^ 128 := by
  unfold pullRate
  exact ENNReal.div_mul_cancel (landProb_ne_zero p) (landProb_ne_top hp)

theorem pullRate_ne_top (p : Params) : pullRate p ≠ ⊤ := by
  unfold pullRate
  exact ENNReal.div_ne_top (ENNReal.div_ne_top one_ne_top (pow_ne_zero _ two_ne_zero))
    (landProb_ne_zero p)

/-- The answer to one call is uniform when all are. -/
theorem average_coord {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [Nonempty β] (x : α)
    (g : β → ℝ≥0∞) : average (fun o : α → β => g (o x)) = average g := by
  have h := average_average_update x fun o : α → β => g (o x)
  simp only [Function.update_self, average_const] at h
  exact h.symm

variable {hp : p.Valid} {F : FewTime} [Fintype F.Selection] {N : ℕ}

/-- **A uniform digest lands with probability `landProb`, and it is then uniform over the kept
instances of the user.** -/
theorem average_landed (pk : Fin N → PublicKey) (u : Fin N)
    (f : Fin (2 ^ p.totalHeight) × F.Selection → ℝ≥0∞) :
    average (fun d : Fin (2 ^ p.totalHeight) × F.Selection =>
        if Merkle.Landed p (pk u).parameter d.1.val then f d else 0) =
      landProb p * average fun d : Fin (2 ^ p.keptHeight) × F.Selection =>
        f (placeDigest (place hp pk) u d) := by
  classical
  have hinj : Function.Injective
      (placeDigest (place hp pk) u : Fin (2 ^ p.keptHeight) × F.Selection → _) := by
    intro d d' h
    have h1 : place hp pk u d.1 = place hp pk u d'.1 :=
      congrArg (fun x : Fin (2 ^ p.totalHeight) × F.Selection => x.1) h
    have h2 : d.2 = d'.2 := congrArg (fun x : Fin (2 ^ p.totalHeight) × F.Selection => x.2) h
    exact Prod.ext (place_injective pk u h1) h2
  have hfilter : (Finset.univ.filter fun d : Fin (2 ^ p.totalHeight) × F.Selection =>
      Merkle.Landed p (pk u).parameter d.1.val) =
      Finset.univ.image (placeDigest (place hp pk) u) := by
    ext d
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hl⟩
      obtain ⟨i, hi⟩ := exists_place_of_landed (hp := hp) (pk := pk) hl
      exact ⟨(i, d.2), Finset.mem_univ _, Prod.ext hi rfl⟩
    · rintro ⟨d', -, rfl⟩
      exact ⟨Finset.mem_univ _, landed_place (hp := hp) pk u d'.1⟩
  have hsum : ∑ d : Fin (2 ^ p.totalHeight) × F.Selection,
      (if Merkle.Landed p (pk u).parameter d.1.val then f d else 0) =
      ∑ d : Fin (2 ^ p.keptHeight) × F.Selection, f (placeDigest (place hp pk) u d) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_image fun a _ b _ h => hinj h]
  have key : ∀ S H B s Hi Bi si : ℝ≥0∞, B * Bi = 1 →
      S * (Hi * si) = B * Hi * (S * (Bi * si)) := by
    intro S H B s Hi Bi si h
    calc S * (Hi * si) = B * Bi * (S * (Hi * si)) := by rw [h, one_mul]
      _ = B * Hi * (S * (Bi * si)) := by ring
  have hB0 : (2 : ℝ≥0∞) ^ p.keptHeight ≠ 0 := pow_ne_zero _ two_ne_zero
  have hBt : (2 : ℝ≥0∞) ^ p.keptHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hH0 : (2 : ℝ≥0∞) ^ p.totalHeight ≠ 0 := pow_ne_zero _ two_ne_zero
  have hHt : (2 : ℝ≥0∞) ^ p.totalHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  unfold average landProb
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hH0) (Or.inl hHt),
    ENNReal.mul_inv (Or.inl hB0) (Or.inl hBt)]
  exact key _ (2 ^ p.totalHeight) _ (Fintype.card F.Selection) _ _ _
    (ENNReal.mul_inv_cancel hB0 hBt)

/-- **The first call of a digest lands with probability `landProb`.** -/
theorem average_landed_first (hB : Balanced hp F) (pk : Fin N → PublicKey) (u : Fin N) :
    average (fun y : HashOutput =>
        if Merkle.Landed p (pk u).parameter (MessageDigest.index p (bytes 32 y))
        then (1 : ℝ≥0∞) else 0) = landProb p := by
  have : Nonempty F.Selection := ⟨F.select []⟩
  have h1 := average_coord (⟨0, hB.pos⟩ : Fin (digestCalls p F)) fun y : HashOutput =>
    if Merkle.Landed p (pk u).parameter (MessageDigest.index p (bytes 32 y))
    then (1 : ℝ≥0∞) else 0
  have h2 := hB.uniform fun d : Fin (2 ^ p.totalHeight) × F.Selection =>
    if Merkle.Landed p (pk u).parameter d.1.val then (1 : ℝ≥0∞) else 0
  have h3 := average_landed (hp := hp) pk u fun _ : Fin (2 ^ p.totalHeight) × F.Selection =>
    (1 : ℝ≥0∞)
  rw [average_const, mul_one] at h3
  rw [← h1, ← h3, ← h2]
  refine congrArg average (funext fun o => ?_)
  change _ = if Merkle.Landed p (pk u).parameter (MessageDigest.index p (digestOf p F o))
    then (1 : ℝ≥0∞) else 0
  rw [index_digestOf hp o hB.pos]

end Sphincs.LeanSphincs
