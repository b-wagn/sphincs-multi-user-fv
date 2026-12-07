import Sphincs.Proof.Reduction.Bridge
import Sphincs.Proof.Reduction.Count
import Sphincs.Proof.Reduction.ForsDigest
import Sphincs.Proof.Reduction.ForestDigest
import Sphincs.Proof.Reduction.ForgeryBound

/-!
# The bound for FORS and for the forest

`advantage_le_bound` bounds the advantage for every few-time signature that a shape describes
and guards and whose digest is balanced. FORS and the forest are such; with the number of the
hashes of a key (`Params.hashes`, `Reduction/Count.lean`) this gives the bound `forgeryBound`
for both, from their `coverMax`.
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof Sphincs.Cover

variable {p : Params} {N : ℕ}

theorem forgeryBound_mono (N qH hashes : ℕ) {c c' : ℝ≥0∞} (hc : c ≤ c') :
    forgeryBound N qH hashes c ≤ forgeryBound N qH hashes c' := by
  unfold forgeryBound
  gcongr

/-- The bound of `advantage_le_bound` is at most `forgeryBound`, for a key with at most `hashes`
hashes. -/
theorem bound_le_forgeryBound (qH : ℕ) (c : ℝ≥0∞) {sep keys hashes : ℕ}
    (hcount : 2 + sep + 2 * (keys * 2 ^ 32) ≤ 2 * hashes + 2) :
    ((N * (N - 1) / 2 : ℕ) * ((2 + (sep : ℝ≥0∞)) / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (2 * ((keys : ℝ≥0∞) * 2 ^ 32) / 2 ^ 256)) +
        (qH * c + qH * (2 / 2 ^ 128) +
          qH * (1 / 2 ^ 128) + qH * (1 / 2 ^ 128) + qH * (2 * N / 2 ^ 256 + 2 / 2 ^ 128) +
          (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 128) * (qH * (4 / 2 ^ 128))) ≤
      forgeryBound N qH hashes c := by
  have hXX : ((2 : ℝ≥0∞) ^ 256)⁻¹ = (2 ^ 128)⁻¹ * (2 ^ 128)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← pow_add]
  have hcast : 2 + (sep : ℝ≥0∞) + 2 * ((keys : ℝ≥0∞) * 2 ^ 32) ≤ 2 * (hashes : ℝ≥0∞) + 2 := by
    exact_mod_cast hcount
  calc ((N * (N - 1) / 2 : ℕ) * ((2 + (sep : ℝ≥0∞)) / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (2 * ((keys : ℝ≥0∞) * 2 ^ 32) / 2 ^ 256)) +
        (qH * c + qH * (2 / 2 ^ 128) +
          qH * (1 / 2 ^ 128) + qH * (1 / 2 ^ 128) + qH * (2 * N / 2 ^ 256 + 2 / 2 ^ 128) +
          (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 128) * (qH * (4 / 2 ^ 128)))
      = (N * (N - 1) / 2 : ℕ) * ((2 + (sep : ℝ≥0∞) + 2 * ((keys : ℝ≥0∞) * 2 ^ 32)) *
          (2 ^ 256)⁻¹) + (qH * (c + 6 / 2 ^ 128 + 2 * N / 2 ^ 256) +
            (N * (N - 1) / 2 : ℕ) * (4 * qH * (2 ^ 256)⁻¹)) := by
        simp only [div_eq_mul_inv]
        rw [hXX]
        ring
    _ ≤ (N * (N - 1) / 2 : ℕ) * ((2 * (hashes : ℝ≥0∞) + 2) * (2 ^ 256)⁻¹) +
          (qH * (c + 6 / 2 ^ 128 + 2 * N / 2 ^ 256) +
            (N * (N - 1) / 2 : ℕ) * (4 * qH * (2 ^ 256)⁻¹)) := by
        gcongr
    _ = forgeryBound N qH hashes c := by
        unfold forgeryBound
        simp only [div_eq_mul_inv]
        ring

theorem Params.Valid.trees_le (hp : p.Valid) : 2 ^ p.treeBits 0 ≤ 2 ^ 96 :=
  Nat.pow_le_pow_right (by norm_num) (by
    have := hp.totalHeight_le
    unfold Params.treeBits
    omega)

theorem Params.Valid.leaves_le (hp : p.Valid) : 2 ^ p.layerHeight 0 ≤ 2 ^ 32 :=
  Nat.pow_le_pow_right (by norm_num) ((hp.layerHeight_le 0).trans hp.totalHeight_le)

/-- **FORS among `N` users.** -/
theorem Fors.advantage_le_forgeryBound (hp : p.Valid) {k a : ℕ} (hv : Fors.Valid k a)
    (qH r : ℕ) (adversary : Adversary OracleWorld PublicKey Message (Signature p (fors k a)) N)
    (hH : HasHashBound (scheme p (fors k a)) {.adversary, .verifier} adversary qH)
    (hR : HasRequestBound (scheme p (fors k a)) adversary r) {c : ℝ≥0∞}
    (hc : coverMax (Fors.Covers (k := k) (a := a)) p.totalHeight p.keptHeight N r ≤ c) :
    advantage (scheme p (fors k a)) adversary ≤
      forgeryBound N qH (p.hashes (3 * (k * 2 ^ a) + 1)) c :=
  ((advantage_le_bound (hp := hp) (fors_agrees k a) (Fors.guards hv hp.trees_le hp.leaves_le)
    (Fors.balanced hp hv) qH r adversary hH hR).trans
      (bound_le_forgeryBound qH _ (count_le hp _
        (Fors.card_shape_idx_le hp hv hp.trees_le hp.leaves_le)))).trans
    (forgeryBound_mono N qH _ hc)

/-- **The forest among `N` users.** -/
theorem Forest.advantage_le_forgeryBound (hp : p.Valid) {T : ℕ} (hv : Forest.Valid T)
    (hT : T ≠ 1) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p (forest T)) N)
    (hH : HasHashBound (scheme p (forest T)) {.adversary, .verifier} adversary qH)
    (hR : HasRequestBound (scheme p (forest T)) adversary r) {c : ℝ≥0∞}
    (hc : coverMax (Forest.Covers (T := T)) p.totalHeight p.keptHeight N r ≤ c) :
    advantage (scheme p (forest T)) adversary ≤ forgeryBound N qH (p.hashes 59120) c :=
  ((advantage_le_bound (hp := hp) (forest_agrees T)
    (Forest.guards hv hT hp.trees_le hp.leaves_le) (Forest.balanced hp hv) qH r adversary hH
    hR).trans (bound_le_forgeryBound qH _ (count_le hp _
      (Forest.card_shape_idx_le hp hv hT hp.trees_le hp.leaves_le)))).trans
    (forgeryBound_mono N qH _ hc)

end Sphincs.LeanSphincs
