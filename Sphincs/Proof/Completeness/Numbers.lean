import Sphincs.Proof.Completeness.Abort
import Sphincs.Proof.Completeness.Codewords

/-!
# The completeness error in numbers

A search of `m k` attempts, each of which succeeds with probability at least `1 / m`, fails with
probability at most `2^-k` (`one_sub_pow_le`). Both searches of the signer have `2^32` attempts:

* a randomizer lands with probability at least `2^-16` when at most 16 levels are pruned, so a
  walk fails with probability at most `2^-65536`;
* a counter encodes with probability at least `2^-14` under both codes (`encodeProb_ge`), so a
  message has no counter with probability at most `2^-262144`.

Against these, the numbers of walks and of messages do not count: `completenessError` is at
most `2^-64000`, and at most `2^-245000` for a key that keeps every index.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

/-! ## A search with many attempts -/

theorem one_add_mul_le_pow_ennreal (x : ℝ≥0∞) : ∀ m : ℕ, 1 + m * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
    calc 1 + ((m + 1 : ℕ) : ℝ≥0∞) * x = 1 + m * x + x := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
      _ ≤ (1 + m * x) * (1 + x) := by
          rw [mul_add, mul_one, add_mul, one_mul]
          exact add_le_add le_rfl le_self_add
      _ ≤ (1 + x) ^ m * (1 + x) := mul_le_mul' (one_add_mul_le_pow_ennreal x m) le_rfl
      _ = (1 + x) ^ (m + 1) := (pow_succ _ _).symm

theorem one_sub_mul_one_add_le (x : ℝ≥0∞) : (1 - x) * (1 + x) ≤ 1 := by
  rcases le_total x 1 with hx | hx
  · calc (1 - x) * (1 + x) = (1 - x) + (1 - x) * x := by rw [mul_add, mul_one]
      _ ≤ (1 - x) + 1 * x := add_le_add le_rfl (mul_le_mul' tsub_le_self le_rfl)
      _ = 1 := by rw [one_mul, tsub_add_cancel_of_le hx]
  · rw [tsub_eq_zero_of_le hx, zero_mul]
    exact zero_le_one

/-- **A search of `m k` attempts that succeed with probability at least `1 / m` each fails with
probability at most `2^-k`.** -/
theorem one_sub_pow_le {x : ℝ≥0∞} {m : ℕ} (hx : 1 ≤ m * x) (k : ℕ) :
    (1 - x) ^ (m * k) ≤ (1 / 2) ^ k := by
  have h2 : (2 : ℝ≥0∞) ≤ (1 + x) ^ m :=
    calc (2 : ℝ≥0∞) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ 1 + m * x := add_le_add le_rfl hx
      _ ≤ (1 + x) ^ m := one_add_mul_le_pow_ennreal x m
  have h1 : (1 - x) ^ m * 2 ≤ 1 :=
    calc (1 - x) ^ m * 2 ≤ (1 - x) ^ m * (1 + x) ^ m := mul_le_mul' le_rfl h2
      _ = ((1 - x) * (1 + x)) ^ m := (mul_pow _ _ _).symm
      _ ≤ 1 ^ m := pow_le_pow_left₀ bot_le (one_sub_mul_one_add_le x) m
      _ = 1 := one_pow m
  have hhalf : (1 - x) ^ m ≤ 1 / 2 :=
    (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr h1
  rw [pow_mul]
  exact pow_le_pow_left₀ bot_le hhalf k

/-! ## Powers of two -/

theorem two_mul_half : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
  rw [one_div]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem two_pow_mul_half_pow (a b : ℕ) : (2 : ℝ≥0∞) ^ a * (1 / 2) ^ (a + b) = (1 / 2) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, two_mul_half, one_pow, one_mul]

theorem half_pow_le {a b : ℕ} (h : a ≤ b) : ((1 : ℝ≥0∞) / 2) ^ b ≤ (1 / 2) ^ a :=
  pow_le_pow_right_of_le_one' (by rw [one_div]; exact ENNReal.inv_le_one.mpr one_le_two) h

theorem half_pow_eq (a : ℕ) : ((1 : ℝ≥0∞) / 2) ^ a = 1 / 2 ^ a := by
  rw [one_div, one_div, ENNReal.inv_pow]

/-! ## The two searches -/

variable {p : Params}

/-- A walk fails with probability at most `2^-65536` when at most 16 levels are pruned. -/
theorem walk_fails_le (hgap : p.totalHeight ≤ p.keptHeight + 16) :
    (1 - landProb p) ^ attemptLimit ≤ (1 / 2) ^ 65536 := by
  have hx : 1 ≤ ((2 ^ 16 : ℕ) : ℝ≥0∞) * landProb p := by
    unfold landProb
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← pow_add]
    have h0 : (2 : ℝ≥0∞) ^ p.totalHeight ≠ 0 := pow_ne_zero _ two_ne_zero
    have ht : (2 : ℝ≥0∞) ^ p.totalHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    calc (1 : ℝ≥0∞) = 2 ^ p.totalHeight / 2 ^ p.totalHeight := (ENNReal.div_self h0 ht).symm
      _ ≤ 2 ^ (16 + p.keptHeight) / 2 ^ p.totalHeight :=
          ENNReal.div_le_div_right (pow_le_pow_right₀ one_le_two (by omega)) _
  have key : (1 - landProb p) ^ (2 ^ 16 * 2 ^ 16) ≤ (1 / 2) ^ (2 ^ 16) := one_sub_pow_le hx _
  have e1 : attemptLimit = 2 ^ 16 * 2 ^ 16 := by
    unfold attemptLimit
    rw [← pow_add]
  have e2 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  rw [e1, e2]
  exact key

/-- A key that keeps every index needs no walk. -/
theorem walk_fails_eq_zero (hfull : p.keptHeight = p.totalHeight) :
    (1 - landProb p) ^ attemptLimit = 0 := by
  have h0 : (2 : ℝ≥0∞) ^ p.totalHeight ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ p.totalHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  unfold landProb
  rw [hfull, ENNReal.div_self h0 ht, tsub_self]
  exact zero_pow (by unfold attemptLimit; positivity)

/-- A message has no counter with probability at most `2^-262144` when a counter encodes with
probability at least `2^-14`. -/
theorem counters_fail_le (henc : 1 / 2 ^ 14 ≤ encodeProb p) :
    (1 - encodeProb p) ^ WotsC.counterLimit ≤ (1 / 2) ^ 262144 := by
  have hx : 1 ≤ ((2 ^ 14 : ℕ) : ℝ≥0∞) * encodeProb p := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 : ℝ≥0∞) = 2 ^ 14 * (1 / 2 ^ 14) := by
          rw [one_div]
          exact (ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).symm
      _ ≤ 2 ^ 14 * encodeProb p := mul_le_mul' le_rfl henc
  have key : (1 - encodeProb p) ^ (2 ^ 14 * 2 ^ 18) ≤ (1 / 2) ^ (2 ^ 18) := one_sub_pow_le hx _
  have e1 : WotsC.counterLimit = 2 ^ 14 * 2 ^ 18 := by
    unfold WotsC.counterLimit
    rw [← pow_add]
  have e2 : (262144 : ℕ) = 2 ^ 18 := by norm_num
  rw [e1, e2]
  exact key

/-! ## The codes -/

theorem div_le_cast_div {c : ℕ} (hc : 2 ^ 114 ≤ c) :
    (1 : ℝ≥0∞) / 2 ^ 14 ≤ (c : ℝ≥0∞) / 2 ^ 128 := by
  have h2 : (2 : ℝ≥0∞) ^ 114 ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ 114 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc (1 : ℝ≥0∞) / 2 ^ 14 = 2 ^ 114 * 1 / (2 ^ 114 * 2 ^ 14) :=
        (ENNReal.mul_div_mul_left 1 (2 ^ 14) h2 ht).symm
    _ = ((2 ^ 114 : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
        rw [mul_one, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (c : ℝ≥0∞) / 2 ^ 128 := ENNReal.div_le_div_right (Nat.cast_le.mpr hc) _

/-- **Under the signer-friendly code a counter encodes with probability
`23195210617839120199658819909693679 / 2^128`**, about `2^-13.84`. -/
theorem encodeProb_signerFriendly (hp : p.Valid) (hw : p.winternitzBits = 2)
    (hv : p.chains = 64) (hT : p.targetSum = 128) :
    encodeProb p = 23195210617839120199658819909693679 / 2 ^ 128 := by
  rw [encodeProb_eq hp, Params.chainLength, hw, hv, hT, show (2 : ℕ) ^ 2 = 4 from rfl,
    ways_signerFriendly, Nat.cast_ofNat]

/-- **Under the compact code a counter encodes with probability
`337423398248302050297170415336696640 / 2^128`**, about `2^-9.98`. -/
theorem encodeProb_compact (hp : p.Valid) (hw : p.winternitzBits = 4) (hv : p.chains = 32)
    (hT : p.targetSum = 301) :
    encodeProb p = 337423398248302050297170415336696640 / 2 ^ 128 := by
  rw [encodeProb_eq hp, Params.chainLength, hw, hv, hT, show (2 : ℕ) ^ 4 = 16 from rfl,
    ways_compact, Nat.cast_ofNat]

/-- Under both codes a counter encodes with probability at least `2^-14`. -/
theorem encodeProb_ge (hp : p.Valid)
    (hcode : (p.winternitzBits = 2 ∧ p.chains = 64 ∧ p.targetSum = 128) ∨
      (p.winternitzBits = 4 ∧ p.chains = 32 ∧ p.targetSum = 301)) :
    1 / 2 ^ 14 ≤ encodeProb p := by
  rcases hcode with ⟨hw, hv, hT⟩ | ⟨hw, hv, hT⟩
  · rw [encodeProb_signerFriendly hp hw hv hT]
    exact_mod_cast div_le_cast_div (c := 23195210617839120199658819909693679) (by norm_num)
  · rw [encodeProb_compact hp hw hv hT]
    exact_mod_cast div_le_cast_div (c := 337423398248302050297170415336696640) (by norm_num)

/-! ## The bound -/

/-- The messages of the counters: at most `2^16769` when a key has at most 2048 bytes. -/
theorem messages_le {keyBytes : ℕ} (hkey : keyBytes ≤ 2048) :
    (256 : ℝ≥0∞) ^ 64 + 256 ^ (48 + keyBytes) ≤ 2 ^ 16769 := by
  have h256 : (256 : ℝ≥0∞) = 2 ^ 8 := by norm_num
  have hle : ∀ {n : ℕ}, n ≤ 2096 → (256 : ℝ≥0∞) ^ n ≤ 2 ^ 16768 := fun {n} hn => by
    rw [h256, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  calc (256 : ℝ≥0∞) ^ 64 + 256 ^ (48 + keyBytes) ≤ 2 ^ 16768 + 2 ^ 16768 :=
        add_le_add (hle (by norm_num)) (hle (by omega))
    _ = 2 ^ 16769 := by rw [← two_mul, ← pow_succ']

/-- **The completeness error of a key that keeps every index is at most `2^-245000`.** -/
theorem completenessError_le_of_full (hfull : p.keptHeight = p.totalHeight)
    (henc : 1 / 2 ^ 14 ≤ encodeProb p) {keyBytes : ℕ} (hkey : keyBytes ≤ 2048) :
    completenessError p keyBytes ≤ 1 / 2 ^ 245000 := by
  have hwalk := walk_fails_eq_zero hfull
  unfold landProb at hwalk
  unfold completenessError
  rw [hwalk, mul_zero, zero_add, ← half_pow_eq]
  calc (256 ^ 64 + 256 ^ (48 + keyBytes)) * (1 - encodeProb p) ^ WotsC.counterLimit
      ≤ 2 ^ 16769 * (1 / 2) ^ (16769 + 245375) :=
        mul_le_mul' (messages_le hkey) (counters_fail_le henc)
    _ = (1 / 2) ^ 245375 := two_pow_mul_half_pow _ _
    _ ≤ (1 / 2) ^ 245000 := half_pow_le (by norm_num)

/-- **The completeness error of a key with at most 16 pruned levels is at most `2^-64000`.** -/
theorem completenessError_le_of_pruned (hgap : p.totalHeight ≤ p.keptHeight + 16)
    (henc : 1 / 2 ^ 14 ≤ encodeProb p) {keyBytes : ℕ} (hkey : keyBytes ≤ 2048) :
    completenessError p keyBytes ≤ 1 / 2 ^ 64000 := by
  have hwalk := walk_fails_le hgap
  unfold landProb at hwalk
  unfold completenessError
  rw [← half_pow_eq]
  calc 2 ^ 768 * (1 - 2 ^ p.keptHeight / 2 ^ p.totalHeight) ^ attemptLimit +
        (256 ^ 64 + 256 ^ (48 + keyBytes)) * (1 - encodeProb p) ^ WotsC.counterLimit
      ≤ 2 ^ 768 * (1 / 2) ^ (768 + 64768) + 2 ^ 16769 * (1 / 2) ^ (16769 + 245375) :=
        add_le_add (mul_le_mul' le_rfl hwalk)
          (mul_le_mul' (messages_le hkey) (counters_fail_le henc))
    _ = (1 / 2) ^ 64768 + (1 / 2) ^ 245375 := by
        rw [two_pow_mul_half_pow, two_pow_mul_half_pow]
    _ ≤ (1 / 2) ^ 64768 + (1 / 2) ^ 64768 := add_le_add le_rfl (half_pow_le (by norm_num))
    _ = 2 ^ 1 * (1 / 2) ^ (1 + 64767) := by rw [pow_one, two_mul]
    _ = (1 / 2) ^ 64767 := two_pow_mul_half_pow _ _
    _ ≤ (1 / 2) ^ 64000 := half_pow_le (by norm_num)

end Sphincs.LeanSphincs
