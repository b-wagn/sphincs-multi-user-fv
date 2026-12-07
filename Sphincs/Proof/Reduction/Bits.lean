import Sphincs.Model.BitSecurity
import Sphincs.Proof.Cover.ForsMoments
import Sphincs.Proof.Cover.ForestMoments
import Sphincs.Proof.Reduction.Instances

/-!
# From the bound to bits

`forgeryBound` is a bound for every number `qH` of hash calls. For `qH ≥ 1` it is at most
`qH · hashLoss`, where `hashLoss` is a rational number that depends on the number of users, the
number of hashes of a key and the bound `c` on the largest covered fraction. So a scheme has
`bits` bits of security as soon as `hashLoss ≤ 2^-bits`, which is a comparison of two rational
numbers (`GivesBits`): the kernel decides it by evaluation.

With a certificate for the largest covered fraction (`Cover/Certificate.lean`) this is the whole
proof of a parameter set (`Fors.hasSecurityBits_of_certificate`,
`Forest.hasSecurityBits_of_certificate`): the shape of the key is valid, the table lies above
the moments of the few-time signature, the certificate holds, and its value gives the bits. All
four are decided by evaluation.
-/

open OracleComp OracleSpec ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof Sphincs.Cover

variable {p : Params}

/-- What one hash call gains at most among `2^ν` users whose keys have at most `hashes` hashes,
when the largest covered fraction is at most `c`: `forgeryBound` at `qH = 1`,

  `c + 6 / 2^128 + 2 N / 2^256 + N (N - 1) / 2 · (2 hashes + 6) / 2^256`  for `N = 2^ν`. -/
def hashLoss (ν hashes : ℕ) (c : ℚ) : ℚ :=
  c + ((6 * 2 ^ 128 + 2 * 2 ^ ν + 2 ^ ν * (2 ^ ν - 1) / 2 * (2 * hashes + 6) : ℕ) : ℚ) / 2 ^ 256

/-- The bound `c` on the largest covered fraction gives `bits` bits among `2^ν` users whose keys
have at most `hashes` hashes. -/
def GivesBits (ν hashes : ℕ) (c : ℚ) (bits : ℕ) : Prop :=
  0 ≤ c ∧ hashLoss ν hashes c ≤ 1 / 2 ^ bits

instance (ν hashes : ℕ) (c : ℚ) (bits : ℕ) : Decidable (GivesBits ν hashes c bits) :=
  inferInstanceAs (Decidable (0 ≤ c ∧ hashLoss ν hashes c ≤ 1 / 2 ^ bits))

/-- The largest number of bits that `c` gives: `⌊-log₂ hashLoss⌋`. No proof uses this function:
it tells which statement to write. -/
def bitsOf (ν hashes : ℕ) (c : ℚ) : ℕ :=
  (1 / hashLoss ν hashes c).floor.toNat.log2

/-- **With at least one hash call, `forgeryBound` is at most `qH / 2^bits`.** -/
theorem forgeryBound_le_div {ν hashes qH bits : ℕ} {c : ℚ} (hq : 1 ≤ qH)
    (hb : GivesBits ν hashes c bits) :
    forgeryBound (2 ^ ν) qH hashes (ENNReal.ofReal (c : ℝ)) ≤ qH / 2 ^ bits := by
  obtain ⟨hc0, hloss⟩ := hb
  have hc0' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
  set P : ℕ := 2 ^ ν * (2 ^ ν - 1) / 2 with hP
  have hnat : P * (2 * hashes + 2 + 4 * qH) ≤ qH * (P * (2 * hashes + 6)) := by
    have h1 : hashes ≤ hashes * qH := Nat.le_mul_of_pos_right _ hq
    calc P * (2 * hashes + 2 + 4 * qH)
        ≤ P * (2 * (hashes * qH) + 2 * qH + 4 * qH) := Nat.mul_le_mul_left _ (by omega)
      _ = qH * (P * (2 * hashes + 6)) := by ring
  have hcast : (P : ℝ≥0∞) * (2 * hashes + 2 + 4 * qH) ≤ qH * (P * (2 * hashes + 6)) := by
    exact_mod_cast hnat
  have hX : (2 : ℝ≥0∞) ^ 128 * (2 ^ 128)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hXX : ((2 : ℝ≥0∞) ^ 256)⁻¹ = (2 ^ 128)⁻¹ * (2 ^ 128)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← pow_add]
  -- the loss of one hash call, in `ℝ≥0∞`
  have hlossE : ENNReal.ofReal (c : ℝ) + 6 / 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) / 2 ^ 256 +
      (P : ℝ≥0∞) * ((2 * hashes + 6) / 2 ^ 256) =
        ENNReal.ofReal ((hashLoss ν hashes c : ℚ) : ℝ) := by
    have hreal : ((hashLoss ν hashes c : ℚ) : ℝ) =
        (c : ℝ) + ((6 * 2 ^ 128 + 2 * 2 ^ ν + P * (2 * hashes + 6) : ℕ) : ℝ) / 2 ^ 256 := by
      unfold hashLoss
      rw [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [hreal, ENNReal.ofReal_add hc0' (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnum : ((6 * 2 ^ 128 + 2 * 2 ^ ν + P * (2 * hashes + 6) : ℕ) : ℝ≥0∞) =
        6 * 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) + (P : ℝ≥0∞) * (2 * hashes + 6) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum]
    simp only [div_eq_mul_inv]
    rw [hXX]
    calc ENNReal.ofReal (c : ℝ) + 6 * (2 ^ 128)⁻¹ +
          2 * ((2 ^ ν : ℕ) : ℝ≥0∞) * ((2 ^ 128)⁻¹ * (2 ^ 128)⁻¹) +
          (P : ℝ≥0∞) * ((2 * hashes + 6) * ((2 ^ 128)⁻¹ * (2 ^ 128)⁻¹))
        = ENNReal.ofReal (c : ℝ) + (6 * ((2 : ℝ≥0∞) ^ 128 * (2 ^ 128)⁻¹) * (2 ^ 128)⁻¹ +
            2 * ((2 ^ ν : ℕ) : ℝ≥0∞) * ((2 ^ 128)⁻¹ * (2 ^ 128)⁻¹) +
            (P : ℝ≥0∞) * (2 * hashes + 6) * ((2 ^ 128)⁻¹ * (2 ^ 128)⁻¹)) := by
          rw [hX]
          ring
      _ = ENNReal.ofReal (c : ℝ) + (6 * 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) +
            (P : ℝ≥0∞) * (2 * hashes + 6)) * ((2 ^ 128)⁻¹ * (2 ^ 128)⁻¹) := by
          ring
  have hbits : ENNReal.ofReal ((hashLoss ν hashes c : ℚ) : ℝ) ≤ 1 / 2 ^ bits := by
    have hle : ((hashLoss ν hashes c : ℚ) : ℝ) ≤ ((1 / 2 ^ bits : ℚ) : ℝ) :=
      Rat.cast_le.mpr hloss
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hle
    refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc forgeryBound (2 ^ ν) qH hashes (ENNReal.ofReal (c : ℝ))
      = qH * (ENNReal.ofReal (c : ℝ) + 6 / 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          (P : ℝ≥0∞) * ((2 * hashes + 2 + 4 * qH) / 2 ^ 256) := rfl
    _ = qH * (ENNReal.ofReal (c : ℝ) + 6 / 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          (P : ℝ≥0∞) * (2 * hashes + 2 + 4 * qH) * (2 ^ 256)⁻¹ := by
        rw [div_eq_mul_inv ((2 : ℝ≥0∞) * hashes + 2 + 4 * qH), mul_assoc]
    _ ≤ qH * (ENNReal.ofReal (c : ℝ) + 6 / 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          qH * ((P : ℝ≥0∞) * (2 * hashes + 6)) * (2 ^ 256)⁻¹ := by
        gcongr
    _ = qH * (ENNReal.ofReal (c : ℝ) + 6 / 2 ^ 128 + 2 * ((2 ^ ν : ℕ) : ℝ≥0∞) / 2 ^ 256 +
          (P : ℝ≥0∞) * ((2 * hashes + 6) / 2 ^ 256)) := by
        rw [div_eq_mul_inv ((2 : ℝ≥0∞) * hashes + 6)]
        ring
    _ = qH * ENNReal.ofReal ((hashLoss ν hashes c : ℚ) : ℝ) := by rw [hlossE]
    _ ≤ qH * (1 / 2 ^ bits) := by gcongr
    _ = qH / 2 ^ bits := by rw [mul_one_div]

/-- **FORS: from a bound on the largest covered fraction to bits.** -/
theorem Fors.hasSecurityBits (hp : p.Valid) {k a : ℕ} (hv : Fors.Valid k a) {ν r bits : ℕ}
    {c : ℚ}
    (hc : coverMax (Fors.Covers (k := k) (a := a)) p.totalHeight p.keptHeight (2 ^ ν) r ≤
      ENNReal.ofReal (c : ℝ))
    (hb : GivesBits ν (p.hashes (3 * (k * 2 ^ a) + 1)) c bits) :
    HasSecurityBits (scheme p (fors k a)) adversaryWork (2 ^ ν) r bits :=
  fun q adversary hq hR hH =>
    (Fors.advantage_le_forgeryBound hp hv q r adversary hH hR hc).trans
      (forgeryBound_le_div hq hb)

/-- **The forest: from a bound on the largest covered fraction to bits.** -/
theorem Forest.hasSecurityBits (hp : p.Valid) {T : ℕ} (hv : Forest.Valid T) (hT : T ≠ 1)
    {ν r bits : ℕ} {c : ℚ}
    (hc : coverMax (Forest.Covers (T := T)) p.totalHeight p.keptHeight (2 ^ ν) r ≤
      ENNReal.ofReal (c : ℝ))
    (hb : GivesBits ν (p.hashes 59120) c bits) :
    HasSecurityBits (scheme p (forest T)) adversaryWork (2 ^ ν) r bits :=
  fun q adversary hq hR hH =>
    (Forest.advantage_le_forgeryBound hp hv hT q r adversary hH hR hc).trans
      (forgeryBound_le_div hq hb)

/-! ## From a certificate -/

/-- **FORS: a parameter set from its certificate.** -/
theorem Fors.hasSecurityBits_of_certificate (hp : p.Valid) {k a : ℕ} (hv : Fors.Valid k a)
    {table : List (List (ℕ × ℕ))} (htable : TableAbove (Cover.Fors.momentTable k a) table)
    {ν r bits : ℕ} {t : Tuning} {q : ℚ}
    (hc : Certificate table p.totalHeight p.keptHeight ν r t q)
    (hb : GivesBits ν (p.hashes (3 * (k * 2 ^ a) + 1)) q bits) :
    HasSecurityBits (scheme p (fors k a)) adversaryWork (2 ^ ν) r bits :=
  Fors.hasSecurityBits hp hv (Cover.Fors.coverMax_le htable hc) hb

/-- **The forest: a parameter set from its certificate.** -/
theorem Forest.hasSecurityBits_of_certificate (hp : p.Valid) {T : ℕ} (hv : Forest.Valid T)
    (hT : T ≠ 1) {table : List (List (ℕ × ℕ))}
    (htable : TableAbove (Cover.Forest.momentTable T) table) {ν r bits : ℕ} {t : Tuning} {q : ℚ}
    (hc : Certificate table p.totalHeight p.keptHeight ν r t q)
    (hb : GivesBits ν (p.hashes 59120) q bits) :
    HasSecurityBits (scheme p (forest T)) adversaryWork (2 ^ ν) r bits :=
  Forest.hasSecurityBits hp hv hT (Cover.Forest.coverMax_le htable hc) hb

end Sphincs.LeanSphincs
