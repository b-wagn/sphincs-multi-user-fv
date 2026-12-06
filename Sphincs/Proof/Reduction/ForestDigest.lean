import Sphincs.Proof.Reduction.UniformBytes
import Sphincs.Proof.Reduction.ForestGuards

/-!
# The selection of the forest from a uniform digest

The marks that a digest selects are windows of the number of its bytes, read with the least
significant byte first: 8 bits for each codeword, 3 for each child and 4 for each super-child.
The windows are apart and fill the low `26 T` bits, so a number below `2 ^ (26 T)` is its marks,
uniform bytes give uniform marks, and the digest of the forest is balanced.
-/

open ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

instance (T : ℕ) : Fintype (forest T).Selection :=
  inferInstanceAs (Fintype (Fin T → Forest.Mark))

namespace Forest

/-! ## The number of uniform bytes, least significant byte first -/

theorem toIntLE_cons (u : UInt8) (x : Bytes) : toIntLE (u :: x) = u.toNat + 256 * toIntLE x := rfl

/-- **The number of uniform bytes is uniform**, also with the least significant byte first. -/
theorem avgBytes_toIntLE : ∀ (n : ℕ) (g : ℕ → ℝ≥0∞),
    avgBytes n (fun x => g (toIntLE x)) = avgFin (256 ^ n) g
  | 0, g => by
    rw [avgBytes_zero]
    exact (average_unique (α := Fin 1) fun t => g t.val).symm
  | n + 1, g => by
    have e1 : avgBytes (n + 1) (fun x => g (toIntLE x)) =
        avgBytes 1 fun x => avgBytes n fun y => g (toIntLE (x ++ y)) := by
      rw [Nat.add_comm n 1]
      exact avgBytes_add 1 n fun x => g (toIntLE x)
    have e2 : ∀ c : BitVec 8, (avgBytes n fun y => g (toIntLE ([UInt8.ofBitVec c] ++ y))) =
        avgFin (256 ^ n) fun t => g ((UInt8.ofBitVec c).toNat + 256 * t) := fun c =>
      avgBytes_toIntLE n fun t => g ((UInt8.ofBitVec c).toNat + 256 * t)
    have e3 : ∀ t : Fin (256 ^ n),
        (average fun c : BitVec 8 => g ((UInt8.ofBitVec c).toNat + 256 * t.val)) =
          average fun d : Fin 256 => g (d.val + 256 * t.val) := fun t =>
      average_byte fun d => g (d + 256 * t.val)
    rw [e1, avgBytes_one]
    simp only [e2]
    unfold avgFin
    rw [average_comm]
    simp only [e3]
    exact (avgFin_mul (256 ^ n) 256 g).symm

/-! ## The marks of a number -/

/-- The marks of a number: its windows. -/
def marksOf (T : ℕ) (bits : ℕ) : Fin T → Mark := fun c =>
  { superChild := ⟨bits / 2 ^ (22 * T + 4 * c.val) % 16, Nat.mod_lt _ (by decide)⟩
    child := fun j =>
      ⟨bits / 2 ^ (16 * T + 3 * (2 * c.val + j.val)) % 8, Nat.mod_lt _ (by decide)⟩
    word := fun j => ⟨bits / 2 ^ (8 * (2 * c.val + j.val)) % 256, Nat.mod_lt _ (by decide)⟩ }

theorem marks_eq_marksOf (T : ℕ) {x : Bytes} (hx : x.length = messageBytes T) :
    marks T x = marksOf T (toIntLE x) := by
  have h : marks T x = marksOf T (toIntLE (x.take (messageBytes T))) := rfl
  rw [h, List.take_of_length_le (le_of_eq hx)]

/-- A window below bit `a` does not see the bits from `a` on. -/
theorem window_mod {t a b w : ℕ} (h : b + w ≤ a) :
    t % 2 ^ a / 2 ^ b % 2 ^ w = t / 2 ^ b % 2 ^ w := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + (w + d) := ⟨a - b - w, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]

/-- The marks see the low `26 T` bits only. -/
theorem marksOf_mod (T bits : ℕ) : marksOf T (bits % 2 ^ (26 * T)) = marksOf T bits := by
  funext c
  have hc := c.isLt
  simp only [marksOf, Mark.mk.injEq]
  refine ⟨Fin.ext ?_, funext fun j => Fin.ext ?_, funext fun j => Fin.ext ?_⟩
  · exact window_mod (w := 4) (by omega)
  · have hj := j.isLt
    exact window_mod (w := 3) (by omega)
  · have hj := j.isLt
    exact window_mod (w := 8) (by omega)

/-- Numbers with the same window have the same bits in it. -/
theorem testBit_of_window {t t' b w : ℕ} (h : t / 2 ^ b % 2 ^ w = t' / 2 ^ b % 2 ^ w) {i : ℕ}
    (hb : b ≤ i) (hi : i < b + w) : t.testBit i = t'.testBit i := by
  have h1 := congrArg (fun m => m.testBit (i - b)) h
  have h2 : i - b < w := by omega
  have h3 : i - b + b = i := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, h2, h3, decide_true,
    Bool.true_and] using h1

/-- **A number below `2 ^ (26 T)` is its marks.** -/
theorem marksOf_injective (T : ℕ) {t t' : ℕ} (ht : t < 2 ^ (26 * T)) (ht' : t' < 2 ^ (26 * T))
    (h : marksOf T t = marksOf T t') : t = t' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hs : ∀ c : Fin T, t / 2 ^ (22 * T + 4 * c.val) % 2 ^ 4 =
      t' / 2 ^ (22 * T + 4 * c.val) % 2 ^ 4 := fun c =>
    congrArg (fun m : Fin T → Mark => (m c).superChild.val) h
  have hch : ∀ (c : Fin T) (j : Fin 2), t / 2 ^ (16 * T + 3 * (2 * c.val + j.val)) % 2 ^ 3 =
      t' / 2 ^ (16 * T + 3 * (2 * c.val + j.val)) % 2 ^ 3 := fun c j =>
    congrArg (fun m : Fin T → Mark => ((m c).child j).val) h
  have hw : ∀ (c : Fin T) (j : Fin 2), t / 2 ^ (8 * (2 * c.val + j.val)) % 2 ^ 8 =
      t' / 2 ^ (8 * (2 * c.val + j.val)) % 2 ^ 8 := fun c j =>
    congrArg (fun m : Fin T → Mark => ((m c).word j).val) h
  by_cases h1 : i < 16 * T
  · have hq : i / 8 / 2 < T := by omega
    have hr : i / 8 % 2 < 2 := Nat.mod_lt _ (by decide)
    have := hw ⟨i / 8 / 2, hq⟩ ⟨i / 8 % 2, hr⟩
    exact testBit_of_window this (by change 8 * (2 * (i / 8 / 2) + i / 8 % 2) ≤ i; omega)
      (by change i < 8 * (2 * (i / 8 / 2) + i / 8 % 2) + 8; omega)
  · by_cases h2 : i < 22 * T
    · have hq : (i - 16 * T) / 3 / 2 < T := by omega
      have hr : (i - 16 * T) / 3 % 2 < 2 := Nat.mod_lt _ (by decide)
      have := hch ⟨(i - 16 * T) / 3 / 2, hq⟩ ⟨(i - 16 * T) / 3 % 2, hr⟩
      exact testBit_of_window this
        (by change 16 * T + 3 * (2 * ((i - 16 * T) / 3 / 2) + (i - 16 * T) / 3 % 2) ≤ i; omega)
        (by change i < 16 * T + 3 * (2 * ((i - 16 * T) / 3 / 2) + (i - 16 * T) / 3 % 2) + 3; omega)
    · by_cases h3 : i < 26 * T
      · have hq : (i - 22 * T) / 4 < T := by omega
        have := hs ⟨(i - 22 * T) / 4, hq⟩
        exact testBit_of_window this (by change 22 * T + 4 * ((i - 22 * T) / 4) ≤ i; omega)
          (by change i < 22 * T + 4 * ((i - 22 * T) / 4) + 4; omega)
      · have hle : 2 ^ (26 * T) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht hle),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ht' hle)]

/-- A mark is a super-child, two children and two codewords. -/
def Mark.equiv : Mark ≃ Fin 16 × (Fin 2 → Fin 8) × (Fin 2 → Fin 256) where
  toFun m := (m.superChild, m.child, m.word)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_marks (T : ℕ) : Fintype.card (Fin T → Mark) = 2 ^ (26 * T) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Mark.equiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [pow_mul]
  norm_num

theorem marksOf_bijective (T : ℕ) :
    Function.Bijective fun t : Fin (2 ^ (26 * T)) => marksOf T t.val :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun t t' h => Fin.ext (marksOf_injective T t.isLt t'.isLt h),
      by rw [Fintype.card_fin, card_marks]⟩

/-- The marks of a uniform number below `2 ^ (26 T)` are uniform. -/
theorem avgFin_marksOf (T : ℕ) (f : (Fin T → Mark) → ℝ≥0∞) :
    avgFin (2 ^ (26 * T)) (fun t => f (marksOf T t)) = average f :=
  average_equiv (Equiv.ofBijective _ (marksOf_bijective T)) f

/-- **The selection of uniform bytes is uniform.** -/
theorem select_uniform (T : ℕ) (f : (forest T).Selection → ℝ≥0∞) :
    avgBytes (forest T).selectionBytes (fun x => f ((forest T).select x)) = average f := by
  have h26 : 26 * T ≤ 8 * messageBytes T := by
    unfold messageBytes
    omega
  have hpow : 256 ^ messageBytes T = 2 ^ (8 * messageBytes T - 26 * T) * 2 ^ (26 * T) := by
    rw [← pow_add, Nat.sub_add_cancel h26, pow_mul]
    norm_num
  calc avgBytes (messageBytes T) (fun x => f (marks T x))
      = avgBytes (messageBytes T) (fun x => f (marksOf T (toIntLE x % 2 ^ (26 * T)))) :=
        avgBytes_congr fun x hx => by rw [marksOf_mod, marks_eq_marksOf T hx]
    _ = avgFin (256 ^ messageBytes T) (fun t => f (marksOf T (t % 2 ^ (26 * T)))) :=
        avgBytes_toIntLE (messageBytes T) fun t => f (marksOf T (t % 2 ^ (26 * T)))
    _ = avgFin (2 ^ (26 * T)) (fun t => f (marksOf T t)) := by
        rw [hpow]
        exact avgFin_mul_mod (Nat.two_pow_pos _) fun t => f (marksOf T t)
    _ = average f := avgFin_marksOf T f

/-- **The digest of the forest is balanced.** -/
theorem balanced {p : Params} (hp : p.Valid) {T : ℕ} (hv : Valid T) :
    Balanced hp (forest T) := by
  have hT := hv.trees_pos
  have hT' := hv.trees_le
  have hidx : p.indexBytes ≤ 10 := by
    have h1 := hp.totalHeight_le
    have h2 := hp.bottomHeight_le
    unfold Params.indexBytes Params.treeIndexBytes Params.leafIndexBytes
    omega
  refine balanced_of_select hp ?_ ?_ (select_uniform T)
  · change 0 < (p.indexBytes + messageBytes T + 31) / 32
    unfold messageBytes
    omega
  · change (p.indexBytes + messageBytes T + 31) / 32 ≤ 2 ^ 32
    unfold messageBytes
    omega

end Forest

end Sphincs.LeanSphincs
