import Sphincs.Proof.Cover.Compose
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.ModEq

/-!
# Tables as the digits of large numbers

The kernel multiplies large numbers fast, and evaluates everything else slowly. A column
`t ↦ A t v` of a table is therefore kept as one number, `pack X n fun t => A t v`, whose digits
in base `X` are the entries. The product of two such numbers modulo `X ^ n` holds the products
`∑_{t + s = m} a t * b s`, which is all that `conv2` needs: `doubleCols` evaluates it on the
columns.

The digits must stay below `X`. A table with `A t v ≤ B ^ (t + v)` keeps this form under `conv2`,
with `2 * B` for `B`.
-/

open Finset

namespace Sphincs.Cover

/-- The numbers `f 0, …, f (n - 1)` as the digits of one number in base `X`. -/
def pack (X n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * X ^ i

/-- Digit `i` of `c` in base `X`. -/
def digit (X c i : ℕ) : ℕ := c / X ^ i % X

theorem pack_succ (X n : ℕ) (f : ℕ → ℕ) : pack X (n + 1) f = pack X n f + f n * X ^ n := by
  simp [pack, sum_range_succ]

theorem pack_succ' (X n : ℕ) (f : ℕ → ℕ) :
    pack X (n + 1) f = f 0 + X * pack X n fun i => f (i + 1) := by
  unfold pack
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pack_add (X n : ℕ) (f g : ℕ → ℕ) :
    pack X n (fun i => f i + g i) = pack X n f + pack X n g := by
  simp [pack, add_mul, sum_add_distrib]

theorem pack_const_mul (X n a : ℕ) (f : ℕ → ℕ) :
    pack X n (fun i => a * f i) = a * pack X n f := by
  simp [pack, mul_sum, mul_assoc]

theorem pack_sum {ι : Type} (s : Finset ι) (X n : ℕ) (f : ι → ℕ → ℕ) :
    pack X n (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, pack X n (f j) := by
  unfold pack
  simp only [sum_mul]
  exact sum_comm

theorem pack_congr {X n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pack X n f = pack X n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem pack_lt {X n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < X) : pack X n f < X ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ]
    have h1 := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h2 : f n + 1 ≤ X := hf n (Nat.lt_succ_self n)
    calc pack X n f + f n * X ^ n < X ^ n + f n * X ^ n := by omega
      _ = (f n + 1) * X ^ n := by ring
      _ ≤ X * X ^ n := Nat.mul_le_mul_right _ h2
      _ = X ^ (n + 1) := by ring

/-- **The digits of a packed table are its entries.** -/
theorem digit_pack {X n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < X) {i : ℕ} (hi : i < n) :
    digit X (pack X n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 : f 0 < X := hf 0 (Nat.succ_pos n)
    have hX : 0 < X := Nat.zero_lt_of_lt h0
    rw [pack_succ']
    cases i with
    | zero =>
      unfold digit
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h0
    | succ i =>
      have hrec := ih (f := fun j => f (j + 1)) (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
        (Nat.lt_of_succ_lt_succ hi)
      unfold digit at hrec ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hX,
        Nat.div_eq_of_lt h0, zero_add]
      exact hrec

/-! ## Products -/

/-- The product of two columns: `∑_{t + s = m} a t * b s`. -/
def conv (a b : ℕ → ℕ) (m : ℕ) : ℕ := ∑ ts ∈ antidiagonal m, a ts.1 * b ts.2

theorem conv_zero (a b : ℕ → ℕ) : conv a b 0 = a 0 * b 0 := by simp [conv]

theorem conv_succ (a b : ℕ → ℕ) (m : ℕ) :
    conv a b (m + 1) = a 0 * b (m + 1) + conv (fun i => a (i + 1)) b m := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_succ]

/-- **The product of two packed columns** holds the products of the columns, modulo `X ^ n`. -/
theorem pack_mul_pack_modEq (X : ℕ) (a b : ℕ → ℕ) (n : ℕ) :
    pack X n a * pack X n b ≡ pack X n (conv a b) [MOD X ^ n] := by
  induction n generalizing a with
  | zero => simp [Nat.modEq_one]
  | succ n ih =>
    have hconv : pack X (n + 1) (conv a b) =
        a 0 * pack X (n + 1) b + X * pack X n (conv (fun i => a (i + 1)) b) := by
      rw [pack_succ' X n (conv a b), pack_succ' X n b]
      simp only [conv_zero, conv_succ]
      rw [pack_add, pack_const_mul]
      ring
    rw [hconv, pack_succ' X n a, add_mul]
    refine Nat.ModEq.add_left _ ?_
    rw [pack_succ X n b, mul_add, pow_succ']
    have h1 : X * (pack X n (fun i => a (i + 1)) * pack X n b) ≡
        X * pack X n (conv (fun i => a (i + 1)) b) [MOD X * X ^ n] := (ih _).mul_left' X
    have h2 : X * pack X n (fun i => a (i + 1)) * (b n * X ^ n) ≡ 0 [MOD X * X ^ n] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨pack X n (fun i => a (i + 1)) * b n, by ring⟩
    have h3 := h1.add h2
    rw [add_zero, ← mul_assoc] at h3
    exact h3

/-- Column `p` of `conv2 A` by products of the columns of `A`. -/
theorem conv2_eq_sum_conv (A : ℕ → ℕ → ℕ) (m p : ℕ) :
    conv2 A m p = ∑ v ∈ range (p + 1),
      p.choose v * conv (fun t => A t v) (fun t => A t (p - v)) m := by
  unfold conv2 conv
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun v w => p.choose v * ∑ ts ∈ antidiagonal m, A ts.1 v * A ts.2 w) p

/-- **One step on packed columns**: column `p` of `conv2 A` from the columns of `A`. -/
theorem sum_pack_mul_pack_mod {X n : ℕ} {A : ℕ → ℕ → ℕ} {p : ℕ}
    (h : ∀ t < n, conv2 A t p < X) :
    (∑ v ∈ range (p + 1), p.choose v *
        (pack X n (fun t => A t v) * pack X n fun t => A t (p - v))) % X ^ n =
      pack X n fun t => conv2 A t p := by
  have hsum : (∑ v ∈ range (p + 1), p.choose v *
        (pack X n (fun t => A t v) * pack X n fun t => A t (p - v))) ≡
      ∑ v ∈ range (p + 1), p.choose v *
        pack X n (conv (fun t => A t v) fun t => A t (p - v)) [MOD X ^ n] :=
    Finset.sum_hom_rel (r := fun x y => x ≡ y [MOD X ^ n]) (Nat.ModEq.refl 0)
      fun v _ _ hbc => ((pack_mul_pack_modEq X _ _ n).mul_left _).add hbc
  have hpack : (pack X n fun t => conv2 A t p) = ∑ v ∈ range (p + 1), p.choose v *
      pack X n (conv (fun t => A t v) fun t => A t (p - v)) := by
    simp only [conv2_eq_sum_conv]
    rw [pack_sum]
    exact sum_congr rfl fun v _ => pack_const_mul X n _ _
  rw [hpack]
  rw [← hpack, hsum, hpack, ← hpack]
  exact Nat.mod_eq_of_lt (pack_lt h)

/-! ## Columns as lists -/

/-- The columns `v ≤ P` of the table `A`, each packed with `n` digits in base `X`. -/
def columns (X n P : ℕ) (A : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (P + 1)).map fun v => pack X n fun t => A t v

/-- The columns of `conv2 A` from the columns of `A`. -/
def doubleCols (X n : ℕ) (cols : List ℕ) : List ℕ :=
  (List.range cols.length).map fun p =>
    (∑ v ∈ range (p + 1), p.choose v * (cols.getD v 0 * cols.getD (p - v) 0)) % X ^ n

/-- The columns of `fun t v => A t v ^ 2 * t !` from the columns of `A`. -/
def squareCols (X n : ℕ) (cols : List ℕ) : List ℕ :=
  cols.map fun c => pack X n fun t => digit X c t ^ 2 * t.factorial

theorem getD_columns (X n : ℕ) {P : ℕ} (A : ℕ → ℕ → ℕ) {v : ℕ} (hv : v ≤ P) :
    (columns X n P A).getD v 0 = pack X n fun t => A t v := by
  have hlt : v < P + 1 := Nat.lt_succ_of_le hv
  simp [columns, List.getD_eq_getElem?_getD, hlt]

theorem doubleCols_columns {X n P : ℕ} {A : ℕ → ℕ → ℕ}
    (h : ∀ t < n, ∀ p ≤ P, conv2 A t p < X) :
    doubleCols X n (columns X n P A) = columns X n P (conv2 A) := by
  unfold doubleCols
  rw [show (columns X n P A).length = P + 1 by simp [columns]]
  refine List.map_congr_left fun p hp => ?_
  have hpP : p ≤ P := Nat.le_of_lt_succ (List.mem_range.mp hp)
  rw [← sum_pack_mul_pack_mod fun t ht => h t ht p hpP]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have hvp : v ≤ p := Nat.le_of_lt_succ (mem_range.mp hv)
  rw [getD_columns X n A (hvp.trans hpP), getD_columns X n A ((Nat.sub_le p v).trans hpP)]

theorem squareCols_columns {X n P : ℕ} {A : ℕ → ℕ → ℕ} (h : ∀ t < n, ∀ v ≤ P, A t v < X) :
    squareCols X n (columns X n P A) = columns X n P fun t v => A t v ^ 2 * t.factorial := by
  unfold squareCols columns
  rw [List.map_map]
  refine List.map_congr_left fun v hv => ?_
  have hvP : v ≤ P := Nat.le_of_lt_succ (List.mem_range.mp hv)
  exact pack_congr fun t ht => by
    show digit X (pack X n fun t => A t v) t ^ 2 * t.factorial = A t v ^ 2 * t.factorial
    rw [digit_pack (fun i hi => h i hi v hvP) ht]

/-! ## The size of the entries -/

theorem conv2_le {A : ℕ → ℕ → ℕ} {B n p : ℕ} (h : ∀ t ≤ n, ∀ v ≤ p, A t v ≤ B ^ (t + v)) :
    conv2 A n p ≤ (2 * B) ^ (n + p) := by
  have hinner : ∀ vw ∈ antidiagonal p, ∑ ts ∈ antidiagonal n, A ts.1 vw.1 * A ts.2 vw.2 ≤
      (n + 1) * B ^ (n + p) := by
    intro vw hvw
    have hp : vw.1 + vw.2 = p := mem_antidiagonal.mp hvw
    have hterm : ∀ ts ∈ antidiagonal n, A ts.1 vw.1 * A ts.2 vw.2 ≤ B ^ (n + p) := by
      intro ts hts
      have hn : ts.1 + ts.2 = n := mem_antidiagonal.mp hts
      have hexp : B ^ (n + p) = B ^ (ts.1 + vw.1) * B ^ (ts.2 + vw.2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp]
      exact Nat.mul_le_mul (h _ (by omega) _ (by omega)) (h _ (by omega) _ (by omega))
    calc ∑ ts ∈ antidiagonal n, A ts.1 vw.1 * A ts.2 vw.2
        ≤ ∑ _ts ∈ antidiagonal n, B ^ (n + p) := sum_le_sum hterm
      _ = (n + 1) * B ^ (n + p) := by rw [sum_const, Finset.Nat.card_antidiagonal, smul_eq_mul]
  have hchoose : ∑ vw ∈ antidiagonal p, p.choose vw.1 = 2 ^ p := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => p.choose i) p]
    exact Nat.sum_range_choose p
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  calc conv2 A n p
      ≤ ∑ vw ∈ antidiagonal p, p.choose vw.1 * ((n + 1) * B ^ (n + p)) :=
        sum_le_sum fun vw hvw => Nat.mul_le_mul_left _ (hinner vw hvw)
    _ = 2 ^ p * ((n + 1) * B ^ (n + p)) := by rw [← sum_mul, hchoose]
    _ ≤ 2 ^ p * (2 ^ n * B ^ (n + p)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
    _ = (2 * B) ^ (n + p) := by
        rw [mul_pow, pow_add 2 n p]
        ring

theorem iterate_conv2_le {A : ℕ → ℕ → ℕ} {B n P : ℕ}
    (h : ∀ t < n, ∀ v ≤ P, A t v ≤ B ^ (t + v)) (d : ℕ) :
    ∀ t < n, ∀ v ≤ P, conv2^[d] A t v ≤ (2 ^ d * B) ^ (t + v) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    intro t ht v hv
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ d) 2, mul_assoc]
    exact conv2_le fun t' ht' v' hv' => ih t' (by omega) v' (by omega)

/-- **`d` steps on packed columns.** -/
theorem iterate_doubleCols_columns {X n P : ℕ} {A : ℕ → ℕ → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hA : ∀ t < n, ∀ v ≤ P, A t v ≤ B ^ (t + v)) (d : ℕ) (hX : (2 ^ d * B) ^ (n + P) ≤ X) :
    (doubleCols X n)^[d] (columns X n P A) = columns X n P (conv2^[d] A) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hmono : (2 ^ d * B) ^ (n + P) ≤ (2 ^ (d + 1) * B) ^ (n + P) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_succ d))) _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (hmono.trans hX)]
    refine doubleCols_columns fun t ht p hp => ?_
    have hle := iterate_conv2_le hA (d + 1) t ht p hp
    rw [Function.iterate_succ_apply'] at hle
    have hbase : 1 < 2 ^ (d + 1) * B :=
      lt_of_lt_of_le (Nat.one_lt_two_pow (Nat.succ_ne_zero d)) (Nat.le_mul_of_pos_right _ hB)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.pow_lt_pow_right hbase (by omega)) hX)

theorem sq_mul_factorial_le {A : ℕ → ℕ → ℕ} {B n P : ℕ}
    (hA : ∀ t < n, ∀ v ≤ P, A t v ≤ B ^ (t + v)) :
    ∀ t < n, ∀ v ≤ P, A t v ^ 2 * t.factorial ≤ (B ^ 2 * n) ^ (t + v) := by
  intro t ht v hv
  have h1 : A t v ^ 2 ≤ (B ^ 2) ^ (t + v) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (hA t ht v hv) 2
  have h2 : t.factorial ≤ n ^ (t + v) :=
    (Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left ht.le t).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right t v)))
  rw [mul_pow]
  exact Nat.mul_le_mul h1 h2

end Sphincs.Cover
