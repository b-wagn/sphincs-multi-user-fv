import Sphincs.Proof.Cover.Moments
import Mathlib.Data.Nat.Choose.Sum

/-!
# Few-time schemes built from smaller ones

Two ways to build a cover relation from a relation `covers` on selections `S`:

* `piCovers`: a selection holds one selection per coordinate and is covered coordinate by
  coordinate. The coordinates are independent, so a moment of the covered fraction is the product
  of the moments of the coordinates.
* `sumCovers`: a selection is an instance and a selection inside it, covered by what the
  signatures opened in that instance. The covered fraction is the mean over the instances.

With two instances the signatures split binomially and the two sides are independent. In terms of
`A t v ≥ ψ t v K^(t + v) / t!`, for `ψ t v` the `v`-th moment at `t` signatures and `K` the number
of selections, this is a product of polynomials: `conv2`. An instance type of `2^d` elements is
`d` such steps.
-/

open Finset

namespace Sphincs.Cover

/-- One selection per coordinate, covered coordinate by coordinate. -/
def piCovers {ι A : Type} (covers : List A → A → Prop) (opened : List (ι → A))
    (selected : ι → A) : Prop :=
  ∀ c, covers (opened.map fun o => o c) (selected c)

/-- An instance and a selection inside it, covered by what was opened in that instance. -/
def sumCovers {I S : Type} [DecidableEq I] (covers : List S → S → Prop)
    (opened : List (I × S)) (selected : I × S) : Prop :=
  covers (openedAt opened selected.1) selected.2

/-! ## Equivalent selections -/

section Equiv

variable {S S' : Type} [Fintype S] [Fintype S']

theorem instanceFraction_map (e : S ≃ S') {covers : List S → S → Prop}
    {covers' : List S' → S' → Prop} (h : ∀ O s, covers O s ↔ covers' (O.map e) (e s))
    (O : List S) : instanceFraction covers O = instanceFraction covers' (O.map e) := by
  classical
  rw [instanceFraction_eq_mean, instanceFraction_eq_mean,
    ← mean_equiv e (fun s' => if covers' (O.map e) s' then (1 : ℝ) else 0)]
  exact congrArg mean (funext fun s => if_congr (h O s) rfl rfl)

theorem selectionMean_map (e : S ≃ S') (ℓ : ℕ) (φ : List S' → ℝ) :
    selectionMean ℓ (fun O : List S => φ (O.map e)) = selectionMean ℓ φ := by
  unfold selectionMean
  rw [← mean_equiv (Equiv.piCongrRight fun _ : Fin ℓ => e)
    (fun selections => φ (List.ofFn selections))]
  refine congrArg mean (funext fun x => ?_)
  simp only [List.map_ofFn]
  rfl

/-- The moments do not change along an equivalence of the selections. -/
theorem selectionMean_instanceFraction_pow_congr (e : S ≃ S') {covers : List S → S → Prop}
    {covers' : List S' → S' → Prop} (h : ∀ O s, covers O s ↔ covers' (O.map e) (e s))
    (ℓ p : ℕ) :
    selectionMean ℓ (fun O => instanceFraction covers O ^ p) =
      selectionMean ℓ (fun O => instanceFraction covers' O ^ p) := by
  rw [← selectionMean_map e ℓ (fun O => instanceFraction covers' O ^ p)]
  simp only [instanceFraction_map e h]

end Equiv

/-! ## Independent coordinates -/

section Pi

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem instanceFraction_piCovers (covers : List A → A → Prop) (opened : List (ι → A)) :
    instanceFraction (piCovers covers) opened =
      ∏ c, instanceFraction covers (opened.map fun o => o c) := by
  classical
  simp only [instanceFraction_eq_mean]
  rw [← mean_prod_pi (fun c (a : A) => if covers (opened.map fun o => o c) a then (1 : ℝ) else 0)]
  refine congrArg mean (funext fun s => ?_)
  by_cases h : piCovers covers opened s
  · rw [if_pos h, Finset.prod_eq_one fun c _ => if_pos (h c)]
  · rw [if_neg h]
    obtain ⟨c, hc⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)).symm

/-- The mean of a product over independent coordinates. -/
theorem selectionMean_prod_map (ℓ : ℕ) (F : List A → ℝ) :
    selectionMean ℓ (fun O : List (ι → A) => ∏ c, F (O.map fun o => o c)) =
      selectionMean ℓ F ^ Fintype.card ι := by
  unfold selectionMean
  rw [← mean_equiv (Equiv.piComm fun (_ : ι) (_ : Fin ℓ) => A)]
  have h : ∀ y : ι → Fin ℓ → A,
      (∏ c, F ((List.ofFn ((Equiv.piComm fun (_ : ι) (_ : Fin ℓ) => A) y)).map fun o => o c)) =
        ∏ c, F (List.ofFn (y c)) := by
    intro y
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [List.map_ofFn]
    rfl
  simp only [h]
  rw [mean_prod_pi (fun _ (x : Fin ℓ → A) => F (List.ofFn x)), Finset.prod_const,
    Finset.card_univ]

/-- **Independent coordinates**: a moment is the moment of one coordinate, to the power of the
number of coordinates. -/
theorem selectionMean_instanceFraction_piCovers_pow (covers : List A → A → Prop) (ℓ p : ℕ) :
    selectionMean ℓ (fun O => instanceFraction (piCovers (ι := ι) covers) O ^ p) =
      selectionMean ℓ (fun O => instanceFraction covers O ^ p) ^ Fintype.card ι := by
  simp only [instanceFraction_piCovers, ← Finset.prod_pow]
  exact selectionMean_prod_map ℓ fun O => instanceFraction covers O ^ p

end Pi

/-! ## Instances -/

section Sum

variable {S : Type} [Fintype S]

theorem instanceFraction_sumCovers {I : Type} [Fintype I] [DecidableEq I]
    (covers : List S → S → Prop) (opened : List (I × S)) :
    instanceFraction (sumCovers covers) opened =
      mean fun i => instanceFraction covers (openedAt opened i) := by
  classical
  simp only [instanceFraction_eq_mean]
  rw [mean_prod]
  rfl

/-- **Two instances**: the signatures split binomially, and the two sides are independent. -/
theorem mean_mul_openedAt_bool [Nonempty S] (n : ℕ) (F G : List S → ℝ) :
    (mean fun digests : Fin n → Bool × S =>
        F (openedAt (List.ofFn digests) true) * G (openedAt (List.ofFn digests) false)) * 2 ^ n =
      ∑ ij ∈ antidiagonal n,
        (n.choose ij.1 : ℝ) * (selectionMean ij.1 F * selectionMean ij.2 G) := by
  induction n generalizing F G with
  | zero => simp [selectionMean_zero, mean_const, openedAt]
  | succ n ih =>
    have hopen : ∀ (digest : Bool × S) (rest : Fin n → Bool × S) (i : Bool),
        openedAt (List.ofFn (Fin.cons digest rest : Fin (n + 1) → Bool × S)) i =
          if digest.1 = i then digest.2 :: openedAt (List.ofFn rest) i
          else openedAt (List.ofFn rest) i := by
      intro digest rest i
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, openedAt_cons]
    rw [mean_fin_succ, mean_prod]
    simp only [hopen]
    have hbool : ∀ f : Bool → ℝ, mean f = (f true + f false) / 2 := by
      intro f
      simp [mean]
    rw [hbool]
    simp only [if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
    have htrue : (mean fun s : S => mean fun rest : Fin n → Bool × S =>
          F (s :: openedAt (List.ofFn rest) true) * G (openedAt (List.ofFn rest) false)) * 2 ^ n =
        ∑ ij ∈ antidiagonal n,
          (n.choose ij.1 : ℝ) * (selectionMean (ij.1 + 1) F * selectionMean ij.2 G) := by
      have ih' : ∀ s : S, (mean fun rest : Fin n → Bool × S =>
            F (s :: openedAt (List.ofFn rest) true) * G (openedAt (List.ofFn rest) false)) * 2 ^ n =
          ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
            (selectionMean ij.1 (fun L => F (s :: L)) * selectionMean ij.2 G) :=
        fun s => ih (fun L => F (s :: L)) G
      rw [← mean_mul_const]
      simp only [ih']
      rw [mean_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [mean_const_mul, mean_mul_const, ← selectionMean_succ]
    have hfalse : (mean fun s : S => mean fun rest : Fin n → Bool × S =>
          F (openedAt (List.ofFn rest) true) * G (s :: openedAt (List.ofFn rest) false)) * 2 ^ n =
        ∑ ij ∈ antidiagonal n,
          (n.choose ij.1 : ℝ) * (selectionMean ij.1 F * selectionMean (ij.2 + 1) G) := by
      have ih' : ∀ s : S, (mean fun rest : Fin n → Bool × S =>
            F (openedAt (List.ofFn rest) true) * G (s :: openedAt (List.ofFn rest) false)) * 2 ^ n =
          ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
            (selectionMean ij.1 F * selectionMean ij.2 (fun L => G (s :: L))) :=
        fun s => ih F (fun L => G (s :: L))
      rw [← mean_mul_const]
      simp only [ih']
      rw [mean_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [mean_const_mul, mean_const_mul, ← selectionMean_succ]
    have hsplit := Finset.sum_antidiagonal_choose_succ_mul (R := ℝ)
      (fun i j => selectionMean i F * selectionMean j G) n
    rw [hsplit, ← hfalse]
    have hsymm : ∑ ij ∈ antidiagonal n,
          (n.choose ij.2 : ℝ) * (selectionMean (ij.1 + 1) F * selectionMean ij.2 G) =
        ∑ ij ∈ antidiagonal n,
          (n.choose ij.1 : ℝ) * (selectionMean (ij.1 + 1) F * selectionMean ij.2 G) :=
      Finset.sum_congr rfl fun ij hij => by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]
    rw [hsymm, ← htrue]
    ring

/-! ## Bounds on the moments -/

/-- `A t v · t! / K^(t + v)` bounds the `v`-th moment of the covered fraction at `t` signatures. -/
def MomentBound (covers : List S → S → Prop) (A : ℕ → ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ t v, selectionMean t (fun O => instanceFraction covers O ^ v) * (K : ℝ) ^ (t + v) ≤
    (A t v : ℝ) * t.factorial

/-- The product of a table with itself: `∑_v C(p, v) ∑_{t + s = n} A t v · A s (p - v)`. -/
def conv2 (A : ℕ → ℕ → ℕ) (n p : ℕ) : ℕ :=
  ∑ vw ∈ antidiagonal p, p.choose vw.1 * ∑ ts ∈ antidiagonal n, A ts.1 vw.1 * A ts.2 vw.2

theorem MomentBound.congr {S' : Type} [Fintype S'] (e : S ≃ S') {covers : List S → S → Prop}
    {covers' : List S' → S' → Prop} (h : ∀ O s, covers O s ↔ covers' (O.map e) (e s))
    {A : ℕ → ℕ → ℕ} {K : ℕ} (hb : MomentBound covers' A K) : MomentBound covers A K := by
  intro t v
  rw [selectionMean_instanceFraction_pow_congr e h]
  exact hb t v

/-- **Two instances**: the table of the moments is multiplied with itself. -/
theorem MomentBound.bool [Nonempty S] {covers : List S → S → Prop} {A : ℕ → ℕ → ℕ} {K : ℕ}
    (h : MomentBound covers A K) :
    MomentBound (sumCovers (I := Bool) covers) (conv2 A) (2 * K) := by
  intro n p
  have hψ0 : ∀ t v, 0 ≤ selectionMean t (fun O => instanceFraction covers O ^ v) :=
    fun t v => mean_nonneg fun _ => pow_nonneg (instanceFraction_nonneg _ _) _
  have hexp : ∀ O : List (Bool × S), instanceFraction (sumCovers covers) O ^ p * 2 ^ p =
      ∑ vw ∈ antidiagonal p, (p.choose vw.1 : ℝ) *
        (instanceFraction covers (openedAt O true) ^ vw.1 *
          instanceFraction covers (openedAt O false) ^ vw.2) := by
    intro O
    have hfrac : instanceFraction (sumCovers covers) O =
        (instanceFraction covers (openedAt O true) +
          instanceFraction covers (openedAt O false)) / 2 := by
      rw [instanceFraction_sumCovers]
      simp [mean]
    rw [hfrac, div_pow, div_mul_cancel₀ _ (by positivity), (Commute.all _ _).add_pow']
    simp only [nsmul_eq_mul]
  have hmean : selectionMean n (fun O => instanceFraction (sumCovers (I := Bool) covers) O ^ p) *
        2 ^ p * 2 ^ n =
      ∑ vw ∈ antidiagonal p, (p.choose vw.1 : ℝ) * ∑ ts ∈ antidiagonal n, (n.choose ts.1 : ℝ) *
        (selectionMean ts.1 (fun O => instanceFraction covers O ^ vw.1) *
          selectionMean ts.2 (fun O => instanceFraction covers O ^ vw.2)) := by
    rw [show selectionMean n (fun O => instanceFraction (sumCovers (I := Bool) covers) O ^ p) =
      mean (fun digests : Fin n → Bool × S =>
        instanceFraction (sumCovers covers) (List.ofFn digests) ^ p) from rfl, ← mean_mul_const]
    simp only [hexp]
    rw [mean_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun vw _ => ?_
    rw [mean_const_mul, mul_assoc,
      mean_mul_openedAt_bool n (fun L => instanceFraction covers L ^ vw.1)
        (fun L => instanceFraction covers L ^ vw.2)]
  have hpow : (((2 * K : ℕ) : ℝ)) ^ (n + p) = 2 ^ p * 2 ^ n * (K : ℝ) ^ (n + p) := by
    push_cast
    rw [mul_pow, pow_add]
    ring
  calc selectionMean n (fun O => instanceFraction (sumCovers (I := Bool) covers) O ^ p) *
        ((2 * K : ℕ) : ℝ) ^ (n + p)
      = (selectionMean n (fun O => instanceFraction (sumCovers (I := Bool) covers) O ^ p) *
          2 ^ p * 2 ^ n) * (K : ℝ) ^ (n + p) := by
        rw [hpow]
        ring
    _ = ∑ vw ∈ antidiagonal p, (p.choose vw.1 : ℝ) * ∑ ts ∈ antidiagonal n, (n.choose ts.1 : ℝ) *
          ((selectionMean ts.1 (fun O => instanceFraction covers O ^ vw.1) *
              (K : ℝ) ^ (ts.1 + vw.1)) *
            (selectionMean ts.2 (fun O => instanceFraction covers O ^ vw.2) *
              (K : ℝ) ^ (ts.2 + vw.2))) := by
        rw [hmean, Finset.sum_mul]
        refine Finset.sum_congr rfl fun vw hvw => ?_
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg _ (Finset.sum_congr rfl fun ts hts => ?_)
        have hn : ts.1 + ts.2 = n := mem_antidiagonal.mp hts
        have hp : vw.1 + vw.2 = p := mem_antidiagonal.mp hvw
        have hK : (K : ℝ) ^ (n + p) = (K : ℝ) ^ (ts.1 + vw.1) * (K : ℝ) ^ (ts.2 + vw.2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hK]
        ring
    _ ≤ ∑ vw ∈ antidiagonal p, (p.choose vw.1 : ℝ) * ∑ ts ∈ antidiagonal n, (n.choose ts.1 : ℝ) *
          (((A ts.1 vw.1 : ℝ) * ts.1.factorial) * ((A ts.2 vw.2 : ℝ) * ts.2.factorial)) :=
        Finset.sum_le_sum fun vw _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ts _ => mul_le_mul_of_nonneg_left
            (mul_le_mul (h _ _) (h _ _) (mul_nonneg (hψ0 _ _) (by positivity)) (by positivity))
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (conv2 A n p : ℝ) * n.factorial := by
        unfold conv2
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun vw _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg _ (Finset.sum_congr rfl fun ts hts => ?_)
        have hn : ts.2 + ts.1 = n := by
          rw [add_comm]
          exact mem_antidiagonal.mp hts
        have hfact := Nat.add_choose_mul_factorial_mul_factorial ts.2 ts.1
        rw [hn] at hfact
        have hfact' : ((n.choose ts.1 : ℕ) : ℝ) * ts.2.factorial * ts.1.factorial =
            n.factorial := by exact_mod_cast hfact
        rw [← hfact']
        ring

/-- **Two coordinates**: the bounds are squared. -/
theorem MomentBound.pair {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 2)
    {covers : List S → S → Prop} {A : ℕ → ℕ → ℕ} {K : ℕ} (h : MomentBound covers A K) :
    MomentBound (piCovers (ι := ι) covers) (fun t v => A t v ^ 2 * t.factorial) (K ^ 2) := by
  intro t v
  rw [selectionMean_instanceFraction_piCovers_pow, hι]
  have h0 : 0 ≤ selectionMean t (fun O => instanceFraction covers O ^ v) * (K : ℝ) ^ (t + v) :=
    mul_nonneg (mean_nonneg fun _ => pow_nonneg (instanceFraction_nonneg _ _) _) (by positivity)
  have hsq := pow_le_pow_left₀ h0 (h t v) 2
  calc selectionMean t (fun O => instanceFraction covers O ^ v) ^ 2 * ((K ^ 2 : ℕ) : ℝ) ^ (t + v)
      = (selectionMean t (fun O => instanceFraction covers O ^ v) * (K : ℝ) ^ (t + v)) ^ 2 := by
        push_cast
        ring
    _ ≤ ((A t v : ℝ) * t.factorial) ^ 2 := hsq
    _ = ((A t v ^ 2 * t.factorial : ℕ) : ℝ) * t.factorial := by
        push_cast
        ring

/-! ## Instance types -/

omit [Fintype S] in
theorem openedAt_openedAt {J : Type} [DecidableEq J] (O : List ((Bool × J) × S)) (b : Bool)
    (j : J) :
    openedAt (openedAt (O.map (Equiv.prodAssoc Bool J S)) b) j = openedAt O (b, j) := by
  induction O with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨⟨b', j'⟩, s'⟩ := x
    simp only [List.map_cons, Equiv.prodAssoc_apply, openedAt_cons]
    by_cases hb : b' = b <;> by_cases hj : j' = j <;> simp [hb, hj, openedAt_cons, ih]

omit [Fintype S] in
theorem openedAt_map_prodMap {I I' : Type} [DecidableEq I] [DecidableEq I'] (e : I ≃ I')
    (O : List (I × S)) (i : I) :
    openedAt (O.map (Prod.map e (Equiv.refl S))) (e i) = openedAt O i := by
  induction O with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, Prod.map, Equiv.refl_apply, openedAt_cons, e.apply_eq_iff_eq, ih]

omit [Fintype S] in
theorem openedAt_unit (O : List (Unit × S)) (u : Unit) : openedAt O u = O.map Prod.snd := by
  induction O with
  | nil => rfl
  | cons x L ih => simp [openedAt_cons, ih]

/-- **`2^d` instances**: the table of the moments is multiplied with itself `d` times. -/
theorem MomentBound.instances [Nonempty S] {covers : List S → S → Prop} {A : ℕ → ℕ → ℕ} {K : ℕ}
    (h : MomentBound covers A K) (d : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = 2 ^ d) :
    MomentBound (sumCovers (I := I) covers) (conv2^[d] A) (2 ^ d * K) := by
  induction d generalizing I with
  | zero =>
    have e : I ≃ Unit := Fintype.equivOfCardEq (by simp [hI])
    have hunit : MomentBound (sumCovers (I := Unit) covers) A K :=
      MomentBound.congr (Equiv.punitProd S) (fun O s => by
        simp only [sumCovers, openedAt_unit]
        rfl) h
    have hI' : MomentBound (sumCovers (I := I) covers) A K :=
      MomentBound.congr (e.prodCongr (Equiv.refl S)) (fun O s => by
        simp only [sumCovers, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
          openedAt_map_prodMap]) hunit
    simpa using hI'
  | succ d ih =>
    have : Nonempty (Fin (2 ^ d)) := ⟨⟨0, by positivity⟩⟩
    have e : I ≃ Bool × Fin (2 ^ d) := Fintype.equivOfCardEq (by simp [hI, pow_succ, mul_comm])
    have hstep := (ih (I := Fin (2 ^ d)) (by simp)).bool
    have hprod : MomentBound (sumCovers (I := Bool × Fin (2 ^ d)) covers)
        (conv2 (conv2^[d] A)) (2 * (2 ^ d * K)) :=
      MomentBound.congr (Equiv.prodAssoc Bool (Fin (2 ^ d)) S) (fun O s => by
        simp only [sumCovers, Equiv.prodAssoc_apply, openedAt_openedAt]) hstep
    have hI' : MomentBound (sumCovers (I := I) covers) (conv2 (conv2^[d] A)) (2 * (2 ^ d * K)) :=
      MomentBound.congr (e.prodCongr (Equiv.refl S)) (fun O s => by
        simp only [sumCovers, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
          openedAt_map_prodMap]) hprod
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ d) 2, mul_assoc]
    exact hI'

end Sum

end Sphincs.Cover
