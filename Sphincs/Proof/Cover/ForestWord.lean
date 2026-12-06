import Sphincs.Proof.Cover.Grid
import Sphincs.Proof.Cover.Packed
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# The moments of what the forest covers on one WOTS key

On one WOTS key, a selected codeword is covered by the opened ones when on every chain one of
them has at least its deficit: the join of the opened codewords, chain by chain, lies above it.
The `q`-th moment of the covered fraction at `t` opened codewords is therefore
`slotCount t q / 256 ^ (t + q)`, where `slotCount t q` counts the `t` opened and `q` selected
table entries with all selected ones below the join of the opened ones:

  `slotCount t q = ∑ M, joins t M * below M ^ q`.

`below M ^ t` counts the `t` entries with a join below `M`, so `joins t` is its mixed difference.
`slotNumber` evaluates all of this on the `5^6` points `M` at once, for all `t` and `q` up to given
bounds: the counts come out as its digits.
-/

open Finset

namespace Sphincs.Cover.Forest

open LeanSphincs.Forest (lut)

/-- A codeword of the table is covered by opened ones on the same WOTS key: on every chain one of
them has at least its deficit. -/
def WordCovers (opened : List (Fin 256)) (selected : Fin 256) : Prop :=
  ∀ i, ∃ s ∈ opened, lut selected i ≤ lut s i

/-- The largest deficit on each chain among table entries. -/
def join {t : ℕ} (words : Fin t → Fin 256) : Fin 6 → Fin 5 :=
  fun i => univ.sup fun j => lut (words j) i

/-- The number of table entries below `M`. -/
def below (M : Fin 6 → Fin 5) : ℕ := (univ.filter fun w : Fin 256 => ∀ i, lut w i ≤ M i).card

/-- The number of `t` table entries with the join `M`. -/
def joins (t : ℕ) (M : Fin 6 → Fin 5) : ℕ :=
  (univ.filter fun words : Fin t → Fin 256 => join words = M).card

/-- The number of `t` opened and `q` selected table entries with all selected ones covered. -/
def slotCount (t q : ℕ) : ℕ := ∑ M, joins t M * below M ^ q

/-! ## The moments -/

theorem lut_ne_zero : ∀ w : Fin 256, ∃ i, lut w i ≠ 0 := by decide +kernel

theorem wordCovers_iff {t : ℕ} (words : Fin t → Fin 256) (w : Fin 256) :
    WordCovers (List.ofFn words) w ↔ ∀ i, lut w i ≤ join words i := by
  constructor
  · intro h i
    obtain ⟨s, hs, hle⟩ := h i
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    exact hle.trans (Finset.le_sup (f := fun j => lut (words j) i) (mem_univ j))
  · intro h i
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      obtain ⟨i₀, hi₀⟩ := lut_ne_zero w
      have hbot : lut w i₀ ≤ ⊥ := by
        have := h i₀
        simpa [join] using this
      exact absurd (le_bot_iff.mp hbot) hi₀
    · by_cases hzero : lut w i = ⊥
      · exact ⟨words ⟨0, ht⟩, List.mem_ofFn.mpr ⟨⟨0, ht⟩, rfl⟩, by rw [hzero]; exact bot_le⟩
      · obtain ⟨j, -, hj⟩ := (Finset.le_sup_iff (bot_lt_iff_ne_bot.mpr hzero)).mp (h i)
        exact ⟨words j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩

theorem instanceFraction_wordCovers {t : ℕ} (words : Fin t → Fin 256) :
    instanceFraction WordCovers (List.ofFn words) = (below (join words) : ℝ) / 256 := by
  unfold instanceFraction below
  rw [Fintype.card_fin]
  congr 2
  · congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact wordCovers_iff words w

theorem sum_below_join (t q : ℕ) :
    ∑ words : Fin t → Fin 256, below (join words) ^ q = slotCount t q := by
  unfold slotCount
  rw [← Finset.sum_fiberwise (s := univ) (g := join (t := t))
    (f := fun words => below (join words) ^ q)]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_congr rfl fun words hwords => by rw [(mem_filter.mp hwords).2], sum_const, smul_eq_mul]
  rfl

/-- **The moments of what `t` opened codewords cover on one WOTS key.** -/
theorem selectionMean_wordCovers (t q : ℕ) :
    selectionMean t (fun O => instanceFraction WordCovers O ^ q) * (256 : ℝ) ^ (t + q) =
      slotCount t q := by
  have hcard : (Fintype.card (Fin t → Fin 256) : ℝ) = 256 ^ t := by simp
  have hnat : (∑ words : Fin t → Fin 256, (below (join words) : ℝ) ^ q) = slotCount t q := by
    exact_mod_cast sum_below_join t q
  unfold selectionMean mean
  simp only [instanceFraction_wordCovers, div_pow]
  have ht : (256 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq : (256 : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hcard, ← Finset.sum_div, hnat, pow_add, div_div, mul_comm ((256 : ℝ) ^ t),
    div_mul_cancel₀ _ (mul_ne_zero hq ht)]

theorem slotCount_le (t q : ℕ) : slotCount t q ≤ 256 ^ (t + q) := by
  rw [← sum_below_join]
  have hle : ∀ words : Fin t → Fin 256, below (join words) ^ q ≤ 256 ^ q := fun words =>
    Nat.pow_le_pow_left ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 256)) q
  calc ∑ words : Fin t → Fin 256, below (join words) ^ q
      ≤ ∑ _words : Fin t → Fin 256, 256 ^ q := sum_le_sum fun words _ => hle words
    _ = 256 ^ (t + q) := by
        rw [sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, pow_add]

/-! ## Counting on the points `M` -/

/-- `below M ^ t` counts the `t` table entries with a join below `M`. -/
theorem below_pow (t : ℕ) (M : Fin 6 → Fin 5) : below M ^ t = Grid.zeta 6 (joins t) M := by
  have hpi : (univ.filter fun words : Fin t → Fin 256 => ∀ i, join words i ≤ M i) =
      Fintype.piFinset fun _ : Fin t => univ.filter fun w : Fin 256 => ∀ i, lut w i ≤ M i := by
    ext words
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, join, Finset.sup_le_iff,
      forall_true_left]
    exact forall_comm
  have hcard : below M ^ t =
      (univ.filter fun words : Fin t → Fin 256 => ∀ i, join words i ≤ M i).card := by
    rw [hpi, Fintype.card_piFinset]
    simp [below]
  rw [hcard, Finset.card_eq_sum_card_fiberwise (f := join (t := t)) (t := univ)
    fun _ _ => mem_univ _]
  unfold Grid.zeta joins
  refine sum_congr rfl fun M' _ => ?_
  by_cases hM : ∀ i, M' i ≤ M i
  · rw [if_pos hM, Finset.filter_filter]
    congr 1
    ext words
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hM
  · rw [if_neg hM, Finset.filter_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro words - ⟨hle, rfl⟩
    exact hM hle

/-- The table entries as points. -/
def wordPoints : List (Fin 6 → Fin 5) := (List.finRange 256).map lut

theorem sum_count_eq_countP {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (l : List α) :
    ∑ a, (if P a then l.count a else 0) = l.countP fun a => decide (P a) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hsplit : ∀ a, (if P a then (b :: l).count a else 0) =
        (if P a then l.count a else 0) + if a = b then (if P b then 1 else 0) else 0 := by
      intro a
      rw [List.count_cons]
      by_cases h1 : P a <;> by_cases h2 : a = b
      · subst h2
        simp [h1]
      · have h2' : ¬ b = a := fun h => h2 h.symm
        simp [h1, h2, h2']
      · subst h2
        simp [h1]
      · simp [h1, h2]
    simp only [hsplit, sum_add_distrib, ih, sum_ite_eq', mem_univ, if_true, List.countP_cons]
    by_cases hb : P b <;> simp [hb]

theorem countP_finRange (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    ((List.finRange n).countP fun i => decide (P i)) = (univ.filter P).card := by
  rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
  rfl

theorem zeta_count_wordPoints (M : Fin 6 → Fin 5) :
    Grid.zeta 6 (fun m => 0 + wordPoints.count m) M = below M := by
  unfold Grid.zeta
  simp only [zero_add]
  rw [sum_count_eq_countP (fun m : Fin 6 → Fin 5 => ∀ i, m i ≤ M i) wordPoints]
  unfold wordPoints below
  rw [List.countP_map, ← countP_finRange]
  rfl

/-! ## Evaluation -/

/-- `1 + x + … + x ^ n`, for `x ≠ 1`. -/
def geo (n x : ℕ) : ℕ := Nat.succ (Nat.mul x (Nat.div (Nat.sub (Nat.pow x n) 1) (Nat.sub x 1)))

theorem geo_eq (n : ℕ) {x : ℕ} (hx : x ≠ 1) : geo n x = ∑ i ∈ range (n + 1), x ^ i := by
  show x * ((x ^ n - 1) / (x - 1)) + 1 = _
  rw [sum_range_succ', pow_zero]
  congr 1
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0
    simp
  · have h2 : 2 ≤ x := by omega
    rw [← Nat.geomSum_eq h2, mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-- The table of `below`. -/
noncomputable def belowGrid : Grid 6 :=
  Grid.prefix 6 (Grid.count 6 (wordPoints.map Grid.coordinates) (Grid.zero 6))

/-- The counts `slotCount t q` for `t ≤ tmax` and `q ≤ P` as the digits of one number: digit `q`
in base `Z ^ (tmax + 1)` holds the counts for `q`, as digits in base `Z`. -/
noncomputable def slotNumber (tmax P Z : ℕ) : ℕ :=
  Grid.dot (fun e d => Nat.mul e (geo P (Nat.mul d (Nat.pow Z (Nat.succ tmax))))) 6
    (Grid.diff 6 (Grid.map (fun d => geo tmax (Nat.mul d Z)) 6 belowGrid)) belowGrid

theorem belowGrid_eq : belowGrid = Grid.of 6 below := by
  have hcount : Grid.count 6 (wordPoints.map Grid.coordinates) (Grid.zero 6) =
      Grid.of 6 fun m => 0 + wordPoints.count m :=
    (congrArg _ (Grid.zero_eq 6)).trans (Grid.count_of 6 wordPoints _)
  have hprefix : belowGrid = Grid.of 6 (Grid.zeta 6 fun m => 0 + wordPoints.count m) :=
    (congrArg (Grid.prefix 6) hcount).trans (Grid.prefix_of 6 _)
  exact hprefix.trans (congrArg (Grid.of 6) (funext zeta_count_wordPoints))

theorem slotNumber_eq (tmax P : ℕ) {Z : ℕ} (hZ : 2 ≤ Z) :
    slotNumber tmax P Z =
      pack (Z ^ (tmax + 1)) (P + 1) fun q => pack Z (tmax + 1) fun t => slotCount t q := by
  have hne : ∀ d Y : ℕ, 2 ≤ Y → d * Y ≠ 1 := by
    intro d Y hY h
    have := Nat.eq_one_of_mul_eq_one_left h
    omega
  have hY : 2 ≤ Z ^ (tmax + 1) :=
    hZ.trans (Nat.le_self_pow (Nat.succ_ne_zero tmax) Z)
  -- the powers of `below`, as sums over the points below
  have hmap : (fun M => geo tmax (Nat.mul (below M) Z)) =
      Grid.zeta 6 fun M' => pack Z (tmax + 1) fun t => joins t M' := by
    funext M
    show geo tmax (below M * Z) = _
    rw [geo_eq tmax (hne _ _ hZ)]
    simp only [mul_pow, below_pow]
    unfold Grid.zeta pack
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun M' _ => ?_
    by_cases hM : ∀ i, M' i ≤ M i
    · simp only [if_pos hM]
    · simp only [if_neg hM, zero_mul, sum_const_zero]
  unfold slotNumber
  rw [belowGrid_eq, Grid.map_of, hmap, Grid.diff_of_zeta, Grid.dot_of]
  show ∑ M, pack Z (tmax + 1) (fun t => joins t M) * geo P (below M * Z ^ (tmax + 1)) = _
  simp only [geo_eq P (hne _ _ hY), mul_pow]
  unfold pack slotCount
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  refine sum_congr rfl fun M _ => ?_
  ring

/-- **The digits of `slotNumber` are the counts.** -/
theorem digit_slotNumber {tmax P Z : ℕ} (hZ : 256 ^ (tmax + P) < Z) {t q : ℕ} (ht : t ≤ tmax)
    (hq : q ≤ P) :
    digit Z (digit (Z ^ (tmax + 1)) (slotNumber tmax P Z) q) t = slotCount t q := by
  have hZ2 : 2 ≤ Z := by
    have h1 : 1 ≤ 256 ^ (tmax + P) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hdigit : ∀ t' < tmax + 1, ∀ q' < P + 1, slotCount t' q' < Z := by
    intro t' ht' q' hq'
    exact lt_of_le_of_lt ((slotCount_le t' q').trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))) hZ
  rw [slotNumber_eq tmax P hZ2,
    digit_pack (fun q' hq' => pack_lt fun t' ht' => hdigit t' ht' q' hq') (Nat.lt_succ_of_le hq),
    digit_pack (fun t' ht' => hdigit t' ht' q (Nat.lt_succ_of_le hq)) (Nat.lt_succ_of_le ht)]

end Sphincs.Cover.Forest
