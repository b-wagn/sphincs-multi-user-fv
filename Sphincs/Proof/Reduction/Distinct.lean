import Sphincs.Proof.Reduction.Layout
import Sphincs.Proof.Infrastructure.Product

/-!
# Users with the same seed, and users with the same parameter

In a uniform table, two given users have the same seed with probability `2^-256` and the same
parameter with probability `2^-128` (`Layout.average_param_eq`). Two users with the same
parameter are told apart by the values that their nodes hash: they also agree in a given half of
a label with probability `2^-256` only. So the tables that are not good, those in which two
users share a seed, or share a parameter and one of the `2 + |sep|` halves, have probability at
most `N (N - 1) / 2 · (2 + |sep|) / 2^256` (`Layout.average_not_good_le`).
-/

open ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Cover

/-- Two different coordinates of a uniform table agree, along a map of their values, with
probability one over the number of values. -/
theorem average_coord_eq {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type}
    [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)] [∀ c, DecidableEq (R c)] {c d : κ} (hcd : d ≠ c)
    (e : R d → R c) :
    average (fun T : ∀ c, R c => if T c = e (T d) then (1 : ℝ≥0∞) else 0) =
      1 / Fintype.card (R c) := by
  rw [← average_average_update_pi c fun T : ∀ c, R c => if T c = e (T d) then (1 : ℝ≥0∞) else 0,
    average_comm]
  have hpoint : ∀ T : ∀ c, R c,
      average (fun b : R c => if Function.update T c b c = e (Function.update T c b d) then
        (1 : ℝ≥0∞) else 0) = 1 / Fintype.card (R c) := by
    intro T
    simp only [Function.update_self, Function.update_of_ne hcd]
    rw [average_indicator, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton,
      Nat.cast_one]
  simp only [hpoint]
  exact average_const _

/-- Two pairs of different coordinates of a uniform table agree, along maps of their values,
with the product of the two probabilities. -/
theorem average_coord_eq_and {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type}
    [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)] [∀ c, DecidableEq (R c)] {c d c' d' : κ}
    (hcd : d ≠ c) (hcc' : c' ≠ c) (hcd' : d' ≠ c) (hc'd' : d' ≠ c') (e : R d → R c)
    (e' : R d' → R c') :
    average (fun T : ∀ c, R c => if T c = e (T d) ∧ T c' = e' (T d') then (1 : ℝ≥0∞) else 0) =
      1 / Fintype.card (R c) * (1 / Fintype.card (R c')) := by
  rw [← average_average_update_pi c
    fun T : ∀ c, R c => if T c = e (T d) ∧ T c' = e' (T d') then (1 : ℝ≥0∞) else 0, average_comm]
  have hpoint : ∀ T : ∀ c, R c,
      average (fun b : R c => if Function.update T c b c = e (Function.update T c b d) ∧
          Function.update T c b c' = e' (Function.update T c b d') then (1 : ℝ≥0∞) else 0) =
        1 / Fintype.card (R c) * (if T c' = e' (T d') then 1 else 0) := by
    intro T
    simp only [Function.update_self, Function.update_of_ne hcd, Function.update_of_ne hcc',
      Function.update_of_ne hcd']
    by_cases h : T c' = e' (T d')
    · simp only [h, and_true, if_true, mul_one]
      rw [average_indicator, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton,
        Nat.cast_one]
    · simp only [h, and_false, if_false, mul_zero]
      exact average_const 0
  simp only [hpoint]
  rw [average_const_mul, average_coord_eq hc'd' e']

/-- A function on `Fin N` that is not injective takes the same value at some `u < v`. -/
theorem exists_lt_of_not_injective {N : ℕ} {β : Type} {f : Fin N → β}
    (h : ¬Function.Injective f) : ∃ u v : Fin N, u < v ∧ f u = f v := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨u, v, huv, hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨u, v, hlt, huv⟩
  · exact ⟨v, u, hgt, huv.symm⟩

/-- The pairs `u < v` of `Fin N`, counted with a weight. -/
theorem sum_lt_const (N : ℕ) (w : ℝ≥0∞) :
    ∑ v : Fin N, ∑ u : Fin N, (if u < v then w else 0) = (N * (N - 1) / 2 : ℕ) * w := by
  have hinner : ∀ v : Fin N, ∑ u : Fin N, (if u < v then w else 0) = (v.val : ℝ≥0∞) * w := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show (Finset.univ.filter fun u : Fin N => u < v) = Finset.Iio v from by
      ext u
      simp, Fin.card_Iio]
  simp only [hinner]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) N,
    Finset.sum_range_id]

namespace Layout

variable (L : Layout) (N : ℕ)

/-- Two users have the same seed with probability `2^-256`. -/
theorem average_seed_eq {u v : Fin N} (huv : u ≠ v) :
    average (fun T : L.Table N => if seed T u = seed T v then (1 : ℝ≥0∞) else 0) =
      1 / 2 ^ 256 := by
  have h := average_coord_eq (R := L.Val N) (c := seedC u) (d := seedC v)
    (fun h => huv (Sum.inl.inj h).symm) (fun s : Seed => s)
  rw [show (Fintype.card (L.Val N (seedC u)) : ℝ≥0∞) = 2 ^ 256 from by
    rw [show Fintype.card (L.Val N (seedC u)) = Fintype.card (BitVec 256) from rfl,
      Fintype.card_bitVec]
    norm_num] at h
  exact h

theorem card_half (b : L.Node N) (h : Fin 2) :
    (Fintype.card (L.Val N (halfC b h)) : ℝ≥0∞) = 2 ^ 128 := by
  rw [show Fintype.card (L.Val N (halfC b h)) = Fintype.card (BitVec 128) from rfl,
    Fintype.card_bitVec]
  norm_num

/-- **Two users have the same parameter with probability `2^-128`.** -/
theorem average_param_eq {u v : Fin N} (huv : u ≠ v) :
    average (fun T : L.Table N => if param T u = param T v then (1 : ℝ≥0∞) else 0) =
      1 / 2 ^ 128 := by
  have h := average_coord_eq (R := L.Val N) (c := halfC (paramNode u) 0)
    (d := halfC (paramNode v) 0)
    (fun h => huv (congrArg Prod.fst (congrArg Prod.fst (Sum.inr.inj h))).symm)
    (fun s : Digest => s)
  rw [card_half] at h
  exact h

/-- **Two users have the same parameter and the same half of another label** with probability
`2^-256`. -/
theorem average_param_half_eq {u v : Fin N} (huv : u ≠ v) (k : Fin 2 ⊕ L.Idx ⊕ Message)
    (h : Fin 2) (hk : k ≠ .inl 0) :
    average (fun T : L.Table N =>
        if param T u = param T v ∧ halfOf T (u, k) h = halfOf T (v, k) h then (1 : ℝ≥0∞)
        else 0) = 1 / 2 ^ 256 := by
  have hne : ∀ {a b : Fin N} {k k' : Fin 2 ⊕ L.Idx ⊕ Message} {h h' : Fin 2},
      (halfC (N := N) (a, k) h = halfC (b, k') h') → a = b ∧ k = k' := fun e =>
    ⟨congrArg Prod.fst (congrArg Prod.fst (Sum.inr.inj e)),
      congrArg Prod.snd (congrArg Prod.fst (Sum.inr.inj e))⟩
  have key := average_coord_eq_and (R := L.Val N) (c := halfC (paramNode u) 0)
    (d := halfC (paramNode v) 0) (c' := halfC (u, k) h) (d' := halfC (v, k) h)
    (fun e => huv (hne e).1.symm) (fun e => hk (hne e).2) (fun e => huv (hne e).1.symm)
    (fun e => huv (hne e).1.symm) (fun s : Digest => s) (fun s : Digest => s)
  rw [card_half, card_half] at key
  refine key.trans ?_
  simp only [one_div]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← pow_add]

/-- A sum over a finite set, on average. -/
theorem average_finset_sum {ι : Type} (s : Finset ι) (g : ι → L.Table N → ℝ≥0∞) :
    average (fun T => ∑ i ∈ s, g i T) = ∑ i ∈ s, average (g i) := by
  simp only [average, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

/-- What makes two users of a table bad: the same seed, or the same parameter and the same
half of the key of the randomizers or of `sep`. -/
def Clash (T : L.Table N) (u v : Fin N) : Prop :=
  seed T u = seed T v ∨ param T u = param T v ∧
    (halfOf T (prfNode u) 0 = halfOf T (prfNode v) 0 ∨
      ∃ c ∈ L.sep, halfOf T (twNode u c.1) c.2 = halfOf T (twNode v c.1) c.2)

variable {L N} in
theorem Clash.symm {T : L.Table N} {u v : Fin N} (h : L.Clash N T u v) : L.Clash N T v u := by
  rcases h with h | ⟨hP, h | ⟨c, hc, h⟩⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hP.symm, Or.inl h.symm⟩
  · exact Or.inr ⟨hP.symm, Or.inr ⟨c, hc, h.symm⟩⟩

variable {L N} in
/-- A table that is not good has two users that clash. -/
theorem exists_clash {T : L.Table N} (hT : ¬L.Good N T) :
    ∃ u v : Fin N, u < v ∧ L.Clash N T u v := by
  by_cases hs : Function.Injective (seed T)
  · have h2 : ¬∀ u v : Fin N, u ≠ v → param T u = param T v →
        halfOf T (prfNode u) 0 ≠ halfOf T (prfNode v) 0 ∧
          ∀ c ∈ L.sep, halfOf T (twNode u c.1) c.2 ≠ halfOf T (twNode v c.1) c.2 :=
      fun h => hT ⟨hs, h⟩
    simp only [not_forall] at h2
    obtain ⟨u, v, huv, hP, h⟩ := h2
    have hclash : L.Clash N T u v := by
      refine Or.inr ⟨hP, ?_⟩
      by_cases hprf : halfOf T (prfNode u) 0 = halfOf T (prfNode v) 0
      · exact Or.inl hprf
      · refine Or.inr ?_
        by_contra hex
        exact h ⟨hprf, fun c hc heq => hex ⟨c, hc, heq⟩⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, hlt, hclash⟩
    · exact ⟨v, u, hgt, hclash.symm⟩
  · obtain ⟨u, v, huv, h⟩ := exists_lt_of_not_injective hs
    exact ⟨u, v, huv, Or.inl h⟩

open Classical in
/-- **A uniform table is not good with probability at most
`N (N - 1) / 2 · (2 + |sep|) / 2^256`.** -/
theorem average_not_good_le :
    average (fun T : L.Table N => if L.Good N T then (0 : ℝ≥0∞) else 1) ≤
      (N * (N - 1) / 2 : ℕ) * ((2 + L.sep.card) / 2 ^ 256) := by
  obtain ⟨w, hw⟩ : ∃ w : Fin N → Fin N → L.Table N → ℝ≥0∞, w = fun u v T =>
      (if seed T u = seed T v then (1 : ℝ≥0∞) else 0) +
        (if param T u = param T v ∧ halfOf T (prfNode u) 0 = halfOf T (prfNode v) 0 then 1
          else 0) +
        ∑ c ∈ L.sep, if param T u = param T v ∧
          halfOf T (twNode u c.1) c.2 = halfOf T (twNode v c.1) c.2 then 1 else 0 := ⟨_, rfl⟩
  have hpoint : ∀ T : L.Table N, (if L.Good N T then (0 : ℝ≥0∞) else 1) ≤
      ∑ v : Fin N, ∑ u : Fin N, (if u < v then w u v T else 0) := by
    intro T
    by_cases hT : L.Good N T
    · rw [if_pos hT]
      exact zero_le
    · rw [if_neg hT]
      obtain ⟨u, v, huv, h⟩ := exists_clash hT
      refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin N => ∑ u : Fin N,
        (if u < v then w u v T else 0)) (fun _ _ => zero_le) (Finset.mem_univ v))
      refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin N =>
        (if u < v then w u v T else 0)) (fun _ _ => zero_le) (Finset.mem_univ u))
      rw [if_pos huv, hw]
      dsimp only
      rcases h with h | ⟨hP, h | ⟨c, hc, h⟩⟩
      · exact le_trans (le_of_eq (if_pos h).symm) (le_trans le_self_add le_self_add)
      · exact le_trans (le_of_eq (if_pos (⟨hP, h⟩ : param T u = param T v ∧
          halfOf T (prfNode u) 0 = halfOf T (prfNode v) 0)).symm)
          (le_trans le_add_self le_self_add)
      · refine le_trans ?_ le_add_self
        refine le_trans ?_ (Finset.single_le_sum (f := fun c : L.Idx × Fin 2 =>
          if param T u = param T v ∧
            halfOf T (twNode u c.1) c.2 = halfOf T (twNode v c.1) c.2 then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) hc)
        exact le_of_eq (if_pos ⟨hP, h⟩).symm
  have hw_avg : ∀ u v : Fin N, u < v →
      average (w u v) = (2 + L.sep.card) / 2 ^ 256 := by
    intro u v huv
    have hne : u ≠ v := ne_of_lt huv
    rw [hw]
    rw [average_add, average_add, average_seed_eq L N hne,
      show average (fun T : L.Table N => if param T u = param T v ∧
        halfOf T (prfNode u) 0 = halfOf T (prfNode v) 0 then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ 256
        from average_param_half_eq L N hne (.inl 1) 0 (by simp),
      average_finset_sum]
    rw [Finset.sum_congr rfl fun c _ =>
      average_param_half_eq L N hne (.inr (.inl c.1)) c.2 (by simp)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, ← ENNReal.add_div, ← ENNReal.add_div]
    norm_num
  refine (average_mono hpoint).trans (le_of_eq ?_)
  have hsum : ∀ (ι : Type) [Fintype ι] (g : ι → L.Table N → ℝ≥0∞),
      average (fun T => ∑ i, g i T) = ∑ i, average (g i) := fun ι _ g =>
    average_finset_sum L N Finset.univ g
  rw [hsum]
  simp only [hsum]
  rw [← sum_lt_const N ((2 + (L.sep.card : ℝ≥0∞)) / 2 ^ 256)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : u < v
  · simp only [if_pos huv]
    exact hw_avg u v huv
  · simp only [if_neg huv]
    exact average_const 0

end Layout

end Sphincs.LeanSphincs
