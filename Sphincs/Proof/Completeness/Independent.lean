import Sphincs.Proof.Infrastructure.Product

/-!
# Events of a uniform table

The answers of a uniform table at different points are independent: the probability that a
property holds at each of `n` different points is the `n`-th power of the probability that it
holds at one (`average_ind_forall`). Probabilities are averages of indicators (`ind`).
-/

open scoped ENNReal

namespace Sphincs.Cover

/-- 1 where `q` holds, 0 elsewhere. -/
noncomputable def ind (q : Prop) : ℝ≥0∞ := open Classical in if q then 1 else 0

theorem ind_eq_ite (q : Prop) [Decidable q] : ind q = if q then 1 else 0 := by
  unfold ind
  split_ifs <;> rfl

theorem ind_of {q : Prop} (h : q) : ind q = 1 := by
  classical
  rw [ind_eq_ite, if_pos h]

theorem ind_of_not {q : Prop} (h : ¬q) : ind q = 0 := by
  classical
  rw [ind_eq_ite, if_neg h]

theorem ind_le_one (q : Prop) : ind q ≤ 1 := by
  by_cases h : q
  · rw [ind_of h]
  · rw [ind_of_not h]
    exact zero_le_one

theorem ind_mono {q q' : Prop} (h : q → q') : ind q ≤ ind q' := by
  by_cases hq : q
  · rw [ind_of hq, ind_of (h hq)]
  · rw [ind_of_not hq]
    exact bot_le

theorem ind_and (q q' : Prop) : ind (q ∧ q') = ind q * ind q' := by
  by_cases hq : q <;> by_cases hq' : q' <;> simp [ind_of, ind_of_not, hq, hq']

theorem ind_not (q : Prop) : ind (¬q) = 1 - ind q := by
  by_cases hq : q <;> simp [ind_of, ind_of_not, hq]

theorem ind_or_le (q q' : Prop) : ind (q ∨ q') ≤ ind q + ind q' := by
  by_cases hq : q
  · rw [ind_of hq]
    exact (ind_le_one _).trans le_self_add
  · by_cases hq' : q'
    · rw [ind_of hq']
      exact (ind_le_one _).trans le_add_self
    · rw [ind_of_not (not_or.mpr ⟨hq, hq'⟩)]
      exact bot_le

/-- The union bound. -/
theorem ind_exists_le_sum {ι : Type} [Fintype ι] (q : ι → Prop) :
    ind (∃ i, q i) ≤ ∑ i, ind (q i) := by
  by_cases h : ∃ i, q i
  · obtain ⟨i, hi⟩ := h
    calc ind (∃ i, q i) ≤ 1 := ind_le_one _
      _ = ind (q i) := (ind_of hi).symm
      _ ≤ ∑ i, ind (q i) :=
        Finset.single_le_sum (f := fun i => ind (q i)) (fun _ _ => bot_le) (Finset.mem_univ i)
  · rw [ind_of_not h]
    exact bot_le

variable {α β : Type} [Fintype α] [Fintype β]

theorem average_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    average (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, average (f i) := by
  simp only [average, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

theorem average_mul_const (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    average (fun x => f x * c) = average f * c := by
  simp only [mul_comm _ c, average_const_mul]

/-- The probability that a property fails is one minus the probability that it holds. -/
theorem average_ind_not [Nonempty α] (q : α → Prop) :
    average (fun x => ind (¬q x)) = 1 - average fun x => ind (q x) := by
  have hle : average (fun x => ind (q x)) ≤ 1 := average_le_of_le fun x => ind_le_one _
  have hsum : average (fun x => ind (¬q x)) + average (fun x => ind (q x)) = 1 := by
    rw [← average_add]
    have hpt : ∀ x, ind (¬q x) + ind (q x) = 1 := fun x => by
      by_cases hq : q x <;> simp [ind_of, ind_of_not, hq]
    simp only [hpt]
    exact average_const 1
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hle) hsum

/-- **The answers of a uniform table at different points are independent.** The probability
that a property holds at each of `n` different points is the `n`-th power of the probability
that it holds at one. -/
theorem average_ind_forall [DecidableEq α] [Nonempty β] (B : β → Prop) :
    ∀ (n : ℕ) (a : ℕ → α), (∀ i < n, ∀ j < n, a i = a j → i = j) →
      average (fun g : α → β => ind (∀ j < n, B (g (a j)))) = (average fun b => ind (B b)) ^ n
  | 0, a, _ => by
    have hpt : ∀ g : α → β, ind (∀ j < 0, B (g (a j))) = 1 := fun g =>
      ind_of fun j hj => absurd hj (Nat.not_lt_zero j)
    simp only [hpt, pow_zero]
    exact average_const 1
  | n + 1, a, ha => by
    have ih := average_ind_forall B n a fun i hi j hj =>
      ha i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
    have hne : ∀ j < n, a j ≠ a n := fun j hj e => by
      have := ha j (Nat.lt_succ_of_lt hj) n (Nat.lt_succ_self n) e
      omega
    have hpt : ∀ (b : β) (g : α → β),
        ind (∀ j < n + 1, B (Function.update g (a n) b (a j))) =
          ind (B b) * ind (∀ j < n, B (g (a j))) := by
      intro b g
      rw [← ind_and]
      refine congrArg ind (propext ⟨fun h => ⟨?_, fun j hj => ?_⟩, fun h j hj => ?_⟩)
      · simpa using h n (Nat.lt_succ_self n)
      · simpa [Function.update_of_ne (hne j hj)] using h j (Nat.lt_succ_of_lt hj)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [Function.update_of_ne (hne j hj)]
          exact h.2 j hj
        · rw [Function.update_self]
          exact h.1
    rw [← average_average_update (a n)]
    simp only [hpt, average_const_mul]
    rw [average_mul_const, ih, pow_succ, mul_comm]

end Sphincs.Cover
