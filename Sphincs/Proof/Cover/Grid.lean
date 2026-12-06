import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Tables on `{0, …, 4}^k`

A function on `{0, …, 4}^k` is tabulated as a nested list, so that the kernel can evaluate sums
over all `5^k` points in one pass. `prefix` sums a table over the points below each point, and
`diff` undoes it.

The kernel evaluates these functions on `5^6` points. They are written with the recursors of
lists and numbers and with `Nat.add` and `Nat.sub`: this costs the kernel a tenth of the steps
of the same functions by pattern matching, and it is why they are `noncomputable`.
-/

namespace Sphincs.Cover

/-- Tables of numbers on `{0, …, 4}^k`: nested lists of depth `k`. -/
def Grid : ℕ → Type
  | 0 => ℕ
  | k + 1 => List (Grid k)

namespace Grid

/-! ## Lists, by their recursor -/

section Lists

variable {α β γ : Type}

/-- `List.map`. -/
noncomputable def mapR (f : α → β) (l : List α) : List β :=
  List.rec [] (fun a _ ih => f a :: ih) l

/-- `List.zipWith`. -/
noncomputable def zipR (f : α → β → γ) (l₁ : List α) : List β → List γ :=
  List.rec (fun _ => []) (fun a _ ih l₂ => List.rec [] (fun b bs _ => f a b :: ih bs) l₂) l₁

/-- `List.sum`. -/
noncomputable def sumR (l : List ℕ) : ℕ :=
  List.rec 0 (fun a _ ih => Nat.add a ih) l

/-- The running sums `[acc + y₁, acc + y₁ + y₂, …]`. -/
noncomputable def scanR (add : α → α → α) (l : List α) : α → List α :=
  List.rec (fun _ => []) (fun y _ ih acc => add acc y :: ih (add acc y)) l

/-- The differences of neighbours `[y₁ - prev, y₂ - y₁, …]`. -/
noncomputable def adjR (sub : α → α → α) (l : List α) : α → List α :=
  List.rec (fun _ => []) (fun y _ ih prev => sub y prev :: ih y) l

/-- The running sums `[y₀, y₀ + y₁, …]`. -/
noncomputable def sumsR (add : α → α → α) (l : List α) : List α :=
  List.rec [] (fun y ys _ => y :: scanR add ys y) l

/-- The differences of neighbours `[y₀, y₁ - y₀, y₂ - y₁, …]`. -/
noncomputable def diffsR (sub : α → α → α) (l : List α) : List α :=
  List.rec [] (fun y ys _ => y :: adjR sub ys y) l

/-- `f` applied to entry `n`. -/
noncomputable def modifyR (f : α → α) (l : List α) : ℕ → List α :=
  List.rec (fun _ => []) (fun a as ih n => Nat.rec (f a :: as) (fun n _ => a :: ih n) n) l

@[simp] theorem mapR_nil (f : α → β) : mapR f [] = [] := rfl
@[simp] theorem mapR_cons (f : α → β) (a : α) (l : List α) :
    mapR f (a :: l) = f a :: mapR f l := rfl
@[simp] theorem zipR_nil (f : α → β → γ) (l : List β) : zipR f [] l = [] := rfl
@[simp] theorem zipR_cons_cons (f : α → β → γ) (a : α) (l₁ : List α) (b : β) (l₂ : List β) :
    zipR f (a :: l₁) (b :: l₂) = f a b :: zipR f l₁ l₂ := rfl
@[simp] theorem sumR_nil : sumR [] = 0 := rfl
@[simp] theorem sumR_cons (a : ℕ) (l : List ℕ) : sumR (a :: l) = a + sumR l := rfl
@[simp] theorem scanR_nil (add : α → α → α) (acc : α) : scanR add [] acc = [] := rfl
@[simp] theorem scanR_cons (add : α → α → α) (y : α) (l : List α) (acc : α) :
    scanR add (y :: l) acc = add acc y :: scanR add l (add acc y) := rfl
@[simp] theorem adjR_nil (sub : α → α → α) (prev : α) : adjR sub [] prev = [] := rfl
@[simp] theorem adjR_cons (sub : α → α → α) (y : α) (l : List α) (prev : α) :
    adjR sub (y :: l) prev = sub y prev :: adjR sub l y := rfl
@[simp] theorem sumsR_cons (add : α → α → α) (y : α) (l : List α) :
    sumsR add (y :: l) = y :: scanR add l y := rfl
@[simp] theorem diffsR_cons (sub : α → α → α) (y : α) (l : List α) :
    diffsR sub (y :: l) = y :: adjR sub l y := rfl

theorem modifyR_five (f : α → α) (a₀ a₁ a₂ a₃ a₄ : α) (c : Fin 5) :
    modifyR f [a₀, a₁, a₂, a₃, a₄] c.val =
      [if c = 0 then f a₀ else a₀, if c = 1 then f a₁ else a₁, if c = 2 then f a₂ else a₂,
        if c = 3 then f a₃ else a₃, if c = 4 then f a₄ else a₄] := by
  fin_cases c <;> rfl

end Lists

/-! ## Tables -/

/-- A function applied at every point. -/
noncomputable def map (φ : ℕ → ℕ) (k : ℕ) : Grid k → Grid k :=
  Nat.rec (motive := fun k => Grid k → Grid k) φ (fun _ ih => mapR ih) k

/-- Two tables combined point by point. -/
noncomputable def zipWith (op : ℕ → ℕ → ℕ) (k : ℕ) : Grid k → Grid k → Grid k :=
  Nat.rec (motive := fun k => Grid k → Grid k → Grid k) op (fun _ ih => zipR ih) k

/-- The sum over all points of two tables combined point by point. -/
noncomputable def dot (op : ℕ → ℕ → ℕ) (k : ℕ) : Grid k → Grid k → ℕ :=
  Nat.rec (motive := fun k => Grid k → Grid k → ℕ) op (fun _ ih a b => sumR (zipR ih a b)) k

/-- The table of zeros. -/
noncomputable def zero (k : ℕ) : Grid k :=
  Nat.rec (motive := fun k => Grid k) (0 : ℕ) (fun _ ih => [ih, ih, ih, ih, ih]) k

/-- One more at the point with the coordinates `w`. -/
noncomputable def incr (k : ℕ) : List ℕ → Grid k → Grid k :=
  Nat.rec (motive := fun k => List ℕ → Grid k → Grid k) (fun _ (a : ℕ) => Nat.succ a)
    (fun _ ih w g => List.rec g (fun c w' _ => modifyR (ih w') g c) w) k

/-- One more at every point of a list, a point being the list of its coordinates. -/
noncomputable def count (k : ℕ) (points : List (List ℕ)) : Grid k → Grid k :=
  List.rec (fun g => g) (fun w _ ih g => ih (incr k w g)) points

/-- The sums over the points below each point. -/
noncomputable def «prefix» (k : ℕ) : Grid k → Grid k :=
  Nat.rec (motive := fun k => Grid k → Grid k) (fun a => a)
    (fun k ih a => sumsR (zipWith Nat.add k) (mapR ih a)) k

/-- The mixed difference in all `k` coordinates. -/
noncomputable def diff (k : ℕ) : Grid k → Grid k :=
  Nat.rec (motive := fun k => Grid k → Grid k) (fun a => a)
    (fun k ih a => diffsR (zipWith Nat.sub k) (mapR ih a)) k

/-! ## The table of a function -/

/-- The point `(j, m)`. -/
abbrev cons {k : ℕ} (j : Fin 5) (m : Fin k → Fin 5) : Fin (k + 1) → Fin 5 := Fin.cons j m

/-- The table of a function. -/
def of : (k : ℕ) → ((Fin k → Fin 5) → ℕ) → Grid k
  | 0, f => f Fin.elim0
  | k + 1, f => [of k fun m => f (cons 0 m), of k fun m => f (cons 1 m),
      of k fun m => f (cons 2 m), of k fun m => f (cons 3 m), of k fun m => f (cons 4 m)]

theorem sum_cons {k : ℕ} (F : (Fin (k + 1) → Fin 5) → ℕ) :
    ∑ M, F M = ∑ j : Fin 5, ∑ m : Fin k → Fin 5, F (cons j m) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 5) _ _ fun _ => rfl).symm

theorem map_of (φ : ℕ → ℕ) (k : ℕ) (f : (Fin k → Fin 5) → ℕ) :
    map φ k (of k f) = of k fun m => φ (f m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mapR (map φ k) (of (k + 1) f) = _
    simp only [of, mapR_cons, mapR_nil, ih]

theorem zipWith_of (op : ℕ → ℕ → ℕ) (k : ℕ) (f g : (Fin k → Fin 5) → ℕ) :
    zipWith op k (of k f) (of k g) = of k fun m => op (f m) (g m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show zipR (zipWith op k) (of (k + 1) f) (of (k + 1) g) = _
    simp only [of, zipR_cons_cons, zipR_nil, ih]

theorem dot_of (op : ℕ → ℕ → ℕ) (k : ℕ) (f g : (Fin k → Fin 5) → ℕ) :
    dot op k (of k f) (of k g) = ∑ m, op (f m) (g m) := by
  induction k with
  | zero =>
    show op (f Fin.elim0) (g Fin.elim0) = _
    rw [Fintype.sum_eq_single Fin.elim0 fun m hm => absurd (Subsingleton.elim m _) hm]
  | succ k ih =>
    show sumR (zipR (dot op k) (of (k + 1) f) (of (k + 1) g)) = _
    simp only [of, zipR_cons_cons, zipR_nil, sumR_cons, sumR_nil, ih]
    rw [sum_cons, Fin.sum_univ_five]
    omega

theorem zero_eq (k : ℕ) : zero k = of k fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show [zero k, zero k, zero k, zero k, zero k] = _
    simp only [of, ih]

/-! ## Counting -/

/-- The coordinates of a point. -/
def coordinates {k : ℕ} (p : Fin k → Fin 5) : List ℕ := List.ofFn fun i => (p i).val

theorem cons_eq_iff {k : ℕ} (j : Fin 5) (m : Fin k → Fin 5) (p : Fin (k + 1) → Fin 5) :
    cons j m = p ↔ j = p 0 ∧ m = Fin.tail p := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Fin.cons_self_tail p

theorem incr_of (k : ℕ) (p : Fin k → Fin 5) (f : (Fin k → Fin 5) → ℕ) :
    incr k (coordinates p) (of k f) = of k fun m => f m + if m = p then 1 else 0 := by
  induction k with
  | zero =>
    show Nat.succ (f Fin.elim0) = f Fin.elim0 + if Fin.elim0 = p then 1 else 0
    rw [if_pos (Subsingleton.elim _ _)]
  | succ k ih =>
    have hcoord : coordinates p = (p 0).val :: coordinates (Fin.tail p) := by
      unfold coordinates
      rw [List.ofFn_succ]
      rfl
    have hrow : ∀ j : Fin 5,
        (if p 0 = j then incr k (coordinates (Fin.tail p)) (of k fun m => f (cons j m))
          else of k fun m => f (cons j m)) =
        of k fun m => f (cons j m) + if cons j m = p then 1 else 0 := by
      intro j
      by_cases hj : p 0 = j
      · rw [if_pos hj, ih]
        congr 1
        funext m
        simp [cons_eq_iff, hj]
      · rw [if_neg hj]
        congr 1
        funext m
        have hne : ¬ cons j m = p := fun h => hj ((cons_eq_iff j m p).mp h).1.symm
        rw [if_neg hne, add_zero]
    rw [hcoord]
    show modifyR (incr k (coordinates (Fin.tail p))) (of (k + 1) f) (p 0).val = _
    simp only [of]
    rw [modifyR_five]
    simp only [hrow]

theorem count_of (k : ℕ) (points : List (Fin k → Fin 5)) (f : (Fin k → Fin 5) → ℕ) :
    count k (points.map coordinates) (of k f) = of k fun m => f m + points.count m := by
  induction points generalizing f with
  | nil => simp [count]
  | cons p points ih =>
    show count k (points.map coordinates) (incr k (coordinates p) (of k f)) = _
    rw [incr_of, ih]
    congr 1
    funext m
    rw [List.count_cons]
    by_cases h : m = p
    · subst h
      simp
      omega
    · have h' : ¬ p = m := fun hp => h hp.symm
      simp [h, h']

/-! ## Sums over the points below -/

/-- The sum of `f` over the points below `m`. -/
def zeta (k : ℕ) (f : (Fin k → Fin 5) → ℕ) (m : Fin k → Fin 5) : ℕ :=
  ∑ m', if ∀ i, m' i ≤ m i then f m' else 0

theorem zeta_add (k : ℕ) (f g : (Fin k → Fin 5) → ℕ) (m : Fin k → Fin 5) :
    zeta k (fun m' => f m' + g m') m = zeta k f m + zeta k g m := by
  unfold zeta
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m' _ => by split_ifs <;> simp

theorem zeta_cons {k : ℕ} (f : (Fin (k + 1) → Fin 5) → ℕ) (j : Fin 5) (m : Fin k → Fin 5) :
    zeta (k + 1) f (cons j m) =
      zeta k (fun m' => ∑ j' : Fin 5, if j' ≤ j then f (cons j' m') else 0) m := by
  unfold zeta
  rw [sum_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  by_cases hm : ∀ i, m' i ≤ m i
  · rw [if_pos hm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp [Fin.forall_fin_succ, cons, hm]
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [Fin.forall_fin_succ, cons, hm]

theorem prefix_of (k : ℕ) (f : (Fin k → Fin 5) → ℕ) :
    «prefix» k (of k f) = of k (zeta k f) := by
  induction k with
  | zero =>
    show f Fin.elim0 = zeta 0 f Fin.elim0
    unfold zeta
    rw [Fintype.sum_eq_single Fin.elim0 fun m hm => absurd (Subsingleton.elim m _) hm,
      if_pos fun i => i.elim0]
  | succ k ih =>
    show sumsR (zipWith Nat.add k) (mapR («prefix» k) (of (k + 1) f)) = _
    simp only [of, mapR_cons, mapR_nil, ih, sumsR_cons, scanR_cons, scanR_nil, zipWith_of,
      zeta_cons]
    simp [Fin.sum_univ_five, zeta_add]

/-- **The mixed difference undoes the sums over the points below.** -/
theorem diff_of_zeta (k : ℕ) (c : (Fin k → Fin 5) → ℕ) :
    diff k (of k (zeta k c)) = of k c := by
  induction k with
  | zero =>
    show zeta 0 c Fin.elim0 = c Fin.elim0
    unfold zeta
    rw [Fintype.sum_eq_single Fin.elim0 fun m hm => absurd (Subsingleton.elim m _) hm,
      if_pos fun i => i.elim0]
  | succ k ih =>
    show diffsR (zipWith Nat.sub k) (mapR (diff k) (of (k + 1) (zeta (k + 1) c))) = _
    simp only [of, mapR_cons, mapR_nil, zeta_cons, ih, diffsR_cons, adjR_cons, adjR_nil,
      zipWith_of]
    simp [Fin.sum_univ_five]

end Grid

end Sphincs.Cover
