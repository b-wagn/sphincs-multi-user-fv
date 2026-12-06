import Sphincs.Proof.Reduction.LazyInvariant
import Sphincs.Proof.Reduction.Distinct

/-!
# Encodings of users with the same parameter

Two users with the same parameter hash the encodings of a key under the same address: an
encoding of the one could be the first valid encoding of the other, and then the signature of
the other under this key signs what the one signs. A table without such a pair has
`NoEncClash`.

In a uniform table, two given users have the same parameter, and a given encoding of the one is
the first valid encoding of the same key of the other, with probability `2^-256`: the
parameter and the encoding of the one are uniform given the encodings of the other, and a key
has one first valid encoding. So `NoEncClash` fails with probability at most
`N (N - 1) / 2 · 2 · (keys · 2^32) / 2^256` (`average_not_noEncClash_le`).
-/

open ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Cover

/-- An event that implies another holds at most as often. -/
theorem ite_one_le_of_imp {A B : Prop} {_ : Decidable A} {_ : Decidable B} (h : A → B) :
    (if A then (1 : ℝ≥0∞) else 0) ≤ if B then 1 else 0 := by
  by_cases hA : A
  · rw [if_pos hA, if_pos (h hA)]
  · rw [if_neg hA]
    exact zero_le

/-- A coordinate of a uniform table has the value that the other coordinates name with
probability one over the number of values, whatever holds of the other coordinates. -/
theorem average_and_coord_eq {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type}
    [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)] [∀ c, DecidableEq (R c)] (x : κ)
    (Q : (∀ c, R c) → Prop) [DecidablePred Q] (e : (∀ c, R c) → R x)
    (hQ : ∀ T r, Q (Function.update T x r) ↔ Q T)
    (he : ∀ T r, e (Function.update T x r) = e T) :
    average (fun T : ∀ c, R c => if Q T ∧ T x = e T then (1 : ℝ≥0∞) else 0) =
      1 / Fintype.card (R x) * average (fun T : ∀ c, R c => if Q T then (1 : ℝ≥0∞) else 0) := by
  rw [← average_average_update_pi x
    fun T : ∀ c, R c => if Q T ∧ T x = e T then (1 : ℝ≥0∞) else 0, average_comm]
  have hpoint : ∀ T : ∀ c, R c,
      average (fun b : R x => if Q (Function.update T x b) ∧
          Function.update T x b x = e (Function.update T x b) then (1 : ℝ≥0∞) else 0) =
        1 / Fintype.card (R x) * (if Q T then 1 else 0) := by
    intro T
    simp only [Function.update_self, hQ, he]
    by_cases h : Q T
    · simp only [h, true_and, if_true, mul_one]
      rw [average_indicator, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton,
        Nat.cast_one]
    · simp only [h, false_and, if_false, mul_zero]
      exact average_const 0
  simp only [hpoint]
  rw [average_const_mul]

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {N : ℕ}

/-! ## The first valid encoding of a key in a table -/

/-- A key has one first valid encoding. -/
theorem FirstValidT.unique {T : (hypertree hp S).Table N} {u : Fin N} {key : KeyAt p}
    {c c' : Counter} (h : FirstValidT T u key c) (h' : FirstValidT T u key c') : c = c' := by
  have hlt : ∀ {a a' : Counter}, FirstValidT T u key a → FirstValidT T u key a' →
      ¬ a.toNat < a'.toNat := by
    intro a a' ha ha' hlt
    have h0 := ha'.2 a.toNat hlt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h0
    have h1 := ha.1
    rw [h0] at h1
    exact absurd h1 (by simp)
  exact BitVec.eq_of_toNat_eq (by
    have h1 := hlt h h'
    have h2 := hlt h' h
    omega)

/-- The first valid encoding of a key depends on the encodings of the key only. -/
theorem firstValidT_update {T : (hypertree hp S).Table N} {u : Fin N} {key : KeyAt p}
    {c : Counter} {x : (hypertree hp S).Coord N} (hx : ∀ k, encC u key k ≠ x)
    (r : (hypertree hp S).Val N x) :
    FirstValidT (Function.update T x r) u key c ↔ FirstValidT T u key c := by
  have hne : ∀ k, Function.update T x r (encC u key k) = T (encC u key k) :=
    fun k => Function.update_of_ne (hx k) _ _
  unfold FirstValidT
  simp only [hne]

/-- A key has a first valid encoding at one counter at most. -/
theorem sum_average_firstValidT_le (u : Fin N) (key : KeyAt p) :
    ∑ c : Counter, average (fun T : (hypertree hp S).Table N =>
      open Classical in if FirstValidT T u key c then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  classical
  rw [← average_sum_finset]
  refine average_le_of_le fun T => ?_
  exact sum_le_of_unique _ _ (fun c => by split_ifs <;> simp) fun c c' hc hc' =>
    FirstValidT.unique (by_contra fun h => hc (if_neg h)) (by_contra fun h => hc' (if_neg h))

/-! ## Two users, a key and two counters -/

open Classical in
/-- **Two users have the same parameter, and an encoding of the one is the first valid encoding
of the other at a given counter**: the parameter and the encoding of the one are uniform. -/
theorem average_encClash_term_le {u v : Fin N} (huv : u ≠ v) (key : KeyAt p) (c c' : Counter) :
    average (fun T : (hypertree hp S).Table N =>
        if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
          (T (encC v key c') : Digest) = T (encC u key c) then (1 : ℝ≥0∞) else 0) ≤
      1 / 2 ^ 128 * (1 / 2 ^ 128 * average (fun T : (hypertree hp S).Table N =>
        if FirstValidT T u key c then (1 : ℝ≥0∞) else 0)) := by
  have hne : ∀ k, encC (hp := hp) (S := S) u key k ≠ encC v key c' :=
    fun k h => huv (encC_inj h).1
  have hpar : ∀ (w : Fin N) (w' : Fin N) (k : Counter),
      Layout.halfC (Layout.paramNode (L := hypertree hp S) w) 0 ≠ encC w' key k :=
    fun w w' k h => by cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).1).2
  have hparuv : Layout.halfC (Layout.paramNode (L := hypertree hp S) u) 0 ≠
      Layout.halfC (Layout.paramNode v) 0 :=
    fun h => huv (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).1).1
  have h1 := average_and_coord_eq (R := (hypertree hp S).Val N) (encC v key c')
    (fun T => Layout.param T u = Layout.param T v ∧ FirstValidT T u key c)
    (fun T => (T (encC u key c) : Digest))
    (fun T r => by
      simp only [Layout.param, Layout.halfOf, Function.update_of_ne (hpar u v c'),
        Function.update_of_ne (hpar v v c'), firstValidT_update hne])
    (fun T r => Function.update_of_ne (hne c) _ _)
  have h2 := average_and_coord_eq (R := (hypertree hp S).Val N)
    (Layout.halfC (Layout.paramNode v) 0)
    (fun T => FirstValidT T u key c)
    (fun T => (T (Layout.halfC (Layout.paramNode u) 0) : Digest))
    (fun T r => firstValidT_update (fun k => (hpar v u k).symm) r)
    (fun T r => Function.update_of_ne hparuv _ _)
  rw [Layout.card_half] at h1 h2
  refine (average_mono fun T => ite_one_le_of_imp ?_).trans (h1.le.trans
    (mul_le_mul' le_rfl ((average_mono fun T => ite_one_le_of_imp ?_).trans h2.le)))
  · exact fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · exact fun h => ⟨h.2, h.1.symm⟩

/-! ## Two users -/

open Classical in
/-- The clashes of the first valid encodings of the keys of `u` with the encodings of `v`. -/
noncomputable def encClashes (u v : Fin N) (T : (hypertree hp S).Table N) : ℝ≥0∞ :=
  ∑ key : KeyAt p, ∑ c' : Counter, ∑ c : Counter,
    if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
      (T (encC v key c') : Digest) = T (encC u key c) then 1 else 0

/-- The clashes of two users, on average: `2^-256` for every encoding of the one. -/
theorem average_encClashes_le {u v : Fin N} (huv : u ≠ v) :
    average (encClashes (hp := hp) (S := S) u v) ≤
      Fintype.card (KeyAt p) * 2 ^ 32 * (1 / 2 ^ 128 * (1 / 2 ^ 128)) := by
  classical
  have hterm : ∀ (key : KeyAt p) (c' : Counter),
      average (fun T : (hypertree hp S).Table N => ∑ c : Counter,
        if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
          (T (encC v key c') : Digest) = T (encC u key c) then (1 : ℝ≥0∞) else 0) ≤
        1 / 2 ^ 128 * (1 / 2 ^ 128) := by
    intro key c'
    rw [average_sum_finset]
    refine (Finset.sum_le_sum fun c _ => average_encClash_term_le huv key c c').trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (sum_average_firstValidT_le u key))).trans
      (le_of_eq (by rw [mul_one]))
  calc average (encClashes (hp := hp) (S := S) u v)
      = ∑ key : KeyAt p, ∑ c' : Counter, average (fun T : (hypertree hp S).Table N =>
          ∑ c : Counter, if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
            (T (encC v key c') : Digest) = T (encC u key c) then (1 : ℝ≥0∞) else 0) := by
        unfold encClashes
        rw [average_sum_finset]
        exact Finset.sum_congr rfl fun key _ => average_sum_finset _ _
    _ ≤ ∑ _key : KeyAt p, ∑ _c' : Counter, 1 / 2 ^ 128 * (1 / 2 ^ 128) :=
        Finset.sum_le_sum fun key _ => Finset.sum_le_sum fun c' _ => hterm key c'
    _ = Fintype.card (KeyAt p) * 2 ^ 32 * (1 / 2 ^ 128 * (1 / 2 ^ 128)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show Fintype.card Counter = 2 ^ 32 from Fintype.card_bitVec 32, mul_assoc]
        norm_num

/-! ## All users -/

open Classical in
/-- **A uniform table has an encoding of a user that is the first valid encoding of the same
key of another user with the same parameter with probability at most
`N (N - 1) / 2 · 2 · (keys · 2^32) / 2^256`.** -/
theorem average_not_noEncClash_le :
    average (fun T : (hypertree hp S).Table N => if NoEncClash T then (0 : ℝ≥0∞) else 1) ≤
      (N * (N - 1) / 2 : ℕ) * (2 * (Fintype.card (KeyAt p) * 2 ^ 32) / 2 ^ 256) := by
  have hpoint : ∀ T : (hypertree hp S).Table N, (if NoEncClash T then (0 : ℝ≥0∞) else 1) ≤
      ∑ v : Fin N, ∑ u : Fin N,
        (if u < v then encClashes u v T + encClashes v u T else 0) := by
    intro T
    by_cases hT : NoEncClash T
    · rw [if_pos hT]
      exact zero_le
    · rw [if_neg hT]
      obtain ⟨u, v, huv, hP, key, c, c', hfv, heq⟩ : ∃ u v : Fin N, u ≠ v ∧
          Layout.param T u = Layout.param T v ∧ ∃ (key : KeyAt p) (c c' : Counter),
            FirstValidT T u key c ∧ (T (encC v key c') : Digest) = T (encC u key c) := by
        by_contra hno
        exact hT fun u v huv hP key c c' hfv heq => hno ⟨u, v, huv, hP, key, c, c', hfv, heq⟩
      have hone : (1 : ℝ≥0∞) ≤ encClashes u v T := by
        unfold encClashes
        refine le_trans ?_ (Finset.single_le_sum (f := fun key : KeyAt p =>
          ∑ c' : Counter, ∑ c : Counter,
            if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
              (T (encC v key c') : Digest) = T (encC u key c) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ key))
        refine le_trans ?_ (Finset.single_le_sum (f := fun c' : Counter => ∑ c : Counter,
            if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
              (T (encC v key c') : Digest) = T (encC u key c) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ c'))
        refine le_trans ?_ (Finset.single_le_sum (f := fun c : Counter =>
            if Layout.param T u = Layout.param T v ∧ FirstValidT T u key c ∧
              (T (encC v key c') : Digest) = T (encC u key c) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ c))
        exact le_of_eq (if_pos ⟨hP, hfv, heq⟩).symm
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin N => ∑ u : Fin N,
          (if u < v then encClashes u v T + encClashes v u T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ v))
        refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin N =>
          (if u < v then encClashes u v T + encClashes v u T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ u))
        rw [if_pos hlt]
        exact hone.trans le_self_add
      · refine le_trans ?_ (Finset.single_le_sum (f := fun w : Fin N => ∑ x : Fin N,
          (if x < w then encClashes x w T + encClashes w x T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ u))
        refine le_trans ?_ (Finset.single_le_sum (f := fun x : Fin N =>
          (if x < u then encClashes x u T + encClashes u x T else 0))
          (fun _ _ => zero_le) (Finset.mem_univ v))
        rw [if_pos hgt]
        exact hone.trans le_add_self
  have h256 : (1 : ℝ≥0∞) / 2 ^ 128 * (1 / 2 ^ 128) = (2 ^ 256)⁻¹ := by
    simp only [one_div]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← pow_add]
  refine (average_mono hpoint).trans ?_
  rw [average_sum_finset]
  simp only [average_sum_finset]
  rw [← sum_lt_const N]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u < v
  · simp only [if_pos huv]
    rw [average_add]
    refine (add_le_add (average_encClashes_le (ne_of_lt huv))
      (average_encClashes_le (ne_of_lt huv).symm)).trans (le_of_eq ?_)
    rw [h256, ← two_mul, div_eq_mul_inv]
    ring
  · simp only [if_neg huv]
    exact (average_const 0).le

end Sphincs.LeanSphincs
