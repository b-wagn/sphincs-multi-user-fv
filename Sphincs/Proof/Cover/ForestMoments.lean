import Sphincs.Proof.Cover.ForestSlots
import Sphincs.Proof.Cover.MomentBound
import Sphincs.Proof.Cover.Relations

/-!
# The moments of what the forest covers at one instance

The trees of the forest are independent. In one tree a selection is covered when its super-child
was opened, and in both of its subtrees the child, with codewords that cover the selected one.
So the cover relation of a tree is built from the one of a WOTS key in three steps: 8 children,
two subtrees, 16 super-children. Each step turns a table of bounds on the moments into the next
one (`MomentBound.instances`, `MomentBound.pair`), starting from the slot counts of the codeword
table.

`treeColumns` evaluates the tables as packed columns, and `momentTable` reads the moments of the
forest off its digits.
-/

open Finset

namespace Sphincs.Cover

theorem mem_openedAt {I S : Type} [DecidableEq I] (signatures : List (I × S)) (i : I) (s : S) :
    s ∈ openedAt signatures i ↔ (i, s) ∈ signatures := by
  unfold openedAt
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i', s'⟩, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro h
    exact ⟨(i, s), ⟨h, rfl⟩, rfl⟩

namespace Forest

open LeanSphincs.Forest (lut Mark)

/-! ## One WOTS key -/

/-- The counts on one WOTS key: the table up to 8 opened and 8 selected codewords, and all
choices beyond. -/
def wordCount (t v : ℕ) : ℕ := if t ≤ 8 ∧ v ≤ 8 then slot t v else 256 ^ (t + v)

/-- `wordCount t v / t !`, rounded up. -/
def wordTable (t v : ℕ) : ℕ := (wordCount t v + t.factorial - 1) / t.factorial

theorem slotCount_le_wordCount (t v : ℕ) : slotCount t v ≤ wordCount t v := by
  unfold wordCount
  split_ifs with h
  · exact (slot_eq_slotCount h.1 h.2).ge
  · exact slotCount_le t v

theorem wordCount_le (t v : ℕ) : wordCount t v ≤ 256 ^ (t + v) := by
  unfold wordCount
  split_ifs with h
  · rw [slot_eq_slotCount h.1 h.2]
    exact slotCount_le t v
  · exact le_rfl

theorem le_ceilDiv_mul (a : ℕ) {m : ℕ} (hm : 0 < m) : a ≤ (a + m - 1) / m * m := by
  have h1 := Nat.div_add_mod (a + m - 1) m
  have h2 := Nat.mod_lt (a + m - 1) hm
  rw [Nat.mul_comm m ((a + m - 1) / m)] at h1
  omega

theorem ceilDiv_le (a : ℕ) {m : ℕ} (hm : 0 < m) : (a + m - 1) / m ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_add]
    exact (Nat.div_eq_of_lt (by omega)).le
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine Nat.div_le_of_le_mul ?_
    have hmul : (m' + 1) * (a' + 1) = m' * a' + m' + a' + 1 := by ring
    omega

theorem wordTable_le (t v : ℕ) : wordTable t v ≤ 256 ^ (t + v) :=
  (ceilDiv_le _ (Nat.factorial_pos t)).trans (wordCount_le t v)

/-- **The moments on one WOTS key** are below the table. -/
theorem momentBound_wordCovers : MomentBound WordCovers wordTable 256 := by
  intro t v
  have hnat : slotCount t v ≤ wordTable t v * t.factorial :=
    (slotCount_le_wordCount t v).trans (le_ceilDiv_mul _ (Nat.factorial_pos t))
  have hcast : (slotCount t v : ℝ) ≤ ((wordTable t v * t.factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_ofNat, selectionMean_wordCovers]
  rwa [Nat.cast_mul] at hcast

/-! ## One tree -/

/-- The selection in one tree: the super-child and, in each subtree, the child and the codeword. -/
abbrev TreeMark := Fin 16 × (Fin 2 → Fin 8 × Fin 256)

/-- What opened selections cover in one tree. -/
def TreeCovers : List TreeMark → TreeMark → Prop :=
  sumCovers (I := Fin 16) (piCovers (ι := Fin 2) (sumCovers (I := Fin 8) WordCovers))

/-- The table of a subtree: 8 children. -/
def subtreeTable : ℕ → ℕ → ℕ := conv2^[3] wordTable

/-- The table of a super-child: two subtrees. -/
def superChildTable (t v : ℕ) : ℕ := subtreeTable t v ^ 2 * t.factorial

/-- The table of a tree: 16 super-children. -/
def treeTable : ℕ → ℕ → ℕ := conv2^[4] superChildTable

/-- **The moments in one tree** are below the table: the `v`-th moment of the covered fraction
at `t` signatures is at most `treeTable t v * t ! / 2 ^ (26 * (t + v))`. -/
theorem momentBound_treeCovers : MomentBound TreeCovers treeTable (2 ^ 26) := by
  have h1 := momentBound_wordCovers.instances 3 (I := Fin 8) (by simp)
  have h2 := h1.pair (ι := Fin 2) (by simp)
  have h3 := h2.instances 4 (I := Fin 16) (by simp)
  have hK : 2 ^ 4 * (2 ^ 3 * 256) ^ 2 = 2 ^ 26 := by norm_num
  rw [hK] at h3
  exact h3

/-! ## The forest -/

/-- A selection in one tree as nested pairs. -/
def markEquiv : Mark ≃ TreeMark where
  toFun m := (m.superChild, fun j => (m.child j, m.word j))
  invFun x := ⟨x.1, fun j => (x.2 j).1, fun j => (x.2 j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The selections of the forest, tree by tree. -/
def marksEquiv (T : ℕ) : (Fin T → Mark) ≃ (Fin T → TreeMark) :=
  Equiv.piCongrRight fun _ => markEquiv

theorem covers_iff {T : ℕ} (opened : List (Fin T → Mark)) (selected : Fin T → Mark) :
    LeanSphincs.Forest.Covers opened selected ↔
      piCovers TreeCovers (opened.map (marksEquiv T)) (marksEquiv T selected) := by
  have hmem : ∀ (c : Fin T) (j : Fin 2) (w : Fin 256),
      w ∈ openedAt ((openedAt ((opened.map (marksEquiv T)).map fun o => o c)
          (selected c).superChild).map fun f => f j) ((selected c).child j) ↔
        ∃ s ∈ opened, (s c).superChild = (selected c).superChild ∧
          (s c).child j = (selected c).child j ∧ (s c).word j = w := by
    intro c j w
    simp only [mem_openedAt, List.mem_map]
    constructor
    · rintro ⟨f, ⟨o, ⟨s, hs, rfl⟩, ho⟩, hf⟩
      have h1 : (s c).superChild = (selected c).superChild := congrArg Prod.fst ho
      have h2 : (fun j => ((s c).child j, (s c).word j)) = f := congrArg Prod.snd ho
      subst h2
      exact ⟨s, hs, h1, congrArg Prod.fst hf, congrArg Prod.snd hf⟩
    · rintro ⟨s, hs, h1, h2, h3⟩
      refine ⟨fun j => ((s c).child j, (s c).word j), ⟨marksEquiv T s, ⟨s, hs, rfl⟩, ?_⟩, ?_⟩
      · exact Prod.ext h1 rfl
      · exact Prod.ext h2 h3
  constructor
  · intro h c j i
    obtain ⟨s, hs, h1, h2, h3⟩ := h c j i
    exact ⟨(s c).word j, (hmem c j _).mpr ⟨s, hs, h1, h2, rfl⟩, h3⟩
  · intro h c j i
    obtain ⟨w, hw, hle⟩ := h c j i
    obtain ⟨s, hs, h1, h2, rfl⟩ := (hmem c j w).mp hw
    exact ⟨s, hs, h1, h2, hle⟩

/-- **The trees are independent.** -/
theorem selectionMean_instanceFraction_covers_pow (T ℓ j : ℕ) :
    selectionMean ℓ (fun O => instanceFraction (LeanSphincs.Forest.Covers (T := T)) O ^ j) =
      selectionMean ℓ (fun O => instanceFraction TreeCovers O ^ j) ^ T := by
  rw [selectionMean_instanceFraction_pow_congr (marksEquiv T) covers_iff,
    selectionMean_instanceFraction_piCovers_pow, Fintype.card_fin]

/-! ## Evaluation -/

/-- The base of the digits. -/
def base : ℕ := 2 ^ 6000

theorem subtreeTable_le : ∀ t < 171, ∀ v ≤ 8, subtreeTable t v ≤ (2 ^ 3 * 256) ^ (t + v) :=
  iterate_conv2_le (fun t _ v _ => wordTable_le t v) 3

theorem superChildTable_le :
    ∀ t < 171, ∀ v ≤ 8, superChildTable t v ≤ ((2 ^ 3 * 256) ^ 2 * 171) ^ (t + v) :=
  sq_mul_factorial_le subtreeTable_le

theorem treeTable_le :
    ∀ t < 171, ∀ v ≤ 8, treeTable t v ≤ (2 ^ 4 * ((2 ^ 3 * 256) ^ 2 * 171)) ^ (t + v) :=
  iterate_conv2_le superChildTable_le 4

theorem subtree_pow_le_base : (2 ^ 3 * 256) ^ (171 + 8) ≤ base := by decide +kernel

theorem tree_pow_le_base : (2 ^ 4 * ((2 ^ 3 * 256) ^ 2 * 171)) ^ (171 + 8) ≤ base := by
  decide +kernel

theorem treeTable_lt_base {t v : ℕ} (ht : t < 171) (hv : v ≤ 8) : treeTable t v < base :=
  lt_of_le_of_lt (treeTable_le t ht v hv)
    (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) tree_pow_le_base)

/-- The columns of `treeTable` for up to 8 selections, each with the 171 digits for up to 170
signatures. -/
def treeColumns : List ℕ :=
  (doubleCols base 171)^[4]
    (squareCols base 171 ((doubleCols base 171)^[3] (columns base 171 8 wordTable)))

theorem treeColumns_eq : treeColumns = columns base 171 8 treeTable := by
  have h1 : (doubleCols base 171)^[3] (columns base 171 8 wordTable) =
      columns base 171 8 subtreeTable :=
    iterate_doubleCols_columns (by norm_num) (fun t _ v _ => wordTable_le t v) 3
      subtree_pow_le_base
  have h2 : squareCols base 171 (columns base 171 8 subtreeTable) =
      columns base 171 8 superChildTable :=
    squareCols_columns fun t ht v hv => lt_of_le_of_lt (subtreeTable_le t ht v hv)
      (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) subtree_pow_le_base)
  have h3 : (doubleCols base 171)^[4] (columns base 171 8 superChildTable) =
      columns base 171 8 treeTable :=
    iterate_doubleCols_columns (by norm_num) superChildTable_le 4 tree_pow_le_base
  unfold treeColumns
  rw [h1, h2, h3]

theorem digit_treeColumns {ℓ j : ℕ} (hℓ : ℓ < 171) (hj : j ≤ 8) :
    digit base (treeColumns.getD j 0) ℓ = treeTable ℓ j := by
  rw [treeColumns_eq, getD_columns base 171 treeTable hj]
  exact digit_pack (fun t ht => treeTable_lt_base ht hj) hℓ

/-- The bound on the `j`-th moment of the fraction that `ℓ` signatures cover at one instance of
the forest with `T` trees. Beyond 170 signatures or 8 selections it is `1`. -/
def momentTable (T ℓ j : ℕ) : ℚ :=
  if ℓ < 171 ∧ j ≤ 8 then
    (((digit base (treeColumns.getD j 0) ℓ * ℓ.factorial : ℕ) : ℚ) /
      ((2 ^ (26 * (ℓ + j)) : ℕ) : ℚ)) ^ T
  else 1

/-- **The moments of what `ℓ` signatures cover** are below `momentTable`. -/
theorem selectionMean_le_momentTable (T ℓ j : ℕ) :
    selectionMean ℓ (fun O => instanceFraction (LeanSphincs.Forest.Covers (T := T)) O ^ j) ≤
      (momentTable T ℓ j : ℝ) := by
  rw [selectionMean_instanceFraction_covers_pow]
  have h0 : 0 ≤ selectionMean ℓ (fun O => instanceFraction TreeCovers O ^ j) :=
    mean_nonneg fun _ => pow_nonneg (instanceFraction_nonneg _ _) _
  unfold momentTable
  split_ifs with h
  · rw [digit_treeColumns h.1 h.2]
    push_cast
    refine pow_le_pow_left₀ h0 ?_ T
    rw [le_div_iff₀ (by positivity)]
    have hbound := momentBound_treeCovers ℓ j
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at hbound
    exact hbound
  · have h1 : selectionMean ℓ (fun O => instanceFraction TreeCovers O ^ j) ≤ 1 :=
      mean_le_of_le fun _ => pow_le_one₀ (instanceFraction_nonneg _ _)
        (instanceFraction_le_one _ _)
    push_cast
    exact pow_le_one₀ h0 h1

/-- **The forest among `2^ν` users**, from a table that lies above the moments of its levels. -/
theorem coverMax_le_of_table (T : ℕ) (table : List (List (ℕ × ℕ))) (L₀ P₀ : ℕ)
    (htable : ∀ ℓ < L₀, ∀ j < P₀, momentTable T ℓ (j + 1) ≤ tableMoment table ℓ (j + 1))
    (h b ν r : ℕ) (θ : ℚ) (σ pb pt L : ℕ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hx : r < (L + 2) * 2 ^ b) (hL : L < L₀) (hp : max pb pt ≤ P₀) {q : ℚ}
    (hq : momentBound (tableMoment table) h b ν r θ σ pb pt L ≤ q) :
    coverMax (LeanSphincs.Forest.Covers (T := T)) h b (2 ^ ν) r ≤ ENNReal.ofReal (q : ℝ) := by
  have : Nonempty Mark := ⟨markEquiv.symm default⟩
  exact coverMax_le_momentBound_table _ LeanSphincs.Forest.covers_mono (momentTable T)
    (selectionMean_le_momentTable T) table L₀ P₀ htable h b ν r θ σ pb pt L hθ hσ hx hL hp hq

end Forest

end Sphincs.Cover
