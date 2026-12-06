import Sphincs.Proof.Correctness.Path

/-!
# Unfolding a path

A fold of a path that reaches a node of a tree started at the leaf below it and used its
siblings, or at some height it hashed two values that are not the children of the node above and
still reached that node.
-/

namespace Sphincs.LeanSphincs

variable {δ : Type}

/-- The fold of a path from `value`, up to height `z`; `path z` is the sibling at height `z`. -/
def climb (step : ℕ → ℕ → δ → δ → δ) (leaf : ℕ) (path : ℕ → δ) (value : δ) : ℕ → δ
  | 0 => value
  | z + 1 =>
    if leaf / 2 ^ z % 2 = 0 then
      step (z + 1) (leaf / 2 ^ (z + 1)) (climb step leaf path value z) (path z)
    else step (z + 1) (leaf / 2 ^ (z + 1)) (path z) (climb step leaf path value z)

/-- A path on the heights below `height`, continued by a constant. -/
def extendPath [Inhabited δ] {height : ℕ} (path : Fin height → δ) (z : ℕ) : δ :=
  if h : z < height then path ⟨z, h⟩ else default

theorem extendPath_val [Inhabited δ] {height : ℕ} (path : Fin height → δ) (z : Fin height) :
    extendPath path z.val = path z := by
  rw [extendPath, dif_pos z.isLt]

/-- The fold up to a height reads the path below that height only. -/
theorem climb_congr (step : ℕ → ℕ → δ → δ → δ) (leaf : ℕ) {path path' : ℕ → δ} (value : δ) :
    ∀ height, (∀ z < height, path z = path' z) →
      climb step leaf path value height = climb step leaf path' value height
  | 0, _ => rfl
  | height + 1, h => by
    rw [climb, climb, climb_congr step leaf value height fun z hz => h z (by omega),
      h height (by omega)]

/-- The fold of the scheme is the fold of the path. -/
theorem foldl_finRange_eq_climb [Inhabited δ] (step : ℕ → ℕ → δ → δ → δ) (leaf : ℕ) :
    ∀ (height : ℕ) (path : Fin height → δ) (value : δ),
      (List.finRange height).foldl (fun value z =>
          if leaf / 2 ^ z.val % 2 = 0 then
            step (z.val + 1) (leaf / 2 ^ (z.val + 1)) value (path z)
          else step (z.val + 1) (leaf / 2 ^ (z.val + 1)) (path z) value) value =
        climb step leaf (extendPath path) value height
  | 0, _, _ => by simp [climb]
  | height + 1, path, value => by
    have ih := foldl_finRange_eq_climb step leaf height (fun z => path z.castSucc) value
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [Fin.val_castSucc] at ih ⊢
    rw [ih, List.foldl_cons, List.foldl_nil, climb]
    have hprefix : climb step leaf (extendPath fun z : Fin height => path z.castSucc) value
        height = climb step leaf (extendPath path) value height :=
      climb_congr step leaf value height fun z hz => by
        rw [extendPath, extendPath, dif_pos hz, dif_pos (by omega)]
        rfl
    have hlast : extendPath path height = path (Fin.last height) :=
      extendPath_val path (Fin.last height)
    simp only [Fin.val_last]
    rw [hprefix, hlast]

/-- **Unfolding a path.** `N z i` is node `i` at height `z`. A fold that reaches the node above
`leaf` at `height` passed through the nodes above `leaf` and used their siblings; or at some
height `z` it reached the node above although what it hashed there were not that node's
children. -/
theorem climb_sound (N : ℕ → ℕ → δ) (step : ℕ → ℕ → δ → δ → δ) (leaf : ℕ) (path : ℕ → δ)
    (value : δ) :
    ∀ height, climb step leaf path value height = N height (leaf / 2 ^ height) →
      ((∀ z ≤ height, climb step leaf path value z = N z (leaf / 2 ^ z)) ∧
        ∀ z < height, path z = N z (Nat.xor (leaf / 2 ^ z) 1)) ∨
      ∃ z < height, climb step leaf path value (z + 1) = N (z + 1) (leaf / 2 ^ (z + 1)) ∧
        (climb step leaf path value z ≠ N z (leaf / 2 ^ z) ∨
          path z ≠ N z (Nat.xor (leaf / 2 ^ z) 1))
  | 0, h => by
    refine Or.inl ⟨fun z hz => ?_, fun z hz => absurd hz (by omega)⟩
    obtain rfl : z = 0 := by omega
    exact h
  | height + 1, h => by
    by_cases hbelow : climb step leaf path value height = N height (leaf / 2 ^ height) ∧
        path height = N height (Nat.xor (leaf / 2 ^ height) 1)
    · rcases climb_sound N step leaf path value height hbelow.1 with ⟨hclimb, hpath⟩ | ⟨z, hz, hc⟩
      · refine Or.inl ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hz) with hz | rfl
          · exact hclimb z (by omega)
          · exact h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hz | rfl
          · exact hpath z hz
          · exact hbelow.2
      · exact Or.inr ⟨z, by omega, hc⟩
    · exact Or.inr ⟨height, by omega, h, not_and_or.mp hbelow⟩

end Sphincs.LeanSphincs
