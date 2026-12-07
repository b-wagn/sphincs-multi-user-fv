import Sphincs.Proof.Cover.Covered

/-!
# The cover relations of FORS and of the forest

Both are monotone in the opened selections, and nothing is covered before the first signature.
-/

namespace Sphincs.LeanSphincs

theorem Fors.covers_mono {k a : ℕ} (L L' : List (Fin k → Fin (2 ^ a))) (s : Fin k → Fin (2 ^ a))
    (hsub : L ⊆ L') (h : Fors.Covers L s) : Fors.Covers L' s := fun κ =>
  let ⟨t, ht, heq⟩ := h κ
  ⟨t, hsub ht, heq⟩

theorem Fors.not_covers_nil {k a : ℕ} (hk : 0 < k) (s : Fin k → Fin (2 ^ a)) :
    ¬ Fors.Covers [] s := fun h => by
  obtain ⟨t, ht, -⟩ := h ⟨0, hk⟩
  simp at ht

theorem Forest.covers_mono {T : ℕ} (L L' : List (Fin T → Forest.Mark)) (s : Fin T → Forest.Mark)
    (hsub : L ⊆ L') (h : Forest.Covers L s) : Forest.Covers L' s := fun c j i =>
  let ⟨t, ht, heq⟩ := h c j i
  ⟨t, hsub ht, heq⟩

theorem Forest.not_covers_nil {T : ℕ} (hT : 0 < T) (s : Fin T → Forest.Mark) :
    ¬ Forest.Covers [] s := fun h => by
  obtain ⟨t, ht, -⟩ := h ⟨0, hT⟩ 0 0
  simp at ht

end Sphincs.LeanSphincs
