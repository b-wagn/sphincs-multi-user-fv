import Sphincs.Proof.Reduction.UniformBytes
import Sphincs.Proof.Reduction.ForsGuards

/-!
# The selection of FORS from a uniform digest

The leaves that a digest selects are the `k` digits of `a` bits of the number of its bytes, from
the most significant bit on. Uniform bytes give uniform digits, so the digest of FORS is
balanced.
-/

open ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

instance (k a : ℕ) : Fintype (fors k a).Selection :=
  inferInstanceAs (Fintype (Fin k → Fin (2 ^ a)))

namespace Fors

/-- The `k` digits of `a` bits of a number, the first the most significant. -/
def digitsOf (k a : ℕ) (q : ℕ) : Fin k → Fin (2 ^ a) :=
  fun κ => ⟨q / 2 ^ (a * (k - 1 - κ.val)) % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩

/-- The leaves that bytes select are the digits of the high bits of their number. -/
theorem leaves_eq_digitsOf (k a : ℕ) {x : Bytes} (hx : x.length = messageBytes k a) :
    leaves k a x = digitsOf k a (toInt x / 2 ^ (8 * messageBytes k a - k * a)) := by
  funext κ
  refine Fin.ext ?_
  have hκ := κ.isLt
  have hka : k * a ≤ 8 * messageBytes k a := by
    unfold messageBytes
    omega
  have hsum : a * (κ.val + 1) + a * (k - 1 - κ.val) = k * a := by
    rw [← Nat.mul_add, Nat.mul_comm]
    congr 1
    omega
  have hexp : 8 * messageBytes k a - a * (κ.val + 1) =
      8 * messageBytes k a - k * a + a * (k - 1 - κ.val) := by
    omega
  simp only [leaves, digitsOf]
  rw [List.take_of_length_le (le_of_eq hx), Nat.div_div_eq_div_mul, ← pow_add, hexp]

/-- The digits of a uniform number are uniform. -/
theorem avgFin_digitsOf (k a : ℕ) (f : (Fin k → Fin (2 ^ a)) → ℝ≥0∞) :
    avgFin (2 ^ (k * a)) (fun q => f (digitsOf k a q)) = average f := by
  have hpow : 2 ^ (k * a) = (2 ^ a) ^ k := by rw [Nat.mul_comm, pow_mul]
  rw [hpow]
  have h1 : ∀ t : Fin ((2 ^ a) ^ k),
      digitsOf k a t.val = (finFunctionFinEquiv.symm t) ∘ Fin.rev := by
    intro t
    funext κ
    refine Fin.ext ?_
    have hκ := κ.isLt
    have he : k - 1 - κ.val = k - (κ.val + 1) := by omega
    simp only [digitsOf, Function.comp_apply, finFunctionFinEquiv_symm_apply_val, Fin.val_rev,
      ← pow_mul, he]
  unfold avgFin
  simp only [h1]
  rw [average_equiv finFunctionFinEquiv.symm fun g : Fin k → Fin (2 ^ a) => f (g ∘ Fin.rev)]
  exact average_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin (2 ^ a)))) f

/-- **The selection of uniform bytes is uniform.** -/
theorem select_uniform (k a : ℕ) (f : (fors k a).Selection → ℝ≥0∞) :
    avgBytes (fors k a).selectionBytes (fun x => f ((fors k a).select x)) = average f := by
  have hka : k * a ≤ 8 * messageBytes k a := by
    unfold messageBytes
    omega
  calc avgBytes (messageBytes k a) (fun x => f (leaves k a x))
      = avgBytes (messageBytes k a) (fun x =>
          f (digitsOf k a (toInt x / 2 ^ (8 * messageBytes k a - k * a)))) :=
        avgBytes_congr fun x hx => by rw [leaves_eq_digitsOf k a hx]
    _ = avgFin (2 ^ (k * a)) (fun q => f (digitsOf k a q)) :=
        avgBytes_toInt_div hka fun q => f (digitsOf k a q)
    _ = average f := avgFin_digitsOf k a f

/-- **The digest of FORS is balanced.** -/
theorem balanced {p : Params} (hp : p.Valid) {k a : ℕ} (hv : Valid k a) :
    Balanced hp (fors k a) := by
  have hk := hv.trees_pos
  have ha := hv.height_pos
  have hn := hv.nodes_le
  have hka : 0 < k * a := Nat.mul_pos hk ha
  have hk' : k ≤ 2 ^ 32 := le_trans (Nat.le_mul_of_pos_right k (Nat.two_pow_pos a)) hn
  have ha' : a ≤ 32 := by
    have h1 : 2 ^ a ≤ 2 ^ 32 := (Nat.le_mul_of_pos_left _ hk).trans hn
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  have hka' : k * a ≤ 2 ^ 32 * 32 := Nat.mul_le_mul hk' ha'
  norm_num at hka'
  have hidx : p.indexBytes ≤ 10 := by
    have h1 := hp.totalHeight_le
    have h2 := hp.bottomHeight_le
    unfold Params.indexBytes Params.treeIndexBytes Params.leafIndexBytes
    omega
  refine balanced_of_select hp ?_ ?_ (select_uniform k a)
  · change 0 < (p.indexBytes + messageBytes k a + 31) / 32
    unfold messageBytes
    omega
  · change (p.indexBytes + messageBytes k a + 31) / 32 ≤ 2 ^ 32
    unfold messageBytes
    omega

end Fors

end Sphincs.LeanSphincs
