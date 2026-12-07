import Sphincs.Proof.Soundness.WotsC
import Sphincs.Proof.Infrastructure.Average
import Sphincs.Proof.Completeness.Error

/-!
# Counting the codewords of WOTS+C

A counter encodes when the `v` digits of its hash, each below `2^w`, sum to `T`. The digits of a
uniform hash are uniform, so the probability is the number of such words over `2^128`
(`encodeProb_eq`). The number is computed row by row: the words of `v + 1` digits with sum `T`
are the words of `v` digits with sum `T - d`, for every first digit `d` (`card_words`).
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

/-! ## Rows of counts -/

/-- The sum of two rows, entry by entry. -/
def addRow : List ℕ → List ℕ → List ℕ
  | [], s => s
  | x :: r, [] => x :: r
  | x :: r, y :: s => (x + y) :: addRow r s

theorem getD_addRow : ∀ (r s : List ℕ) (T : ℕ),
    (addRow r s).getD T 0 = r.getD T 0 + s.getD T 0
  | [], s, T => by simp [addRow]
  | x :: r, [], T => by simp [addRow]
  | x :: r, y :: s, 0 => by simp [addRow]
  | x :: r, y :: s, T + 1 => by simpa [addRow] using getD_addRow r s T

/-- A row times `1 + X + … + X^(b - 1)`: entry `T` is the sum of the entries `T - d` of the row
for `d < b`. -/
def mulOnes : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | b + 1, r => addRow r (0 :: mulOnes b r)

theorem getD_mulOnes (r : List ℕ) : ∀ (b T : ℕ),
    (mulOnes b r).getD T 0 = ∑ d ∈ Finset.range b, if d ≤ T then r.getD (T - d) 0 else 0
  | 0, T => by simp [mulOnes]
  | b + 1, T => by
    rw [mulOnes, getD_addRow, Finset.sum_range_succ', if_pos (Nat.zero_le T), Nat.sub_zero,
      add_comm]
    congr 1
    cases T with
    | zero => simp
    | succ T =>
      rw [List.getD_cons_succ, getD_mulOnes r b T]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ]

/-- Entry `T` of row `v`: the number of words of `v` digits below `b` with sum `T`. -/
def waysRow (b : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | v + 1 => mulOnes b (waysRow b v)

/-- **The number of words of `v` digits below `b` with sum `T`.** -/
theorem card_words (b : ℕ) : ∀ (v T : ℕ),
    (Finset.univ.filter fun f : Fin v → Fin b => ∑ i, (f i).val = T).card =
      (waysRow b v).getD T 0
  | 0, T => by
    cases T with
    | zero => simp [waysRow]
    | succ T => simp [waysRow]
  | v + 1, T => by
    rw [waysRow, getD_mulOnes, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun d => if d ≤ T then (waysRow b v).getD (T - d) 0 else 0) b,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (v + 1) => Fin b)
        (fun x : Fin b × (Fin v → Fin b) => if x.1.val + ∑ i, (x.2 i).val = T then 1 else 0)
        (fun f : Fin (v + 1) → Fin b => if ∑ i, (f i).val = T then 1 else 0)
        (fun x => by simp [Fin.consEquiv, Fin.sum_univ_succ]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val ≤ T
    · rw [if_pos hd, ← card_words b v (T - d.val), Finset.card_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hiff : d.val + ∑ i, (g i).val = T ↔ ∑ i, (g i).val = T - d.val := by omega
      simp only [hiff]
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun g _ => if_neg fun h => hd ?_
      have h' : d.val + ∑ i, (g i).val = T := h
      omega

/-! ## The digits of a hash -/

variable {p : Params}

/-- The hashes whose digits sum to `T` are as many as the words with sum `T`: the digits
determine the hash, and there are as many hashes as words. -/
theorem card_digests (hp : p.Valid) (T : ℕ) :
    (Finset.univ.filter fun d : Digest => ∑ i, WotsC.digits p d i = T).card =
      (Finset.univ.filter fun f : Fin p.chains → Fin p.chainLength => ∑ i, (f i).val = T).card := by
  let φ : Digest → (Fin p.chains → Fin p.chainLength) := fun d i =>
    ⟨WotsC.digits p d i, WotsC.digits_lt p d i⟩
  have hinj : Function.Injective φ := fun d d' h =>
    WotsC.digits_injective p hp (funext fun i => congrArg Fin.val (congrFun h i))
  have hcard : Fintype.card Digest = Fintype.card (Fin p.chains → Fin p.chainLength) := by
    rw [Fintype.card_bitVec, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Params.chainLength, ← pow_mul, mul_comm, hp.chains_mul]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  refine Finset.card_bij (fun d _ => φ d) (fun d hd => ?_) (fun d _ d' _ h => hinj h)
    (fun f hf => ?_)
  · rw [Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, hd.2⟩
  · obtain ⟨d, rfl⟩ := hbij.2 f
    rw [Finset.mem_filter] at hf
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩, rfl⟩

/-- **The probability that a counter encodes** is the number of words with sum `T` over
`2^128`. -/
theorem encodeProb_eq (hp : p.Valid) :
    encodeProb p = ((waysRow p.chainLength p.chains).getD p.targetSum 0 : ℕ) / 2 ^ 128 := by
  unfold encodeProb
  rw [average_indicator, card_digests hp, card_words, Fintype.card_bitVec, Nat.cast_pow,
    Nat.cast_ofNat]

/-! ## The two codes -/

/-- The words of 64 digits below 4 with sum 128. -/
theorem ways_signerFriendly :
    (waysRow 4 64).getD 128 0 = 23195210617839120199658819909693679 := by decide +kernel

/-- The words of 32 digits below 16 with sum 301. -/
theorem ways_compact :
    (waysRow 16 32).getD 301 0 = 337423398248302050297170415336696640 := by decide +kernel

end Sphincs.LeanSphincs
