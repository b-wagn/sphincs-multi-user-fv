import Sphincs.Proof.Reduction.Points

/-!
# The potential of the covered digests

The adversary wins the cover game of the scheme when the digest of some point is covered by the
signatures of its user. Its tries are the points whose digests it asks the random oracle for;
the digests of the signatures fall on the kept instances of their users.

`coverX` is the potential of this game, for a log of the random oracle and lists of signature
digests that depend on a tape of future signatures. It averages, over a uniform `fill` of the
calls that were not answered and over the tape, the indicator that some touched point is covered
(`hit`), and adds the largest covered fraction of a user for every hash call that is left.

An answer of the random oracle to a call of a digest does not raise the potential on average
when it uses up one of the hash calls (`average_coverX_update_le`): the answer to a call of a
touched point is one coordinate of the `fill`; the first answer to a call of a point makes its
digest uniform, since the digest is balanced, and it is covered with the covered fraction of its
user. A signature digest that is uniform over the kept instances is one coordinate of the tape
(`average_coverX_slot`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} (hp : p.Valid) {F : FewTime} [Fintype F.Selection] {N r : ℕ}
  (covers : List F.Selection → F.Selection → Prop) (pk : Fin N → PublicKey)

/-! ## A covered point -/

/-- **The point counts**: it is touched and not excluded, the instance of its digest is not
dead, and its digest is covered by the signature digests of its user. The digest is that of the
answers of the log, completed by `fill`. -/
def Counts (ℓ : Bytes → Option HashOutput) (excl : Pt N → Prop)
    (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop)
    (lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) (fill : Fill p F N)
    (π : Pt N) : Prop :=
  Touched p F pk ℓ π ∧ ¬ excl π ∧ ¬ dead π.1 (ptD F hp (outs pk ℓ fill π)).1 ∧
    DigestCovered covers (lists π.1) (ptD F hp (outs pk ℓ fill π))

open Classical in
/-- Some point counts. -/
noncomputable def hit (ℓ : Bytes → Option HashOutput) (excl : Pt N → Prop)
    (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop)
    (lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) (fill : Fill p F N) : ℝ≥0∞ :=
  if ∃ π : Pt N, Counts hp covers pk ℓ excl dead lists fill π then 1 else 0

variable {hp covers pk}

omit [Fintype F.Selection] in
theorem hit_le_one {ℓ : Bytes → Option HashOutput} {excl : Pt N → Prop}
    {dead : Fin N → Fin (2 ^ p.totalHeight) → Prop}
    {lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)} {fill : Fill p F N} :
    hit hp covers pk ℓ excl dead lists fill ≤ 1 := by
  unfold hit
  split_ifs
  · exact le_rfl
  · exact bot_le

omit [Fintype F.Selection] in
/-- The indicator grows with what counts. -/
theorem hit_mono {pk' : Fin N → PublicKey} {ℓ ℓ' : Bytes → Option HashOutput}
    {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Fin (2 ^ p.totalHeight) → Prop}
    {lists lists' : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)}
    {fill fill' : Fill p F N}
    (h : (∃ π, Counts hp covers pk' ℓ' excl' dead' lists' fill' π) →
      ∃ π, Counts hp covers pk ℓ excl dead lists fill π) :
    hit hp covers pk' ℓ' excl' dead' lists' fill' ≤ hit hp covers pk ℓ excl dead lists fill := by
  unfold hit
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact bot_le
  · exact le_rfl

omit [Fintype F.Selection] in
theorem hit_le_add {ℓ ℓ' : Bytes → Option HashOutput} {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Fin (2 ^ p.totalHeight) → Prop}
    {lists lists' : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)}
    {fill fill' : Fill p F N} {Q : Prop} [Decidable Q]
    (h : (∃ π, Counts hp covers pk ℓ' excl' dead' lists' fill' π) →
      (∃ π, Counts hp covers pk ℓ excl dead lists fill π) ∨ Q) :
    hit hp covers pk ℓ' excl' dead' lists' fill' ≤
      hit hp covers pk ℓ excl dead lists fill + if Q then 1 else 0 := by
  unfold hit
  split_ifs with h1 h2 h3 h3
  · exact le_self_add
  · exact le_self_add
  · exact le_add_self
  · rcases h h1 with h' | h'
    · exact absurd h' h2
    · exact absurd h' h3
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact bot_le

variable (hp covers pk)

/-- The probability, over a uniform `fill`, that some point counts. -/
noncomputable def hitAvg (ℓ : Bytes → Option HashOutput) (excl : Pt N → Prop)
    (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop)
    (lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) : ℝ≥0∞ :=
  average fun fill : Fill p F N => hit hp covers pk ℓ excl dead lists fill

variable {hp covers pk}

omit [Fintype F.Selection] in
theorem hitAvg_le_one {ℓ : Bytes → Option HashOutput} {excl : Pt N → Prop}
    {dead : Fin N → Fin (2 ^ p.totalHeight) → Prop}
    {lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)} :
    hitAvg hp covers pk ℓ excl dead lists ≤ 1 :=
  average_le_of_le fun _ => hit_le_one

/-- **A new answer to a call of a digest.** On average over the answer, the probability that
some point counts stays if the point of the call was touched, and grows by at most the covered
fraction of its user if it was not: the digest of the point is then uniform. -/
theorem average_hitAvg_update_le (hB : Balanced hp F)
    (hpk : Function.Injective pk) {ℓ : Bytes → Option HashOutput}
    (excl : Pt N → Prop) (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop)
    (lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) {π : Pt N}
    {i : Fin (digestCalls p F)} (hnone : ℓ (dIn pk π i.val) = none) :
    average (fun y : HashOutput =>
        hitAvg hp covers pk (Function.update ℓ (dIn pk π i.val) (some y)) excl dead lists) ≤
      hitAvg hp covers pk ℓ excl dead lists +
        (open Classical in if Touched p F pk ℓ π then 0
          else fraction (DigestCovered covers) (lists π.1)) := by
  classical
  have hpt : ∀ (y : HashOutput) (fill : Fill p F N),
      hit hp covers pk (Function.update ℓ (dIn pk π i.val) (some y)) excl dead lists fill ≤
        hit hp covers pk ℓ excl dead lists (Function.update fill (π, i) y) +
          (if ¬ Touched p F pk ℓ π ∧ DigestCovered covers (lists π.1)
            (ptD F hp fun j => Function.update fill (π, i) y (π, j)) then 1 else 0) := by
    intro y fill
    refine hit_le_add ?_
    rintro ⟨π', ht, hex, hd, hc⟩
    rw [outs_update hpk hB.le hnone] at hd hc
    by_cases hπ : Touched p F pk ℓ π'
    · exact Or.inl ⟨π', hπ, hex, hd, hc⟩
    · have hπeq : π' = π := ((touched_update hpk hB.le i y π').mp ht).resolve_left hπ
      subst hπeq
      refine Or.inr ⟨hπ, ?_⟩
      rw [outs_of_not_touched hπ] at hc
      exact hc
  calc average (fun y : HashOutput =>
        hitAvg hp covers pk (Function.update ℓ (dIn pk π i.val) (some y)) excl dead lists)
      ≤ average fun y : HashOutput => average fun fill : Fill p F N =>
          (hit hp covers pk ℓ excl dead lists (Function.update fill (π, i) y) +
            (if ¬ Touched p F pk ℓ π ∧ DigestCovered covers (lists π.1)
              (ptD F hp fun j => Function.update fill (π, i) y (π, j)) then 1 else 0)) :=
        average_mono fun y => average_mono fun fill => hpt y fill
    _ = average fun fill : Fill p F N =>
          (hit hp covers pk ℓ excl dead lists fill +
            (if ¬ Touched p F pk ℓ π ∧ DigestCovered covers (lists π.1)
              (ptD F hp fun j => fill (π, j)) then 1 else 0)) :=
        average_average_update (π, i) (fun fill : Fill p F N =>
          hit hp covers pk ℓ excl dead lists fill +
            (if ¬ Touched p F pk ℓ π ∧ DigestCovered covers (lists π.1)
              (ptD F hp fun j => fill (π, j)) then 1 else 0))
    _ = hitAvg hp covers pk ℓ excl dead lists + average fun fill : Fill p F N =>
          (if ¬ Touched p F pk ℓ π ∧ DigestCovered covers (lists π.1)
            (ptD F hp fun j => fill (π, j)) then (1 : ℝ≥0∞) else 0) := average_add _ _
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        split_ifs with ht
        · refine average_le_of_le fun fill => ?_
          rw [if_neg fun h => h.1 ht]
        · calc average (fun fill : Fill p F N =>
                if ¬ Touched p F pk ℓ π ∧ DigestCovered covers (lists π.1)
                  (ptD F hp fun j => fill (π, j)) then (1 : ℝ≥0∞) else 0)
              ≤ average (fun fill : Fill p F N =>
                if DigestCovered covers (lists π.1) (ptD F hp fun j => fill (π, j))
                  then (1 : ℝ≥0∞) else 0) := by
                refine average_mono fun fill => ?_
                split_ifs with h1 h2 h2
                · exact le_rfl
                · exact absurd h1.2 h2
                · exact bot_le
                · exact le_rfl
            _ = average (fun o : Fin (digestCalls p F) → HashOutput =>
                if DigestCovered covers (lists π.1) (ptD F hp o) then (1 : ℝ≥0∞) else 0) :=
                average_fill_point π (fun o =>
                  if DigestCovered covers (lists π.1) (ptD F hp o) then (1 : ℝ≥0∞) else 0)
            _ = average (fun d : Fin (2 ^ p.totalHeight) × F.Selection =>
                if DigestCovered covers (lists π.1) d then (1 : ℝ≥0∞) else 0) :=
                hB.uniform fun d =>
                  if DigestCovered covers (lists π.1) d then (1 : ℝ≥0∞) else 0
            _ = fraction (DigestCovered covers) (lists π.1) := average_indicator _

/-! ## The potential -/

variable (hp covers pk)

/-- **The potential of the covered digests**: over a uniform tape of future signature digests,
the probability that some point counts, and the largest covered fraction of a user for every
hash call that is left. -/
noncomputable def coverX (ℓ : Bytes → Option HashOutput) (excl : Pt N → Prop)
    (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop) (β : ℕ)
    (L : (Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) →
      Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) : ℝ≥0∞ :=
  average fun tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection =>
    hitAvg hp covers pk ℓ excl dead (L tape) +
      β * maxFraction (DigestCovered covers) (L tape)

variable {hp covers pk}

/-- More opened selections cover a larger fraction. -/
theorem maxFraction_mono (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s)
    {Ls Ls' : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)}
    (h : ∀ u, Ls' u ⊆ Ls u) :
    maxFraction (DigestCovered covers) Ls' ≤ maxFraction (DigestCovered covers) Ls := by
  classical
  unfold maxFraction
  refine iSup_mono fun u => ?_
  unfold fraction
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) _
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, digestCovered_mono covers hmono _ _ d (h u) hd.2⟩

/-- The potential grows with what counts, with the covered fractions and with the hash calls
that are left. -/
theorem coverX_mono {pk' : Fin N → PublicKey} {ℓ ℓ' : Bytes → Option HashOutput}
    {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Fin (2 ^ p.totalHeight) → Prop} {β β' : ℕ}
    {L L' : (Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) →
      Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)} (hβ : β' ≤ β)
    (hhit : ∀ tape fill, (∃ π, Counts hp covers pk' ℓ' excl' dead' (L' tape) fill π) →
      ∃ π, Counts hp covers pk ℓ excl dead (L tape) fill π)
    (hfrac : ∀ tape, maxFraction (DigestCovered covers) (L' tape) ≤
      maxFraction (DigestCovered covers) (L tape)) :
    coverX hp covers pk' ℓ' excl' dead' β' L' ≤ coverX hp covers pk ℓ excl dead β L := by
  unfold coverX
  refine average_mono fun tape => add_le_add ?_ ?_
  · exact average_mono fun fill => hit_mono (hhit tape fill)
  · exact mul_le_mul' (Nat.cast_le.mpr hβ) (hfrac tape)

/-- **A new answer to a call of a digest uses up a hash call.** On average over the answer, the
potential with one hash call less is at most the potential. -/
theorem average_coverX_update_le (hB : Balanced hp F)
    (hpk : Function.Injective pk) {ℓ : Bytes → Option HashOutput}
    (excl : Pt N → Prop) (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop) {β : ℕ} (hβ : 0 < β)
    (L : (Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) →
      Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) {π : Pt N}
    {i : Fin (digestCalls p F)} (hnone : ℓ (dIn pk π i.val) = none) :
    average (fun y : HashOutput =>
        coverX hp covers pk (Function.update ℓ (dIn pk π i.val) (some y)) excl dead (β - 1) L) ≤
      coverX hp covers pk ℓ excl dead β L := by
  classical
  unfold coverX
  rw [average_comm]
  refine average_mono fun tape => ?_
  rw [average_add, average_const]
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_comm ((b : ℝ≥0∞) * _), ← add_assoc]
  refine add_le_add ((average_hitAvg_update_le hB hpk excl dead (L tape) hnone).trans
    (add_le_add le_rfl ?_)) le_rfl
  split_ifs
  · exact bot_le
  · exact le_iSup (fun v => fraction (DigestCovered covers) (L tape v)) π.1

/-- **A uniform signature digest is a coordinate of the tape.** -/
theorem average_coverX_slot [Nonempty F.Selection] (ℓ : Bytes → Option HashOutput)
    (excl : Pt N → Prop) (dead : Fin N → Fin (2 ^ p.totalHeight) → Prop) (β : ℕ)
    (L : (Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) →
      Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)) (slot : Fin N × Fin r) :
    average (fun d : Fin (2 ^ p.keptHeight) × F.Selection =>
        coverX hp covers pk ℓ excl dead β fun tape => L (Function.update tape slot d)) =
      coverX hp covers pk ℓ excl dead β L :=
  average_average_update slot fun tape =>
    hitAvg hp covers pk ℓ excl dead (L tape) + β * maxFraction (DigestCovered covers) (L tape)

end Sphincs.LeanSphincs
