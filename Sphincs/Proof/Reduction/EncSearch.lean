import Sphincs.Proof.Reduction.EncPotential

/-!
# The potential of the collisions with signed encodings, along a signature

A signature does not raise the potential `encPot` in expectation.

Its hash calls are calls of message digests, and its walk reveals randomizers: both leave the
potential. Its tail searches the counters of the keys on the path of its index, and reveals
nothing else that the potential depends on.

The search of the counter of a key reveals its encodings in the order of the counters. If the
search was made before, it reveals nothing new. Otherwise no encoding of the key is revealed
(`Mid`), and the potential of the key is its deposit. A new encoding is uniform. If it is not
valid, the search goes on and the deposit stays. If it is valid, it is the first valid encoding
of the key, uniform among the valid ones, and the potential of the key becomes the indicator
that the random oracle gave it under the address of the encodings of the key: on average over
the valid encodings this is the deposit (`average_search_le`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.Proof.Sim

open Sphincs.Proof Sphincs.Proof.Hidden

variable {κ : Type} {R : κ → Type} {σ : Type} [DecidableEq κ]

/-- The reveals of a list leave the values at the other coordinates. -/
theorem revealAllT_known_of_not_mem (T : ∀ c, R c) (cs : List κ) (hs : Hidden.State κ R σ)
    {c : κ} (hc : c ∉ cs) : (revealAllT T cs hs).known c = hs.known c := by
  rcases hk : hs.known c with _ | r
  · rcases hk' : (revealAllT T cs hs).known c with _ | r'
    · rfl
    · rcases isSome_known_revealAllT T cs hs c (by rw [hk']; rfl) with h | h
      · rw [hk] at h
        exact absurd h (by simp)
      · exact absurd h hc
  · exact knownLE_revealAllT T cs hs c r hk

end Sphincs.Proof.Sim

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser Sphincs.Cover

/-- **A sequence of programs does not raise a potential** that none of them raises in
expectation, from the states of an invariant that each of them keeps. -/
theorem expectedValue_simulateQ_sequenceFin_le {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop) (Φ : σ → ℝ≥0∞) :
    ∀ (n : ℕ) (X : Fin n → OracleComp spec α),
      (∀ i s, I s → ∀ w ∈ support ((simulateQ impl (X i)).run s), I w.2) →
      (∀ i s, I s → expectedValue ((simulateQ impl (X i)).run s) (fun w => Φ w.2) ≤ Φ s) →
      ∀ s, I s →
        expectedValue ((simulateQ impl (sequenceFin n X)).run s) (fun w => Φ w.2) ≤ Φ s
  | 0, X, _, _, s, _ => by
    rw [LeanSphincs.sequenceFin, simulateQ_pure, StateT.run_pure, expectedValue_pure]
  | n + 1, X, hI, hΦ, s, hs => by
    rw [LeanSphincs.sequenceFin]
    simp only [simulateQ_bind, StateT.run_bind, expectedValue_bind, simulateQ_pure,
      StateT.run_pure, expectedValue_pure]
    refine (expectedValue_mono_of_support fun w hw => ?_).trans (hΦ 0 s hs)
    exact expectedValue_simulateQ_sequenceFin_le impl I Φ n (fun i => X i.succ)
      (fun i => hI i.succ) (fun i => hΦ i.succ) w.2 (hI 0 s hs w hw)

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}
  {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}
  {known : ∀ c, Option ((hypertree hp S).Val N c)} {base : Eager.Cache Bytes HashOutput}
  {u : Fin N} {key : KeyAt p}

/-! ## The search of a counter, in the middle -/

/-- **The search of the counter of a key is at the counter `k`, for the first time**: the
encodings with smaller counters are revealed and not valid, the others are not revealed. -/
structure Mid (known : ∀ c, Option ((hypertree hp S).Val N c)) (u : Fin N) (key : KeyAt p)
    (k : ℕ) : Prop where
  below : ∀ k' < k, ∃ d' : Digest,
    known (encC u key (BitVec.ofNat 32 k')) = some d' ∧ validDigits p d' = none
  above : ∀ k', k ≤ k' → k' < 2 ^ 32 → known (encC u key (BitVec.ofNat 32 k')) = none

theorem encC_ofNat_ne {k k' : ℕ} (hk : k < 2 ^ 32) (hk' : k' < 2 ^ 32) (hne : k' ≠ k) :
    encC (hp := hp) (S := S) u key (BitVec.ofNat 32 k') ≠ encC u key (BitVec.ofNat 32 k) :=
  fun h => hne (by
    have h3 := congrArg BitVec.toNat (encC_inj h).2.2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hk] at h3
    exact h3)

/-- In the middle of its first search a key has no first valid encoding. -/
theorem Mid.not_firstValid {k : ℕ} (h : Mid known u key k) :
    ¬ ∃ c d, FirstValid known u key c d := by
  rintro ⟨c, d, hfv⟩
  rcases Nat.lt_or_ge c.toNat k with hlt | hge
  · obtain ⟨d', hd', hinv⟩ := h.below c.toNat hlt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hfv.1] at hd'
    have hval := hfv.2.1
    rw [Option.some.inj hd', hinv] at hval
    exact absurd hval (by simp)
  · have hnone := h.above c.toNat hge c.isLt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hfv.1] at hnone
    exact absurd hnone (by simp)

/-- A new encoding that is not valid: the search is at the next counter. -/
theorem Mid.update_invalid {k : ℕ} (h : Mid known u key k) (hk : k < 2 ^ 32) {v : Digest}
    (hv : validDigits p v = none) :
    Mid (Function.update known (encC u key (BitVec.ofNat 32 k)) (some v)) u key (k + 1) := by
  refine ⟨fun k' hk' => ?_, fun k' hk' hk'' => ?_⟩
  · by_cases hkk : k' = k
    · subst hkk
      exact ⟨v, Function.update_self _ _ _, hv⟩
    · obtain ⟨d', hd', hinv⟩ := h.below k' (by omega)
      exact ⟨d', by rw [Function.update_of_ne (encC_ofNat_ne hk (by omega) hkk)]; exact hd', hinv⟩
  · rw [Function.update_of_ne (encC_ofNat_ne hk hk'' (by omega))]
    exact h.above k' (by omega) hk''

/-- A new encoding that is valid is the first valid encoding of the key. -/
theorem Mid.firstValid_update {k : ℕ} (h : Mid known u key k) (hk : k < 2 ^ 32) {v : Digest}
    (hv : (validDigits p v).isSome = true) :
    FirstValid (Function.update known (encC u key (BitVec.ofNat 32 k)) (some v)) u key
      (BitVec.ofNat 32 k) v := by
  refine ⟨Function.update_self _ _ _, hv, fun k' hk' => ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hk'
  obtain ⟨d', hd', hinv⟩ := h.below k' hk'
  exact ⟨d', by
    rw [Function.update_of_ne (encC_ofNat_ne hk (by omega) (by omega))]; exact hd', hinv⟩

/-- A new first valid encoding collides only with an answer of the random oracle. -/
theorem Mid.keyColl_update {k : ℕ} (h : Mid known u key k) (hk : k < 2 ^ 32) {v : Digest}
    (hv : (validDigits p v).isSome = true)
    (hcoll : KeyColl pk (Function.update known (encC u key (BitVec.ofNat 32 k)) (some v)) base
      u key) : Hit pk base u key v := by
  obtain ⟨c₁, d₁, hfv₁, hc⟩ := hcoll
  obtain ⟨hc₁, hd₁⟩ := hfv₁.unique (h.firstValid_update hk hv)
  rw [hc₁, hd₁] at hc
  rcases hc with ⟨c', hc', hk'⟩ | hhit
  · exfalso
    rw [Function.update_of_ne (fun h => hc' (encC_inj h).2.2)] at hk'
    rcases Nat.lt_or_ge c'.toNat k with hlt | hge
    · obtain ⟨d', hd', hinv⟩ := h.below c'.toNat hlt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk'] at hd'
      rw [Option.some.inj hd', hinv] at hv
      exact absurd hv (by simp)
    · have hnone := h.above c'.toNat hge c'.isLt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk'] at hnone
      exact absurd hnone (by simp)
  · exact hhit

/-! ## The potential of a key and of the others -/

/-- The potential: that of a key and that of the others. -/
theorem encPot_eq_add_rest (pk : Fin N → PublicKey)
    (known : ∀ c, Option ((hypertree hp S).Val N c)) (base : Eager.Cache Bytes HashOutput)
    (u : Fin N) (key : KeyAt p) :
    encPot pk known base = keyPot pk known base u key +
      ∑ uk ∈ Finset.univ.erase (u, key), keyPot pk known base uk.1 uk.2 :=
  (Finset.add_sum_erase Finset.univ (fun uk : Fin N × KeyAt p => keyPot pk known base uk.1 uk.2)
    (Finset.mem_univ (u, key))).symm

/-- A new encoding of a key changes the potential of this key only. -/
theorem encPot_update_eq (pk : Fin N → PublicKey)
    (known : ∀ c, Option ((hypertree hp S).Val N c)) (base : Eager.Cache Bytes HashOutput)
    (u : Fin N) (key : KeyAt p) (c₀ : Counter) (v : Digest) :
    encPot pk (Function.update known (encC u key c₀) (some v)) base =
      keyPot pk (Function.update known (encC u key c₀) (some v)) base u key +
        ∑ uk ∈ Finset.univ.erase (u, key), keyPot pk known base uk.1 uk.2 := by
  rw [encPot_eq_add_rest pk _ base u key]
  refine congrArg _ (Finset.sum_congr rfl fun uk huk => keyPot_congr (fun c' => ?_) fun _ _ => rfl)
  refine Function.update_of_ne (fun h => Finset.ne_of_mem_erase huk ?_) _ _
  obtain ⟨h1, h2, -⟩ := encC_inj h
  exact Prod.ext h1 h2

/-- **The first valid encoding of a key is uniform among the valid ones**: a uniform encoding
that, if valid, counts as a collision when the random oracle gave it under the address of the
encodings of the key, and that otherwise leaves the deposit, is worth the deposit. -/
theorem average_search_le (pk : Fin N → PublicKey) (base : Eager.Cache Bytes HashOutput)
    (u : Fin N) (key : KeyAt p) :
    average (fun v : Digest => if v ∈ validSet p
      then (open Classical in if Hit pk base u key v then (1 : ℝ≥0∞) else 0)
      else deposit pk base u key) ≤ deposit pk base u key := by
  classical
  have h1 : (Finset.univ.filter fun d : Digest => d ∈ validSet p) = validSet p := by
    ext d
    simp
  have h2 : (Finset.univ.filter fun d : Digest => ¬ d ∈ validSet p) = (validSet p)ᶜ := by
    ext d
    simp
  unfold average
  refine ENNReal.div_le_of_le_mul ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_boole, nsmul_eq_mul, h1, h2,
    Finset.card_compl]
  by_cases hV : (validSet p).card = 0
  · have hempty : validSet p = ∅ := Finset.card_eq_zero.mp hV
    have hD : deposit pk base u key = 0 := by
      unfold deposit
      rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    simp only [hD, hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
      zero_mul, add_zero, le_refl]
  · have hVM : (validSet p).card ≤ Fintype.card Digest := Finset.card_le_univ _
    have hmul : ((validSet p).card : ℝ≥0∞) * deposit pk base u key =
        (((validSet p).filter fun d => Hit pk base u key d).card : ℝ≥0∞) := by
      unfold deposit
      exact ENNReal.mul_div_cancel (by exact_mod_cast hV) (ENNReal.natCast_ne_top _)
    rw [← hmul, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hVM, mul_comm]

/-! ## The search of a counter -/

/-- A reveal of a half that was not revealed: a uniform value. -/
theorem expectedValue_revealHalf_none {b : (hypertree hp S).Node N} {h : Fin 2}
    {z : SimState hp S N} (hc : z.2.known (Layout.halfC b h) = none)
    (f : Digest × SimState hp S N → ℝ≥0∞) :
    expectedValue ((simulateQ (lazySim (keyGraph hp S N)) (revealHalf b h)).run z) f =
      average fun r : Digest => f (r, z.1,
        { z.2 with known := Function.update z.2.known (Layout.halfC b h) (some r) }) := by
  have hl : simulateQ (lazySim (keyGraph hp S N)) (revealHalf b h) =
      lazyReveal (keyGraph hp S N) (Layout.halfC b h) := simulateQ_spec_query _ _
  exact (congrArg (fun X => expectedValue (X.run z) f) hl).trans
    (expectedValue_lazyReveal_none _ hc f)

/-- A reveal of a half that was revealed: its value. -/
theorem run_revealHalf_some {b : (hypertree hp S).Node N} {h : Fin 2} {z : SimState hp S N}
    {r : Digest} (hc : z.2.known (Layout.halfC b h) = some r) :
    (simulateQ (lazySim (keyGraph hp S N)) (revealHalf b h)).run z = pure (r, z.1, z.2) := by
  have hl : simulateQ (lazySim (keyGraph hp S N)) (revealHalf b h) =
      lazyReveal (keyGraph hp S N) (Layout.halfC b h) := simulateQ_spec_query _ _
  exact (congrArg (fun X => X.run z) hl).trans (lazyReveal_run_some _ hc)

/-- The search of the counter of a key at the counter `k`: for the first time, or again after a
search that found a counter not below `k`, or again after a search that found none. -/
def SearchAt (known : ∀ c, Option ((hypertree hp S).Val N c)) (u : Fin N) (key : KeyAt p)
    (k : ℕ) : Prop :=
  Mid known u key k ∨ (∃ c d, FirstValid known u key c d ∧ k ≤ c.toNat) ∨
    ∀ k' < WotsC.counterLimit, ∃ d' : Digest,
      known (encC u key (BitVec.ofNat 32 k')) = some d' ∧ validDigits p d' = none

/-- **The search of a counter does not raise the potential** in expectation. -/
theorem expectedValue_encPot_revealSearch_le (pk : Fin N → PublicKey) (u : Fin N)
    (key : KeyAt p) : ∀ (attempts k : ℕ) (z : SimState hp S N),
      k + attempts ≤ WotsC.counterLimit → SearchAt z.2.known u key k →
      expectedValue ((simulateQ (lazySim (keyGraph hp S N))
          (revealSearch u key attempts k)).run z)
        (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base
  | 0, k, z, _, _ => by
    rw [revealSearch, simulateQ_pure, StateT.run_pure, expectedValue_pure]
  | attempts + 1, k, z, hk, hs => by
    have hlim : WotsC.counterLimit = 2 ^ 32 := rfl
    have hk' : k < 2 ^ 32 := by omega
    rw [revealSearch, simulateQ_bind, StateT.run_bind, expectedValue_bind]
    rcases hs with hmid | ⟨c, d, hfv, hkc⟩ | hall
    · -- the encoding is new: a uniform value
      have hnone := hmid.above k le_rfl hk'
      rw [expectedValue_revealHalf_none hnone]
      have hD : keyPot pk z.2.known z.2.base u key = deposit pk z.2.base u key := by
        unfold keyPot
        rw [if_neg hmid.not_firstValid]
      rw [encPot_eq_add_rest pk z.2.known z.2.base u key, hD]
      refine (average_mono (g := fun v : Digest =>
        (if v ∈ validSet p
          then (open Classical in if Hit pk z.2.base u key v then (1 : ℝ≥0∞) else 0)
          else deposit pk z.2.base u key) +
        ∑ uk ∈ Finset.univ.erase (u, key), keyPot pk z.2.known z.2.base uk.1 uk.2)
        fun v => ?_).trans ?_
      · dsimp only
        cases hv : validDigits p v with
        | some digit =>
          have hvalid : (validDigits p v).isSome = true := by rw [hv]; rfl
          have hex : ∃ c d, FirstValid
              (Function.update z.2.known (encC u key (BitVec.ofNat 32 k)) (some v)) u key c d :=
            ⟨_, _, hmid.firstValid_update hk' hvalid⟩
          dsimp only
          rw [simulateQ_pure, StateT.run_pure, expectedValue_pure]
          dsimp only
          rw [if_pos (mem_validSet.mpr hvalid), encPot_update_eq]
          refine add_le_add ?_ le_rfl
          unfold keyPot
          rw [if_pos hex]
          classical
          by_cases hcoll : KeyColl pk
              (Function.update z.2.known (encC u key (BitVec.ofNat 32 k)) (some v)) z.2.base u key
          · rw [if_pos hcoll, if_pos (hmid.keyColl_update hk' hvalid hcoll)]
          · rw [if_neg hcoll]
            exact zero_le
        | none =>
          have hnotvalid : v ∉ validSet p := by
            rw [mem_validSet, hv]
            simp
          have hmid' := hmid.update_invalid hk' hv
          dsimp only
          refine (expectedValue_encPot_revealSearch_le pk u key attempts (k + 1)
            (z.1, { z.2 with known :=
              Function.update z.2.known (encC u key (BitVec.ofNat 32 k)) (some v) })
            (by omega) (Or.inl hmid')).trans ?_
          rw [if_neg hnotvalid]
          dsimp only
          rw [encPot_update_eq]
          refine add_le_add (le_of_eq ?_) le_rfl
          unfold keyPot
          rw [if_neg hmid'.not_firstValid]
      · rw [average_add, average_const]
        exact add_le_add (average_search_le pk z.2.base u key) le_rfl
    · -- the search was made, and found a counter
      obtain ⟨d₀, hd₀, hnext⟩ : ∃ d₀ : Digest,
          z.2.known (encC u key (BitVec.ofNat 32 k)) = some d₀ ∧
            (validDigits p d₀ = none → k + 1 ≤ c.toNat) := by
        rcases Nat.lt_or_ge k c.toNat with hlt | hge
        · obtain ⟨d', hd', -⟩ := hfv.2.2 k hlt
          exact ⟨d', hd', fun _ => hlt⟩
        · have hkc' : k = c.toNat := le_antisymm hkc hge
          refine ⟨d, ?_, fun hinv => ?_⟩
          · rw [hkc', BitVec.ofNat_toNat, BitVec.setWidth_eq]
            exact hfv.1
          · have hval := hfv.2.1
            rw [hinv] at hval
            exact absurd hval (by simp)
      rw [run_revealHalf_some hd₀, expectedValue_pure]
      dsimp only
      cases hv : validDigits p d₀ with
      | some digit =>
        simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure, le_refl]
      | none =>
        dsimp only
        exact expectedValue_encPot_revealSearch_le pk u key attempts (k + 1) z (by omega)
          (Or.inr (Or.inl ⟨c, d, hfv, hnext hv⟩))
    · -- the search was made, and found no counter
      obtain ⟨d₀, hd₀, hinv⟩ := hall k (by omega)
      rw [run_revealHalf_some hd₀, expectedValue_pure]
      dsimp only
      rw [hinv]
      dsimp only
      exact expectedValue_encPot_revealSearch_le pk u key attempts (k + 1) z (by omega)
        (Or.inr (Or.inr hall))

/-! ## Between the searches -/

/-- Every key with a revealed encoding has its search over. -/
def EncOrdered (known : ∀ c, Option ((hypertree hp S).Val N c)) : Prop :=
  ∀ (u : Fin N) (key : KeyAt p) (c : Counter),
    (known (encC u key c)).isSome = true → Searched known u key

/-- Between the searches, a search starts for the first time or was made. -/
theorem EncOrdered.searchAt (h : EncOrdered known) (u : Fin N) (key : KeyAt p) :
    SearchAt known u key 0 := by
  by_cases hs : Searched known u key
  · rcases hs with ⟨c, d, hfv⟩ | hall
    · exact Or.inr (Or.inl ⟨c, d, hfv, Nat.zero_le _⟩)
    · exact Or.inr (Or.inr hall)
  · refine Or.inl ⟨fun k' hk' => absurd hk' (Nat.not_lt_zero _), fun k' _ _ => ?_⟩
    by_contra hne
    exact hs (h u key _ (Option.isSome_iff_ne_none.mpr hne))

/-- A search leaves every key with a revealed encoding searched. -/
theorem EncOrdered.search {z : SimState hp S N} (h : EncOrdered z.2.known) {u : Fin N}
    {key : KeyAt p} {w : Option (Counter × (Fin p.chains → ℕ)) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (revealSearch u key WotsC.counterLimit 0)).run z)) : EncOrdered w.2.2.known := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hw₁ := (lazyAsTable_revealSearch u key WotsC.counterLimit 0).eq_of_revealsT hw hT₁
    (revealsT_revealSearch u key WotsC.counterLimit 0)
  have hst : w.2.2 = revealAllT T₁ (searchCoords T₁ u key WotsC.counterLimit 0) z.2 :=
    congrArg (fun a => a.2.2) hw₁
  intro u' key' c hc
  have hc' := hc
  rw [hst] at hc'
  rcases isSome_known_revealAllT T₁ _ _ _ hc' with hold | hmem
  · exact (h u' key' c hold).mono hle
  · obtain ⟨k, hk⟩ := of_mem_searchCoords T₁ u key _ _ _ hmem
    obtain ⟨rfl, rfl, -⟩ := encC_inj hk
    refine searched_of_searchCoords (T := T₁) fun c' hc' => ?_
    rw [hst]
    exact revealAllT_known_of_mem (hT₁.of_le hle) hc'

/-! ## The tail of a signature -/

/-- **After its searches the tail of a signature reveals no encoding.** -/
theorem enc_known_of_mem_revealTail {u : Fin N} {index : Fin (2 ^ p.totalHeight)}
    {selected : F.Selection} {z : SimState hp S N}
    {z' : (Fin p.layers → Option (Counter × (Fin p.chains → ℕ))) × SimState hp S N}
    {w : Tail p F × SimState hp S N}
    (hz' : z' ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (sequenceFin p.layers fun j =>
      revealSearch u (keyOn index.val index.isLt j) WotsC.counterLimit 0)).run z))
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (revealTail hF u index selected)).run z))
    (hle : KnownLE z'.2.2.known w.2.2.known) :
    (∀ (u' : Fin N) (key : KeyAt p) (c : Counter),
      w.2.2.known (encC u' key c) = z'.2.2.known (encC u' key c)) ∧
      w.2.2.base = z'.2.2.base := by
  obtain ⟨T, hT⟩ : ∃ T : (hypertree hp S).Table N, KnownT T w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hst : w.2.2 = revealAllT T (tailCoords hF T u index selected) z.2 :=
    congrArg (fun a => a.2.2) (of_mem_lazy_revealTail hw hT)
  have hz₁ := (LazyAsTable.sequenceFin _ fun j => lazyAsTable_revealSearch u
      (keyOn index.val index.isLt j) WotsC.counterLimit 0).eq_of_revealsT hz' (hT.of_le hle)
    (RevealsT.sequenceFin _ fun j => revealsT_revealSearch u
      (keyOn index.val index.isLt j) WotsC.counterLimit 0)
  have hst' : z'.2.2 = revealAllT T (List.ofFn fun j : Fin p.layers =>
      searchCoords T u (keyOn index.val index.isLt j) WotsC.counterLimit 0).flatten z.2 :=
    congrArg (fun a => a.2.2) hz₁
  have hTz : KnownT T z.2.known := by
    have hzz' := knownLE_revealAllT T (List.ofFn fun j : Fin p.layers =>
      searchCoords T u (keyOn index.val index.isLt j) WotsC.counterLimit 0).flatten z.2
    rw [← hst'] at hzz'
    exact (hT.of_le hle).of_le hzz'
  refine ⟨fun u' key c => ?_, by rw [hst, hst', revealAllT_base, revealAllT_base]⟩
  rcases hk : z'.2.2.known (encC u' key c) with _ | r
  · rcases hk' : w.2.2.known (encC u' key c) with _ | r'
    · rfl
    · exfalso
      have hsome : ((revealAllT T (tailCoords hF T u index selected) z.2).known
          (encC u' key c)).isSome = true := by
        rw [← hst, hk']
        rfl
      have hz'some : (z'.2.2.known (encC u' key c)).isSome = true := by
        rw [hst']
        rcases isSome_known_revealAllT T _ _ _ hsome with hold | hmem
        · exact (knownLE_revealAllT T _ z.2).isSome hold
        · rw [revealAllT_known_of_mem hTz (enc_mem_search_of_mem_tailCoords hmem)]
          rfl
      rw [hk] at hz'some
      exact absurd hz'some (by simp)
  · exact hle _ r hk

/-- **The tail of a signature does not raise the potential** in expectation. -/
theorem expectedValue_encPot_revealTail_le {z : SimState hp S N} (hord : EncOrdered z.2.known)
    (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    expectedValue ((simulateQ (lazySim (keyGraph hp S N))
        (revealTail hF u index selected)).run z)
      (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base := by
  unfold revealTail
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine (expectedValue_mono_of_support fun z' hz' =>
    expectedValue_le_of_support (c := encPot pk z'.2.2.known z'.2.2.base) fun w hw => ?_).trans ?_
  · have hwhole : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
        (revealTail hF u index selected)).run z) := by
      unfold revealTail
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      exact ⟨z', hz', hw⟩
    obtain ⟨hk, hb⟩ := enc_known_of_mem_revealTail hz' hwhole
      (knownLE_of_mem_simulateQ_lazySim _ _ hw)
    exact (encPot_congr hk fun _ _ _ _ => by rw [hb]).le
  · exact expectedValue_simulateQ_sequenceFin_le (lazySim (keyGraph hp S N))
      (fun s : SimState hp S N => EncOrdered s.2.known)
      (fun s : SimState hp S N => encPot pk s.2.known s.2.base) _ _
      (fun j s hs w hw => hs.search hw)
      (fun j s hs => expectedValue_encPot_revealSearch_le pk u _ _ _ s (Nat.zero_add _).le
        (hs.searchAt u _)) z hord

/-! ## A signature -/

/-- The walk of the randomizers of a message leaves the potential. -/
theorem encPot_of_mem_revealWalk {u : Fin N} {message : Message} {z : SimState hp S N}
    {w : (Digest × Digest) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message)).run z)) :
    encPot pk w.2.2.known w.2.2.base = encPot pk z.2.known z.2.base := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hst : w.2.2 = revealAllT T₁ (walkCoords u message) z.2 :=
    congrArg (fun a => a.2.2) (of_mem_lazy_revealWalk hw hT₁)
  refine encPot_congr (fun u' key c => ?_) fun _ _ _ _ => by rw [hst, revealAllT_base]
  rw [hst]
  refine revealAllT_known_of_not_mem T₁ _ _ fun hmem => ?_
  unfold walkCoords at hmem
  simp only [List.append_nil, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with h' | h' <;> cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h')).1).2

variable {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}

/-- **A signature does not raise the potential** in expectation. -/
theorem expectedValue_encPot_signVia_le {z : SimState hp S N} (h : KInv hG pk O z) (u : Fin N)
    (message : Message) :
    expectedValue ((simulateQ (lazyGame hF) (signVia hp (pk u) u message)).run z)
      (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base := by
  unfold LeanSphincs.signVia
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  have hwalk : simulateQ (lazyGame (hp := hp) hF) (askWalk u message) =
      simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message) := simulateQ_spec_query _ _
  rw [hwalk]
  -- the walk of the randomizers
  refine expectedValue_le_of_support fun r1 hr1 => ?_
  have h1 := h.walk u message hr1
  rw [← encPot_of_mem_revealWalk (pk := pk) hr1]
  -- the search for a randomizer
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine expectedValue_le_of_support fun r2 hr2 => ?_
  obtain ⟨h2, -, -⟩ := h1.trace (agrees_grind p _ _ _ _ _) hr2
  have hf2 := digestFrame_of_mem_liftWorld (agrees_grind p _ _ _ _ _)
    (fun H input hin => isDigestInput_of_mem_log_grind _ _ _ _ _ _ hin) hr2
  rw [← encPot_of_digestFrame (pk := pk) hf2]
  obtain ⟨found, z2⟩ := r2
  cases found with
  | none =>
    dsimp only
    rw [simulateQ_pure, StateT.run_pure, expectedValue_pure]
  | some randomizer =>
    dsimp only
    -- the digest
    rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
    refine expectedValue_le_of_support fun r3 hr3 => ?_
    obtain ⟨h3, -, -⟩ := h2.trace (MessageDigest.agrees_digest p F _ _ _) hr3
    have hf3 := digestFrame_of_mem_liftWorld (MessageDigest.agrees_digest p F _ _ _)
      (fun H input hin => isDigestInput_of_mem_log_digest _ _ _ _ hin) hr3
    rw [← encPot_of_digestFrame (pk := pk) hf3]
    -- the tail
    rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
    have htail : simulateQ (lazyGame (hp := hp) hF) (askTail u
        ⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩
        (MessageDigest.selection p F r3.1)) =
        simulateQ (lazySim (keyGraph hp S N)) (revealTail hF u
          ⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩
          (MessageDigest.selection p F r3.1)) :=
      simulateQ_spec_query _ _
    rw [htail]
    simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
    exact expectedValue_encPot_revealTail_le h3.enc u _ _

/-! ## The game -/

/-- The potential of the collisions with signed encodings in the game: the potential, and what
the hash calls that the adversary still has can add. -/
noncomputable def encGamePot (pk : Fin N → PublicKey) (qH : ℕ)
    (s : GameState p F N × SimState hp S N) : ℝ≥0∞ :=
  encPot pk s.2.2.known s.2.2.base + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)

theorem encGamePot_step (qH r : ℕ) :
    ∀ t (s : GameState p F N × SimState hp S N), LInv hG pk s →
      expectedValue ((lazyStack hF qH r pk t).run s) (fun w => encGamePot pk qH w.2) ≤
        encGamePot pk qH s := by
  refine expectedValue_lazyStack_le qH r (encGamePot pk qH) (fun x g z h hlt => ?_)
    (fun g z _ => le_rfl)
    (fun request g z h _ _ => ?_)
  · change expectedValue _ (fun w : HashOutput × SimState hp S N =>
        encPot pk w.2.2.known w.2.2.base +
        ((qH - (g.hashes + 1) : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)) ≤
      encPot pk z.2.known z.2.base + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)
    rw [expectedValue_add, budget_succ hlt, ← add_assoc, add_right_comm]
    exact add_le_add (expectedValue_encPot_lazyHash_le h x)
      (expectedValue_le_of_le _ fun _ => le_rfl)
  · change expectedValue _ (fun w : Option (Signature p F × Fin (2 ^ p.totalHeight) ×
          F.Selection) × SimState hp S N =>
        encPot pk w.2.2.known w.2.2.base + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)) ≤
      encPot pk z.2.known z.2.base + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 128)
    rw [expectedValue_add]
    exact add_le_add (expectedValue_encPot_signVia_le h request.user request.message)
      (expectedValue_le_of_le _ fun _ => le_rfl)

/-- **The collisions with signed encodings in the game**: their probability is at most the
potential at the start and `sharing pk / 2^128` per hash call of the adversary and of the
verification. -/
theorem expectedValue_encColl_le (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    {z : SimState hp S N} (hz : KInv hG pk [] z) :
    expectedValue ((simulateQ (lazyGame hF) (play hp qH r adversary pk)).run z)
        (fun b => open Classical in if EncColl b.2.2.known b.2.2.base then 1 else 0) ≤
      encPot pk z.2.known z.2.base + (qH : ℝ≥0∞) * (sharing pk / 2 ^ 128) :=
  expectedValue_lazy_play_le qH r adversary (encGamePot pk qH) (encGamePot_step qH r) hz _
    fun _ _ _ hs => (indicator_encColl_le hs.params).trans le_self_add

/-! ## The start -/

omit hF Snd hG in
/-- Without a revealed encoding and without an answer of the random oracle, the potential is
zero. -/
theorem encPot_eq_zero (pk : Fin N → PublicKey)
    (hk : ∀ (u : Fin N) (key : KeyAt p) (c : Counter), known (encC u key c) = none)
    (hb : ∀ x, base x = none) : encPot pk known base = 0 := by
  unfold encPot
  refine Finset.sum_eq_zero fun uk _ => ?_
  have hnf : ¬ ∃ c d, FirstValid known uk.1 uk.2 c d := by
    rintro ⟨c, d, hfv⟩
    have h1 := hfv.1
    rw [hk] at h1
    exact absurd h1 (by simp)
  have hcard : ∀ inst : DecidablePred fun d => Hit pk base uk.1 uk.2 d,
      ((validSet p).filter fun d => Hit pk base uk.1 uk.2 d).card = 0 := fun inst =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun d _ => by
      rintro ⟨payload, y, -, hy, -⟩
      rw [hb] at hy
      exact absurd hy (by simp))
  unfold keyPot
  rw [if_neg hnf]
  unfold deposit
  rw [hcard, Nat.cast_zero, ENNReal.zero_div]

omit hF Snd hG in
/-- Without a revealed encoding, no signed encoding has a collision. -/
theorem not_encColl_of_none
    (hk : ∀ (u : Fin N) (key : KeyAt p) (c : Counter), known (encC u key c) = none) :
    ¬ EncColl known base := by
  rintro ⟨u, key, c, d, hfv, -⟩
  have h1 := hfv.1
  rw [hk] at h1
  exact absurd h1 (by simp)

omit hF Snd hG in
/-- **Once the public keys are revealed**, no encoding is revealed and the random oracle gave
no answer. -/
theorem enc_none_start {w : (Fin N → PublicKey) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (sequenceFin N fun u => revealPublicKey u)).run
        ((State.init : State Bytes HashOutput), Hidden.State.init ∅))) :
    (∀ (u : Fin N) (key : KeyAt p) (c : Counter), w.2.2.known (encC u key c) = none) ∧
      ∀ x, w.2.2.base x = none := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ w.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have hst : w.2.2 = revealAllT T₁ (List.ofFn fun u => pkCoords T₁ u).flatten
      (Hidden.State.init ∅) := congrArg (fun a => a.2.2) (of_mem_lazy_publicKeys hw hT₁)
  refine ⟨fun u key c => ?_, fun x => ?_⟩
  · rw [hst, revealAllT_known_of_not_mem]
    · rfl
    · intro hmem
      obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hmem
      obtain ⟨u', rfl⟩ := List.mem_ofFn.mp hcs
      unfold pkCoords at hc
      rw [List.append_nil, List.mem_append, List.mem_singleton] at hc
      rcases hc with h' | h'
      · cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h')).1).2
      · exact spineAtom_ne_enc _ _ _ _ _ (enc_of_mem_atomCoords h')
  · rw [hst, revealAllT_base]
    rfl

end Sphincs.LeanSphincs
