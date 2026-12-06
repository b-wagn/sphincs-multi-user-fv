import Sphincs.Proof.Reduction.Layout
import Sphincs.Proof.Simulator.LazyReveal
import Sphincs.Proof.Simulator.Build

/-!
# A hash call under the lazy table

When the parameters of the users are revealed, a hash call under the simulator with the lazy
table is cheap: every user whose parameter the input names has at most one node that can hash
it. Two users may have the same parameter; at most `sharing pk` users have one parameter, one
more than the number of pairs of users with the same parameter. So the guesses of one call cost
at most `2 N / 2^256 + 2 · sharing pk / 2^128`, and a fresh answer meets a target with
probability at most `sharing pk / 2^128`.

A call of the message digest is the input of no node and aims at nothing: it is a call to the
random oracle and nothing else.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden

/-! ## Sums with one term -/

/-- A sum of terms of which at most one is not zero is at most a bound on the terms. -/
theorem sum_le_of_unique {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (hle : ∀ b, f b ≤ c) (huniq : ∀ b b', f b ≠ 0 → f b' ≠ 0 → b = b') : ∑ b, f b ≤ c := by
  classical
  by_cases h : ∃ b, f b ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single b (fun b' _ hne => by
      by_contra h0
      exact hne (huniq b' b h0 hb)) (fun h => absurd (Finset.mem_univ b) h)]
    exact hle b
  · simp only [ne_eq, not_exists, not_not] at h
    simp [h]

/-- An average of a finite sum is the sum of the averages. -/
theorem average_sum_finset {α ι : Type} [Fintype α] (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    average (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, average (g i) := by
  simp only [average, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

/-! ## Users with the same parameter -/

/-- The number of pairs of users with the same parameter. -/
def sharedPairs {N : ℕ} (pk : Fin N → PublicKey) : ℕ :=
  (Finset.univ.filter fun q : Fin N × Fin N =>
    q.1 < q.2 ∧ (pk q.1).parameter = (pk q.2).parameter).card

/-- One more than the number of pairs of users with the same parameter: at most this many users
have one parameter (`card_parameter_le`). It is `1` when no two users have the same
parameter. -/
def sharing {N : ℕ} (pk : Fin N → PublicKey) : ℕ := 1 + sharedPairs pk

/-- At most `sharing pk` users have a given parameter. -/
theorem card_parameter_le {N : ℕ} (pk : Fin N → PublicKey) (P : Digest) :
    (Finset.univ.filter fun u => (pk u).parameter = P).card ≤ sharing pk := by
  classical
  rcases (Finset.univ.filter fun u => (pk u).parameter = P).eq_empty_or_nonempty with h | h
  · rw [h]
    exact Nat.zero_le _
  · have hmin := Finset.min'_mem _ h
    have hcard : ((Finset.univ.filter fun u => (pk u).parameter = P).erase
        (Finset.min' _ h)).card ≤ sharedPairs pk := by
      refine Finset.card_le_card_of_injOn (fun v => (Finset.min' _ h, v)) (fun v hv => ?_)
        fun v _ v' _ hvv' => (Prod.mk.inj hvv').2
      have hv' := Finset.mem_erase.mp (Finset.mem_coe.mp hv)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (Finset.min'_le _ v hv'.2) (Ne.symm hv'.1), ?_⟩)
      exact (Finset.mem_filter.mp hmin).2.trans (Finset.mem_filter.mp hv'.2).2.symm
    rw [Finset.card_erase_of_mem hmin] at hcard
    unfold sharing
    omega

theorem sharing_cast {N : ℕ} (pk : Fin N → PublicKey) :
    (sharing pk : ℝ≥0∞) = 1 + sharedPairs pk := by
  rw [sharing, Nat.cast_add, Nat.cast_one]

/-- The pairs of users with the same parameter, counted one by one. -/
theorem sharedPairs_cast {N : ℕ} (pk : Fin N → PublicKey) :
    (sharedPairs pk : ℝ≥0∞) = ∑ v : Fin N, ∑ u : Fin N,
      if u < v ∧ (pk u).parameter = (pk v).parameter then 1 else 0 := by
  unfold sharedPairs
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type_right]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem one_div_le_sharing_div {N : ℕ} (pk : Fin N → PublicKey) :
    (1 : ℝ≥0∞) / 2 ^ 128 ≤ sharing pk / 2 ^ 128 :=
  ENNReal.div_le_div_right (Nat.one_le_cast.mpr (Nat.le_add_right 1 (sharedPairs pk))) _

/-- A sum over things of the users whose terms that are not zero belong to users with one
parameter, at most one for each user. -/
theorem sum_le_sharing {N : ℕ} {β : Type} [Fintype β] (pk : Fin N → PublicKey)
    (f : Fin N × β → ℝ≥0∞) (c : ℝ≥0∞)
    (hle : ∀ b, f b ≤ c)
    (hpar : ∀ b b', f b ≠ 0 → f b' ≠ 0 →
      (pk b.1).parameter = (pk b'.1).parameter ∧ (b.1 = b'.1 → b = b')) :
    ∑ b, f b ≤ sharing pk * c := by
  classical
  by_cases h0 : ∃ b₀, f b₀ ≠ 0
  · obtain ⟨b₀, hb₀⟩ := h0
    have hsum : ∑ b, f b = ∑ b ∈ Finset.univ.filter (fun b => f b ≠ 0), f b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : f b = 0
      · rw [if_neg (not_not.mpr hb), hb]
      · rw [if_pos hb]
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ c fun b _ => hle b).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul' (Nat.cast_le.mpr ((Finset.card_le_card_of_injOn (fun b => b.1)
      (fun b hb => ?_) fun b hb b' hb' hbb' => ?_).trans
        (card_parameter_le pk (pk b₀.1).parameter))) le_rfl
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hpar b b₀ (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 hb₀).1⟩)
    · exact (hpar b b' (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hb')).2).2 hbb'
  · simp only [ne_eq, not_exists, not_not] at h0
    simp [h0]

namespace Layout

variable {L : Layout} {N : ℕ}

/-! ## Calls of the message digest -/

/-- A call of the message digest claims nothing. -/
theorem claims_digestInput (pk : PublicKey) (message : Message) (call : ℕ) (randomizer : Digest) :
    (L.builder N).graph.claims (Hashing.digestInput pk message call randomizer) = [] := by
  change (Finset.univ.toList.filterMap fun b =>
    ((L.builder N).claimsAt b _).map fun cl => (b, cl)) = []
  rw [List.filterMap_eq_nil_iff]
  intro b _
  have hnone : (L.builder N).claimsAt b (Hashing.digestInput pk message call randomizer) =
      none := by
    unfold Builder.claimsAt
    rw [dif_neg]
    rintro ⟨T, hT⟩
    exact build_ne_digestInput T b pk message call randomizer hT
  rw [hnone]
  rfl

/-- A call of the message digest aims at nothing. -/
theorem targets_digestInput (pk : PublicKey) (message : Message) (call : ℕ) (randomizer : Digest)
    (y : HashOutput) :
    (L.builder N).graph.targets (Hashing.digestInput pk message call randomizer) y = [] := by
  change (Finset.univ.toList.filterMap fun b => L.target N b _ y) = []
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨u, (d | i | m)⟩ _
  · rfl
  · simp only [target]
    rw [dif_neg]
    rintro ⟨P, a, payload, -, h36, -, hx, -⟩
    have hlen := congrArg List.length hx
    rw [Hashing.length_digestInput, Hashing.length_tweakableInput] at hlen
    omega
  · rfl

/-- **A call of the message digest under the lazy table**: an answer of the random oracle,
logged; nothing is revealed, no guess is made, the flag stays. -/
theorem lazyHash_run_digest (pk : PublicKey) (message : Message) (call : ℕ) (randomizer : Digest)
    {s : State Bytes HashOutput} {hs : HState (L.Coord N) (L.Val N) Bytes HashOutput}
    (hlog : s.log (Hashing.digestInput pk message call randomizer) = none)
    (hbase : hs.base (Hashing.digestInput pk message call randomizer) = none) :
    (lazyHash (L.builder N).graph (Hashing.digestInput pk message call randomizer)).run (s, hs) =
      (fun y => (y, ({ log := (Function.update s.log
          (Hashing.digestInput pk message call randomizer) (some y)), flag := s.flag } :
            State Bytes HashOutput),
        { hs with base := (hs.base.cacheQuery
          (Hashing.digestInput pk message call randomizer) y) })) <$> ($ᵗ HashOutput) := by
  rw [lazyHash_run_fresh _ hlog (by rw [claims_digestInput]; rfl) hbase]
  refine congrArg (· <$> ($ᵗ HashOutput)) (funext fun y => ?_)
  simp [hashFreshL, claims_digestInput, targets_digestInput, findCost, targetCost, anyL]

/-- A call of the message digest under the lazy table, whatever was asked before: nothing is
revealed, no guess is made, the flag stays, and the random oracle changes at its input only. -/
theorem of_mem_lazyHash_digest (pk : PublicKey) (message : Message) (call : ℕ)
    (randomizer : Digest)
    {z : State Bytes HashOutput × HState (L.Coord N) (L.Val N) Bytes HashOutput}
    {w : HashOutput × State Bytes HashOutput × HState (L.Coord N) (L.Val N) Bytes HashOutput}
    (hw : w ∈ support ((lazyHash (L.builder N).graph
      (Hashing.digestInput pk message call randomizer)).run z)) :
    w.2.2.known = z.2.known ∧ w.2.2.cost = z.2.cost ∧ w.2.1.flag = z.1.flag ∧
      (∀ x', x' ≠ Hashing.digestInput pk message call randomizer →
        w.2.2.base x' = z.2.base x') ∧
      ∀ x', x' ≠ Hashing.digestInput pk message call randomizer →
        w.2.1.log x' = z.1.log x' := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log (Hashing.digestInput pk message call randomizer) with _ | y
  · rw [hlog] at hw
    have hfind : findL hs.known
        ((L.builder N).graph.claims (Hashing.digestInput pk message call randomizer)) = none := by
      rw [claims_digestInput]
      rfl
    dsimp only at hw
    rw [hfind] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    have hr2 : ∀ x', x' ≠ Hashing.digestInput pk message call randomizer →
        r.2 x' = hs.base x' := by
      intro x' hx'
      rw [Eager.hashStep_run] at hr
      rcases hb : hs.base (Hashing.digestInput pk message call randomizer) with _ | u
      · rw [hb] at hr
        simp only [support_map, Set.mem_image] at hr
        obtain ⟨u, -, rfl⟩ := hr
        exact QueryCache.cacheQuery_of_ne _ _ hx'
      · rw [hb] at hr
        simp only [support_pure, Set.mem_singleton_iff] at hr
        rw [hr]
    refine ⟨rfl, ?_, ?_, hr2, fun x' hx' => ?_⟩
    · simp [hashFreshL, claims_digestInput, targets_digestInput, findCost, targetCost, addCost]
    · simp [hashFreshL, targets_digestInput, anyL]
    · simp [hashFreshL, Function.update_of_ne hx']
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## The parameters of the users -/

/-- The parameters of the users are revealed: those of the public keys, which are different
keys. Two users may have the same parameter. -/
structure KnownParams (pk : Fin N → PublicKey) (known : ∀ c, Option (L.Val N c)) : Prop where
  inj : Function.Injective pk
  params : ∀ u, known (halfC (paramNode u) 0) = some (pk u).parameter

theorem KnownParams.mono {pk : Fin N → PublicKey} {known known' : ∀ c, Option (L.Val N c)}
    (h : KnownParams pk known) (hle : KnownLE known known') : KnownParams pk known' :=
  ⟨h.inj, fun u => hle _ _ (h.params u)⟩

/-- A node that is not a derivation from a seed, under a table with the parameter of its
user. -/
def Cand (pk : Fin N → PublicKey) (x : Bytes) (b : L.Node N) : Prop :=
  b.2.isRight = true ∧ ∃ T : L.Table N, L.build N T b = x ∧ param T b.1 = (pk b.1).parameter

/-- The nodes that hash an input under a table with the parameter of their user belong to users
with one parameter, and each of these users has at most one of them. -/
theorem Cand.parameter_eq {pk : Fin N → PublicKey} {x : Bytes} {b b' : L.Node N}
    (hb : Cand pk x b) (hb' : Cand pk x b') :
    (pk b.1).parameter = (pk b'.1).parameter ∧ (b.1 = b'.1 → b = b') := by
  obtain ⟨u, k⟩ := b
  obtain ⟨u', k'⟩ := b'
  obtain ⟨hk, T, hT, hP⟩ := hb
  obtain ⟨hk', T', hT', hP'⟩ := hb'
  have h : L.build N T (u, k) = L.build N T' (u', k') := hT.trans hT'.symm
  dsimp only at hP hP' ⊢
  rcases k with d | i | m
  · exact absurd hk (by simp)
  · rcases k' with d' | i' | m'
    · exact absurd hk' (by simp)
    · obtain ⟨hpar, haddr, hpay⟩ := Hashing.tweakableInput_injective (L.fits _ _) (L.fits _ _) h
      refine ⟨hP.symm.trans (hpar.trans hP'), fun hu => ?_⟩
      subst hu
      rw [← hpar] at haddr hpay
      obtain rfl := L.node_inj _ _ _ _ _ i i' haddr hpay
      rfl
    · have hlen := congrArg List.length h
      simp only [build, Hashing.length_tweakableInput, Hashing.length_randomizerInput] at hlen
      have := (L.pay_length (param T u) (seed T u) (labs T u) i).2
      omega
  · rcases k' with d' | i' | m'
    · exact absurd hk' (by simp)
    · have hlen := congrArg List.length h
      simp only [build, Hashing.length_tweakableInput, Hashing.length_randomizerInput] at hlen
      have := (L.pay_length (param T' u') (seed T' u') (labs T' u') i').2
      omega
    · obtain ⟨-, hpar, hm⟩ := Hashing.randomizerInput_injective h
      refine ⟨hP.symm.trans (hpar.trans hP'), fun hu => ?_⟩
      subst hu
      rw [hm]

/-! ## The cost of a hash call -/

theorem card_seedVal (u : Fin N) : (Fintype.card (L.Val N (seedC u)) : ℝ≥0∞) = 2 ^ 256 := by
  rw [show Fintype.card (L.Val N (seedC u)) = Fintype.card (BitVec 256) from rfl,
    Fintype.card_bitVec]
  norm_num

theorem card_halfVal (b : L.Node N) (h : Fin 2) :
    (Fintype.card (L.Val N (halfC b h)) : ℝ≥0∞) = 2 ^ 128 := by
  rw [show Fintype.card (L.Val N (halfC b h)) = Fintype.card (BitVec 128) from rfl,
    Fintype.card_bitVec]
  norm_num

/-- A guess at a coordinate is right with probability at most `2^-128`. -/
theorem inv_card_le (c : L.Coord N) : 1 / (Fintype.card (L.Val N c) : ℝ≥0∞) ≤ 1 / 2 ^ 128 := by
  rcases c with u | ⟨b, h⟩
  · rw [show (Fintype.card (L.Val N (Sum.inl u)) : ℝ≥0∞) = 2 ^ 256 from card_seedVal u]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 1
  · rw [show (Fintype.card (L.Val N (Sum.inr (b, h))) : ℝ≥0∞) = 2 ^ 128 from card_halfVal b h]

variable {pk : Fin N → PublicKey} {known : ∀ c, Option (L.Val N c)}

open Classical in
/-- The cost of a node as a candidate for an input: a guess at a seed for a derivation from the
seed, and a guess at a half for a node that can hash the input under the parameter of its
user. -/
theorem nodeCost_le (h : KnownParams pk known) (x : Bytes) (b : L.Node N) :
    (L.builder N).nodeCost known x b ≤
      (if b.2.isLeft = true then 1 / 2 ^ 256 else 0) + (if Cand pk x b then 1 / 2 ^ 128 else 0) := by
  unfold Builder.nodeCost
  rcases hcl : (L.builder N).claimsAt b x with _ | cl
  · simp
  · obtain ⟨T, hT, rfl⟩ := (L.builder N).claimsAt_eq_some hcl
    change failCost known ((L.ins N T b).map fun c => ⟨c, T c⟩) ≤ _
    obtain ⟨u, (d | k)⟩ := b
    · refine le_trans (failCost_le known _ (1 / 2 ^ 256) fun e he => ?_) ?_
      · simp only [ins, List.map_cons, List.map_nil, List.mem_singleton] at he
        subst he
        exact (congrArg (fun c : ℝ≥0∞ => 1 / c) (card_seedVal u)).le
      · simp
    · by_cases hP : param T u = (pk u).parameter
      · have hc : Cand pk x (u, .inr k) := ⟨rfl, T, hT, hP⟩
        rw [if_pos hc]
        exact le_trans (failCost_le known _ (1 / 2 ^ 128) fun e _ => inv_card_le e.1) le_add_self
      · obtain ⟨rest, hrest⟩ : ∃ rest, L.ins N T (u, .inr k) = halfC (paramNode u) 0 :: rest := by
          rcases k with i | m <;> exact ⟨_, rfl⟩
        have hne : ¬ known (halfC (paramNode u) 0) = some (T (halfC (paramNode u) 0)) := by
          rw [h.params u]
          exact fun heq => hP (Option.some.inj heq).symm
        rw [hrest, List.map_cons, failCost, if_neg hne, guessCost, if_pos (by rw [h.params u]; rfl)]
        exact zero_le

/-- **Looking for the node of an input costs at most `2 N / 2^256 + sharing pk / 2^128`**: one
candidate for every user with the parameter of the input. -/
theorem findCost_le (h : KnownParams pk known) (x : Bytes) :
    findCost known ((L.builder N).graph.claims x) ≤ 2 * N / 2 ^ 256 + sharing pk / 2 ^ 128 := by
  classical
  refine ((L.builder N).findCost_le known x).trans ?_
  refine (Finset.sum_le_sum fun b _ => nodeCost_le h x b).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Sum.isLeft_inl, Sum.isLeft_inr, if_true, Bool.false_eq_true,
      if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero,
      add_zero, Nat.cast_ofNat]
    rw [mul_one_div, ← mul_div_assoc, mul_comm (N : ℝ≥0∞) 2]
  · refine (sum_le_sharing pk _ _ (fun b => by split_ifs <;> simp) fun b b' hb hb' =>
      Cand.parameter_eq (by_contra fun hc => hb (if_neg hc))
        (by_contra fun hc => hb' (if_neg hc))).trans (le_of_eq (mul_one_div _ _))

/-- What a target claims. -/
theorem target_spec {b : L.Node N} {x : Bytes} {y : HashOutput}
    {tg : List (Claim (L.Coord N) (L.Val N))} (h : L.target N b x y = some tg) :
    ∃ (u : Fin N) (i : L.Idx) (P : Digest) (a : Address) (payload : Bytes),
      b = twNode u i ∧ a.Fits ∧ x = Hashing.tweakableInput P a payload ∧ L.aim P a = some i ∧
      tg = [halfClaim (paramNode u) 0 P, halfClaim (twNode u i) 0 (firstHalf y)] := by
  obtain ⟨u, (d | i | m)⟩ := b
  · exact absurd h (by simp [target])
  · simp only [target] at h
    split at h
    · rename_i hex
      obtain ⟨a, payload, ha, -, -, hx, haim⟩ := hex.choose_spec
      exact ⟨u, i, hex.choose, a, payload, rfl, ha, hx, haim, (Option.some.inj h).symm⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp [target])

/-- A target that costs something is that of the node which the input aims at, of the user whose
parameter it names. -/
theorem siteCost_ne_zero (h : KnownParams pk known) {x : Bytes} {y : HashOutput} {b : L.Node N}
    (hb : (L.builder N).siteCost known x y b ≠ 0) :
    ∃ (u : Fin N) (i : L.Idx) (a : Address) (payload : Bytes), b = twNode u i ∧ a.Fits ∧
      x = Hashing.tweakableInput (pk u).parameter a payload ∧
      L.aim (pk u).parameter a = some i := by
  unfold Builder.siteCost at hb
  rcases htg : (L.builder N).target b x y with _ | tg
  · rw [htg] at hb
    exact absurd rfl hb
  · rw [htg] at hb
    obtain ⟨u, i, P, a, payload, rfl, ha, hx, haim, rfl⟩ := target_spec htg
    by_cases hP : P = (pk u).parameter
    · subst hP
      exact ⟨u, i, a, payload, rfl, ha, hx, haim⟩
    · exfalso
      refine hb ?_
      have hne : ¬ known (halfC (paramNode u) 0) = some P := by
        rw [h.params u]
        exact fun heq => hP (Option.some.inj heq).symm
      change failCost known [halfClaim (paramNode u) 0 P, _] = 0
      rw [failCost]
      split
      · rename_i heq
        exact absurd heq hne
      · rw [guessCost]
        exact if_pos (show (known (halfC (paramNode u) 0)).isSome = true by
          rw [h.params u]
          rfl)

/-- **Checking the targets of an answer costs at most `sharing pk / 2^128`**: one target for
every user with the parameter of the input. -/
theorem targetCost_le (h : KnownParams pk known) (x : Bytes) (y : HashOutput) :
    targetCost known ((L.builder N).graph.targets x y) ≤ sharing pk / 2 ^ 128 := by
  rw [(L.builder N).targetCost_eq known x y]
  refine (sum_le_sharing pk _ _ (fun b => ?_) fun b b' hb hb' => ?_).trans
    (le_of_eq (mul_one_div _ _))
  · unfold Builder.siteCost
    rcases (L.builder N).target b x y with _ | tg
    · simp
    · exact failCost_le known tg _ fun e _ => inv_card_le e.1
  · obtain ⟨u, i, a, payload, rfl, ha, hx, haim⟩ := siteCost_ne_zero h hb
    obtain ⟨u', i', a', payload', rfl, ha', hx', haim'⟩ := siteCost_ne_zero h hb'
    obtain ⟨hP, haddr, -⟩ := Hashing.tweakableInput_injective ha ha' (hx.symm.trans hx')
    refine ⟨hP, fun hu => ?_⟩
    change u = u' at hu
    subst hu
    rw [haddr] at haim
    obtain rfl := Option.some.inj (haim.symm.trans haim')
    rfl

/-- **A hash call costs at most `2 N / 2^256 + 2 · sharing pk / 2^128`.** -/
theorem cost_le_of_mem_lazyHash {z : State Bytes HashOutput × HState (L.Coord N) (L.Val N) Bytes HashOutput}
    (h : KnownParams pk z.2.known) {x : Bytes}
    {w : HashOutput × State Bytes HashOutput × HState (L.Coord N) (L.Val N) Bytes HashOutput}
    (hw : w ∈ support ((lazyHash (L.builder N).graph x).run z)) :
    w.2.2.cost ≤ z.2.cost + (2 * N / 2 ^ 256 + 2 * sharing pk / 2 ^ 128) := by
  obtain ⟨s, hs⟩ := z
  have hfind := findCost_le h x
  have htwo : 2 * (sharing pk : ℝ≥0∞) / 2 ^ 128 =
      sharing pk / 2 ^ 128 + sharing pk / 2 ^ 128 := by
    rw [← ENNReal.add_div, two_mul]
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfindL : findL hs.known ((L.builder N).graph.claims x) with _ | b
    · rw [hfindL] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      change hs.cost + (findCost hs.known ((L.builder N).graph.claims x) +
        targetCost hs.known ((L.builder N).graph.targets x r.1)) ≤ _
      rw [htwo, ← add_assoc (2 * (N : ℝ≥0∞) / 2 ^ 256)]
      exact add_le_add_right (add_le_add hfind (targetCost_le h x r.1)) _
    · rw [hfindL] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      obtain ⟨-, -, hcost, -⟩ := of_mem_support_readAll_lazy _ _ _ r hr
      change r.2.cost ≤ _
      rw [hcost]
      change hs.cost + findCost hs.known ((L.builder N).graph.claims x) ≤ _
      exact add_le_add_right (hfind.trans (add_le_add_right (by rw [htwo]; exact le_self_add) _)) _
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact le_self_add

/-! ## The flag -/

/-- The first half of a uniform output is a given digest with probability `2^-128`. -/
theorem average_firstHalf_eq (v : Digest) :
    average (fun y : HashOutput => if firstHalf y = v then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ 128 := by
  let e : Digest × Digest ≃ HashOutput :=
    ⟨fun ab => glue ab.1 ab.2, fun y => (firstHalf y, secondHalf y), fun ab => by simp,
      fun y => glue_halves y⟩
  rw [← average_equiv e, average_prod]
  simp only [e, Equiv.coe_fn_mk, firstHalf_glue]
  rw [show (fun a : Digest => average fun _ : Digest => if a = v then (1 : ℝ≥0∞) else 0) =
    fun a => if a = v then 1 else 0 from funext fun a => average_const _,
    average_indicator, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton,
    show Fintype.card Digest = Fintype.card (BitVec 128) from rfl, Fintype.card_bitVec]
  norm_num

/-- A target that an answer meets is that of the node which the input aims at, of the user whose
parameter it names: the first half of its label is revealed, and it is that of the answer. -/
theorem anyL_spec (h : KnownParams pk known) {x : Bytes} {y : HashOutput}
    (hy : anyL known ((L.builder N).graph.targets x y) = true) :
    ∃ (u : Fin N) (i : L.Idx) (a : Address) (payload : Bytes), a.Fits ∧
      x = Hashing.tweakableInput (pk u).parameter a payload ∧
      L.aim (pk u).parameter a = some i ∧
      known (halfC (twNode u i) 0) = some (firstHalf y) := by
  obtain ⟨b, tg, htg, hall⟩ := ((L.builder N).anyL_eq_true known x y).mp hy
  obtain ⟨u, i, P, a, payload, rfl, ha, hx, haim, rfl⟩ := target_spec htg
  have h0 : known (halfC (paramNode u) 0) = some P :=
    hall (halfClaim (paramNode u) 0 P) (by simp)
  have h1 : known (halfC (twNode u i) 0) = some (firstHalf y) :=
    hall (halfClaim (twNode u i) 0 (firstHalf y)) (by simp)
  have hP : (pk u).parameter = P := Option.some.inj ((h.params u).symm.trans h0)
  subst hP
  exact ⟨u, i, a, payload, ha, hx, haim, h1⟩

/-- **A fresh answer meets a target with probability at most `sharing pk / 2^128`**: one target
for every user with the parameter of the input. -/
theorem average_anyL_le (h : KnownParams pk known) (x : Bytes) :
    average (fun y : HashOutput =>
      if anyL known ((L.builder N).graph.targets x y) = true then (1 : ℝ≥0∞) else 0) ≤
      sharing pk / 2 ^ 128 := by
  classical
  by_cases hex : ∃ y, anyL known ((L.builder N).graph.targets x y) = true
  · obtain ⟨y₀, hy₀⟩ := hex
    obtain ⟨u₀, i₀, a₀, payload₀, ha₀, hx₀, haim₀, -⟩ := anyL_spec h hy₀
    have hy : ∀ y, anyL known ((L.builder N).graph.targets x y) = true →
        ∃ u, (pk u).parameter = (pk u₀).parameter ∧
          known (halfC (twNode u i₀) 0) = some (firstHalf y) := by
      intro y hy
      obtain ⟨u, i, a, payload, ha, hx, haim, hk⟩ := anyL_spec h hy
      obtain ⟨hP, haddr, -⟩ := Hashing.tweakableInput_injective ha ha₀ (hx.symm.trans hx₀)
      rw [hP, haddr] at haim
      obtain rfl := Option.some.inj (haim.symm.trans haim₀)
      exact ⟨u, hP, hk⟩
    refine (average_mono (g := fun y =>
      ∑ u ∈ Finset.univ.filter (fun u => (pk u).parameter = (pk u₀).parameter),
        if firstHalf y = Option.getD (α := Digest) (known (halfC (twNode u i₀) 0)) 0
          then (1 : ℝ≥0∞) else 0)
      fun y => ?_).trans ?_
    · split_ifs with h1
      · obtain ⟨u, hu, hk⟩ := hy y h1
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
        rw [hk, Option.getD_some, if_pos rfl]
      · exact zero_le
    · rw [average_sum_finset]
      simp only [average_firstHalf_eq, Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div]
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (card_parameter_le pk _)) _
  · refine (average_mono fun y => ?_).trans ((average_const 0).le.trans zero_le)
    rw [if_neg fun hy => hex ⟨y, hy⟩]

/-- **A hash call sets the flag with probability at most `sharing pk / 2^128`.** -/
theorem expectedValue_flag_lazyHash_le
    {z : State Bytes HashOutput × HState (L.Coord N) (L.Val N) Bytes HashOutput}
    (h : KnownParams pk z.2.known) (hz : Fresh z) (x : Bytes) :
    expectedValue ((lazyHash (L.builder N).graph x).run z)
        (fun w => if w.2.1.flag = true then (1 : ℝ≥0∞) else 0) ≤
      (if z.1.flag = true then 1 else 0) + sharing pk / 2 ^ 128 := by
  obtain ⟨s, hs⟩ := z
  rcases hlog : s.log x with _ | y
  · rcases hfindL : findL hs.known ((L.builder N).graph.claims x) with _ | b
    · rw [expectedValue_lazyHash_fresh _ hlog hfindL (hz x hlog)]
      refine (average_mono fun y => ?_).trans ((average_add _ _).le.trans
        (add_le_add (average_const _).le (average_anyL_le h x)))
      change (if (s.flag || anyL hs.known ((L.builder N).graph.targets x y)) = true
        then (1 : ℝ≥0∞) else 0) ≤ _
      cases s.flag <;> cases anyL hs.known ((L.builder N).graph.targets x y) <;> simp
    · refine (expectedValue_le_of_support fun w hw => ?_).trans le_self_add
      rw [lazyHash_run, hlog] at hw
      dsimp only at hw
      rw [hfindL] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact le_rfl
  · rw [lazyHash_run_logged _ hlog, expectedValue_pure]
    exact le_self_add

end Layout

end Sphincs.LeanSphincs
