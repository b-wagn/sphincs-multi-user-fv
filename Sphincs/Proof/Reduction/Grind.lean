import Sphincs.Proof.Reduction.Walk

/-!
# A signature does not raise the potential of the covered digests

The step of the potential `coverPot` for a signing request (`coverPot_sign_le`).

A signature walks through the randomizers `R, R + δ, …` of its message until the index of a
digest lands (`signFrom`), and then computes the digest and the tail (`signEnd`).

* A candidate whose first call was answered with an index that lands can cost everything: the
  walk ends there and pays 1. When the index does not land the walk passes the point and loses
  nothing. A candidate with another answered call lands with probability `landProb`, and the
  walk pays 1 then. The touched points of the request pay for this in `coverPot`
  (`walkLoss`, `average_walkLoss_le_pull`).
* A candidate that was not touched has a uniform digest. With probability `1 - landProb` its
  index does not land: the point is then never covered, and the walk goes on.
* Otherwise the digest is uniform over the kept instances of the user: it is a slot of the tape
  of the future signatures (`average_coverX_slot`), and the point of the signature does not
  count: it is the point of a signature of the game, or its instance is dead.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} [Fintype F.Selection] {hF : S.Describes F} {Snd : F.Sound} {N : ℕ}
  {hG : S.Guards hF Snd} {pk : Fin N → PublicKey}

/-! ## The stages of a signature, as programs -/

omit [Fintype F.Selection] in
theorem liftWorld_pure {α : Type} (a : α) :
    liftWorld (p := p) (F := F) (N := N) (pure a : OracleComp OracleWorld α) = pure a := by
  unfold liftWorld
  exact simulateQ_pure _ _

omit [Fintype F.Selection] in
theorem liftWorld_bind {α β : Type} (x : OracleComp OracleWorld α)
    (f : α → OracleComp OracleWorld β) :
    liftWorld (p := p) (F := F) (N := N) (x >>= f) = liftWorld x >>= fun a => liftWorld (f a) := by
  unfold liftWorld
  exact simulateQ_bind _ _ _

omit [Fintype F.Selection] in
/-- The end of a signature with a randomizer: the digest and the tail. -/
def signEnd (hp : p.Valid) (pk₀ : PublicKey) (u : Fin N) (message : Message)
    (randomizer : Digest) :
    OracleComp (GameSpec p F N)
      (Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection)) := do
  let digest ← liftWorld (MessageDigest.digest p F pk₀ message randomizer)
  let tail ← askTail u ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
    (MessageDigest.selection p F digest)
  return tail.map fun tail => ({ randomizer, opening := tail.1, layers := tail.2 },
    ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩,
    MessageDigest.selection p F digest)

omit [Fintype F.Selection] in
/-- The end of a signature after the search for a randomizer. -/
def signCont (hp : p.Valid) (pk₀ : PublicKey) (u : Fin N) (message : Message) :
    Option Digest → OracleComp (GameSpec p F N)
      (Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection))
  | none => pure none
  | some randomizer => signEnd hp pk₀ u message randomizer

omit [Fintype F.Selection] in
/-- A signature from the search for a randomizer on: the candidates one by one. -/
def signFrom (hp : p.Valid) (pk₀ : PublicKey) (u : Fin N) (message : Message) (step : Digest) :
    ℕ → Digest → OracleComp (GameSpec p F N)
      (Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection))
  | 0, _ => pure none
  | attempts + 1, randomizer =>
    liftWorld (MessageDigest.call pk₀ message randomizer 0) >>= fun first =>
      if Merkle.Landed p pk₀.parameter (MessageDigest.index p first) then
        signEnd hp pk₀ u message randomizer
      else signFrom hp pk₀ u message step attempts (randomizer + step)

omit [Fintype F.Selection] in
theorem signVia_eq (pk₀ : PublicKey) (u : Fin N) (message : Message) :
    signVia (F := F) hp pk₀ u message = askWalk u message >>= fun walk =>
      liftWorld (grind p (SecretKey.ofPublic pk₀) message walk.2 attemptLimit walk.1) >>=
        signCont hp pk₀ u message := by
  unfold LeanSphincs.signVia
  refine bind_congr fun walk => bind_congr fun found => ?_
  cases found <;> rfl

omit [Fintype F.Selection] in
theorem signFrom_eq (pk₀ : PublicKey) (u : Fin N) (message : Message) (step : Digest) :
    ∀ (attempts : ℕ) (randomizer : Digest),
      liftWorld (grind p (SecretKey.ofPublic pk₀) message step attempts randomizer) >>=
          signCont (F := F) hp pk₀ u message =
        signFrom hp pk₀ u message step attempts randomizer
  | 0, _ => by
    rw [grind, signFrom, liftWorld_pure, pure_bind]
    rfl
  | attempts + 1, randomizer => by
    have hpk : (SecretKey.ofPublic pk₀).publicKey = pk₀ := rfl
    rw [grind, signFrom, liftWorld_bind, bind_assoc, hpk]
    refine bind_congr fun first => ?_
    by_cases h : Merkle.Landed p pk₀.parameter (MessageDigest.index p first)
    · rw [if_pos h, if_pos h, liftWorld_pure, pure_bind]
      rfl
    · rw [if_neg h, if_neg h]
      exact signFrom_eq pk₀ u message step attempts (randomizer + step)

omit [Fintype F.Selection] in
/-- A candidate of the walk: its first call, and then the end of the signature or the next
candidate. -/
theorem run_signFrom_succ (pk₀ : PublicKey) (u : Fin N) (message : Message) (step : Digest)
    (attempts : ℕ) (randomizer : Digest) (z : SimState hp S N) :
    (simulateQ (lazyGame hF) (signFrom hp pk₀ u message step (attempts + 1) randomizer)).run z =
      (lazyHash (keyGraph hp S N) (Hashing.digestInput pk₀ message 0 randomizer)).run z >>=
        fun w =>
          if Merkle.Landed p pk₀.parameter (MessageDigest.index p (bytes 32 w.1)) then
            (simulateQ (lazyGame hF) (signEnd hp pk₀ u message randomizer)).run w.2
          else (simulateQ (lazyGame hF)
            (signFrom hp pk₀ u message step attempts (randomizer + step))).run w.2 := by
  rw [signFrom, simulateQ_bind, StateT.run_bind, simulateQ_liftWorld]
  unfold MessageDigest.call
  rw [simulateQ_bind, simulateQ_hash, lazyGame_hash, StateT.run_bind, bind_assoc]
  refine bind_congr fun w => ?_
  rw [simulateQ_pure, StateT.run_pure, pure_bind]
  dsimp only
  split_ifs <;> rfl

/-! ## The average of a function of the digest of a point -/

/-- **The average of a function of the answers to the calls of the digest of a point**, over a
uniform `fill` of the calls that were not answered. -/
noncomputable def stagePot (pk : Fin N → PublicKey) (π : Pt N)
    (Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞) (ℓ : Bytes → Option HashOutput) : ℝ≥0∞ :=
  average fun fill : Fill p F N => Gf (outs pk ℓ fill π)

omit [Fintype F.Selection] in
theorem stagePot_mono {π : Pt N} {Gf Gf' : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞}
    (h : ∀ o, Gf o ≤ Gf' o) (ℓ : Bytes → Option HashOutput) :
    stagePot pk π Gf ℓ ≤ stagePot pk π Gf' ℓ :=
  average_mono fun _ => h _

omit [Fintype F.Selection] in
theorem stagePot_congr {π : Pt N} {Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞}
    {ℓ ℓ' : Bytes → Option HashOutput}
    (h : ∀ i : Fin (digestCalls p F), ℓ' (dIn pk π i.val) = ℓ (dIn pk π i.val)) :
    stagePot pk π Gf ℓ' = stagePot pk π Gf ℓ := by
  unfold stagePot
  exact congrArg average (funext fun fill => by rw [outs_congr h])

omit [Fintype F.Selection] in
/-- When every call was answered, the function of the answers. -/
theorem stagePot_of_logged {π : Pt N} {Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞}
    {ℓ : Bytes → Option HashOutput}
    (h : ∀ i : Fin (digestCalls p F), (ℓ (dIn pk π i.val)).isSome = true) :
    stagePot pk π Gf ℓ = Gf fun i => logFun ℓ (dIn pk π i.val) := by
  unfold stagePot
  rw [show (fun fill : Fill p F N => Gf (outs pk ℓ fill π)) =
    fun _ => Gf fun i => logFun ℓ (dIn pk π i.val) from
    funext fun fill => by rw [outs_of_logged h], average_const]

omit [Fintype F.Selection] in
/-- When no call was answered, the average of the function. -/
theorem stagePot_of_not_touched {π : Pt N} {Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞}
    {ℓ : Bytes → Option HashOutput} (h : ¬ Touched p F pk ℓ π) :
    stagePot pk π Gf ℓ = average Gf := by
  unfold stagePot
  rw [show (fun fill : Fill p F N => Gf (outs pk ℓ fill π)) =
    fun fill => Gf fun i => fill (π, i) from
    funext fun fill => by rw [outs_of_not_touched h], average_fill_point]

omit [Fintype F.Selection] in
/-- **A new answer to a call of a digest leaves the average as it is.** -/
theorem average_stagePot_update (hpk : Function.Injective pk)
    (hle : digestCalls p F ≤ 2 ^ 32) {π π' : Pt N}
    {Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞} {ℓ : Bytes → Option HashOutput}
    {i : Fin (digestCalls p F)} (hnone : ℓ (dIn pk π' i.val) = none) :
    average (fun y : HashOutput =>
        stagePot pk π Gf (Function.update ℓ (dIn pk π' i.val) (some y))) =
      stagePot pk π Gf ℓ := by
  unfold stagePot
  have h := average_average_update (π', i) fun fill : Fill p F N => Gf (outs pk ℓ fill π)
  rw [← h]
  exact congrArg average (funext fun y => congrArg average (funext fun fill => by
    rw [outs_update hpk hle hnone]))

omit [Fintype F.Selection] in
/-- **A hash call does not raise the average in expectation.** -/
theorem expectedValue_stagePot_hash_le (hle : digestCalls p F ≤ 2 ^ 32) {z : SimState hp S N}
    (hfresh : Fresh z) (hpk : Function.Injective pk) (π : Pt N)
    (Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞) (x : Bytes) :
    expectedValue ((lazyHash (keyGraph hp S N) x).run z)
        (fun w => stagePot pk π Gf w.2.1.log) ≤ stagePot pk π Gf z.1.log := by
  obtain ⟨s, hs⟩ := z
  rcases hlog : s.log x with _ | y
  · by_cases hx : ∃ (π' : Pt N) (i : Fin (digestCalls p F)), x = dIn pk π' i.val
    · obtain ⟨π', i, rfl⟩ := hx
      have hbase : hs.base (dIn pk π' i.val) = none := hfresh _ hlog
      have hrun : (lazyHash (keyGraph hp S N) (dIn pk π' i.val)).run (s, hs) =
          (fun y => (y,
            ({ log := Function.update s.log (dIn pk π' i.val) (some y), flag := s.flag } :
              State Bytes HashOutput),
            { hs with base := hs.base.cacheQuery (dIn pk π' i.val) y })) <$> ($ᵗ HashOutput) :=
        Layout.lazyHash_run_digest (pk π'.1) π'.2.1 i.val π'.2.2 hlog hbase
      rw [hrun, expectedValue_map, expectedValue_uniformSample]
      exact le_of_eq (average_stagePot_update hpk hle hlog)
    · refine expectedValue_le_of_support fun w hw => le_of_eq (stagePot_congr fun i => ?_)
      exact log_eq_of_mem_lazyHash _ hw fun heq => hx ⟨π, i, heq.symm⟩
  · rw [lazyHash_run_logged _ hlog, expectedValue_pure]

omit [Fintype F.Selection] in
/-- **A program with hash calls only does not raise the average in expectation.** -/
theorem expectedValue_stagePot_world_le (hle : digestCalls p F ≤ 2 ^ 32)
    {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)} {z : SimState hp S N}
    (h : KInv hG pk O z) (π : Pt N) (Gf : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞)
    {α : Type} (x : OracleComp OracleWorld α) :
    expectedValue ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld x)).run z)
        (fun w => stagePot pk π Gf w.2.1.log) ≤ stagePot pk π Gf z.1.log := by
  rw [simulateQ_liftWorld]
  refine expectedValue_simulateQ_le_of_inv
    (fun t => lazyGame (hp := hp) (N := N) hF (.inl t)) (KInv hG pk O) ?_
    (fun z => stagePot pk π Gf z.1.log) ?_ x z h
  · rintro (n | x) s hs w hw
    · dsimp only at hw
      rw [lazyGame_sample] at hw
      exact hs.sample n hw
    · dsimp only at hw
      rw [lazyGame_hash] at hw
      exact hs.hash x hw
  · rintro (n | x) s hs
    · dsimp only
      rw [lazyGame_sample, lazySample_run, expectedValue_map]
      exact expectedValue_le_of_le _ fun _ => le_rfl
    · dsimp only
      rw [lazyGame_hash]
      exact expectedValue_stagePot_hash_le hle hs.fresh hs.params.inj π Gf x

/-! ## The signature digests after a signature -/

omit [Fintype F.Selection] in
theorem openedBy_subset {O O' : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}
    (h : O ⊆ O') (v : Fin N) : openedBy O v ⊆ openedBy O' v :=
  fun _ hd => mem_openedBy.mpr (h (mem_openedBy.mp hd))

omit [Fintype F.Selection] in
/-- The signature digests grow with the opened indices, and shrink with the slots that were
used. -/
theorem finalL_subset {r : ℕ} {O O' : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}
    (h : O ⊆ O') {ptr ptr' : Fin N → ℕ} (hptr : ∀ v, ptr v ≤ ptr' v)
    (tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) (v : Fin N) :
    finalL hp pk O ptr' tape v ⊆ finalL hp pk O' ptr tape v := by
  unfold finalL
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact List.mem_append_left _ (openedBy_subset h v hd)
  · refine List.mem_append_right _ ?_
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact List.mem_map.mpr ⟨d', (List.drop_sublist_drop_left _ (hptr v)).subset hd', rfl⟩

omit [Fintype F.Selection] in
/-- **A signature on a kept instance is a slot of the tape.** -/
theorem finalL_append_place {r : ℕ} (O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection))
    (ptr : Fin N → ℕ) (u : Fin N) (hlt : ptr u < r)
    (tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection)
    (d : Fin (2 ^ p.keptHeight) × F.Selection) :
    finalL hp pk (O ++ [(u, placeDigest (place hp pk) u d)])
        (fun v => ptr v + if u = v then 1 else 0) tape =
      finalL hp pk O ptr (Function.update tape (u, ⟨ptr u, hlt⟩) d) := by
  funext v
  by_cases hv : u = v
  · subst hv
    have hlen : ptr u < (List.ofFn fun n : Fin r =>
        Function.update tape (u, ⟨ptr u, hlt⟩) d (u, n)).length := by simpa using hlt
    have hopen : openedBy (O ++ [(u, placeDigest (place hp pk) u d)]) u =
        openedBy O u ++ [placeDigest (place hp pk) u d] := by
      unfold openedBy
      rw [List.filterMap_append]
      simp
    have hget : (List.ofFn fun n : Fin r =>
        Function.update tape (u, ⟨ptr u, hlt⟩) d (u, n))[ptr u]'hlen = d := by
      simp
    have hdrop : (List.ofFn fun n : Fin r =>
        Function.update tape (u, ⟨ptr u, hlt⟩) d (u, n)).drop (ptr u + 1) =
        (List.ofFn fun n : Fin r => tape (u, n)).drop (ptr u + 1) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.getElem_drop, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro heq
      have := congrArg (fun q : Fin N × Fin r => q.2.val) heq
      simp at this
      omega
    unfold finalL
    dsimp only
    rw [hopen, if_pos rfl, List.drop_eq_getElem_cons hlen, hget, hdrop, List.map_cons,
      List.append_assoc, List.singleton_append]
  · have hne : ∀ n : Fin r, (v, n) ≠ (u, (⟨ptr u, hlt⟩ : Fin r)) := fun n heq =>
      hv (congrArg Prod.fst heq).symm
    have hopen : openedBy (O ++ [(u, placeDigest (place hp pk) u d)]) v = openedBy O v := by
      unfold openedBy
      rw [List.filterMap_append]
      simp [hv]
    unfold finalL
    dsimp only
    rw [hopen, if_neg hv, Nat.add_zero]
    simp only [Function.update_of_ne (hne _)]

/-! ## The potential after a signature -/

omit [Fintype F.Selection] in
/-- A point that counts after a new answer to a call of another point counts before it. -/
theorem Counts.of_update {covers : List F.Selection → F.Selection → Prop}
    (hpk : Function.Injective pk) (hle : digestCalls p F ≤ 2 ^ 32)
    {ℓ : Bytes → Option HashOutput} {excl : Pt N → Prop}
    {dead : Fin N → Fin (2 ^ p.totalHeight) → Prop}
    {lists : Fin N → List (Fin (2 ^ p.totalHeight) × F.Selection)} {fill : Fill p F N}
    {π₀ π : Pt N} {i : Fin (digestCalls p F)} {y : HashOutput} (hne : π ≠ π₀)
    (hc : Counts hp covers pk (Function.update ℓ (dIn pk π₀ i.val) (some y)) excl dead lists
      fill π) :
    Counts hp covers pk ℓ excl dead lists fill π := by
  have hcongr : ∀ i' : Fin (digestCalls p F),
      Function.update ℓ (dIn pk π₀ i.val) (some y) (dIn pk π i'.val) = ℓ (dIn pk π i'.val) :=
    fun i' => Function.update_of_ne (fun heq =>
      hne (dIn_inj hpk (i'.isLt.trans_le hle) (i.isLt.trans_le hle) heq).1) _ _
  obtain ⟨ht, hex, hd, hcov⟩ := hc
  rw [outs_congr hcongr] at hd hcov
  exact ⟨(touched_congr hcongr).mp ht, hex, hd, hcov⟩

variable (hp Snd pk) in
/-- **The potential of the covered digests after a signature** of the request with the
randomizer `R` and the digest `d`, for the log and the revealed values from before the
signature: the point of the signature does not count. -/
noncomputable def signedX (qH r : ℕ) (g : GameState p F N) (request : SignRequest Message N)
    (R : Digest) (ℓ : Bytes → Option HashOutput)
    (known : ∀ c, Option ((hypertree hp S).Val N c))
    (d : Fin (2 ^ p.totalHeight) × F.Selection) : ℝ≥0∞ :=
  coverX (r := r) hp Snd.Covers pk ℓ
    (fun π => SigPt g π ∨ π = (request.user, request.message, R)) (Dead known)
    (qH - g.hashes)
    (finalL hp pk (g.opened ++ [(request.user, d)])
      fun v => g.requests v + if request.user = v then 1 else 0)

variable (hp Snd pk) in
/-- The same potential, at most 1, for the answers `o` to the calls of the digest of the
signature; nothing when the index of the digest does not land. -/
noncomputable def signedG (qH r : ℕ) (g : GameState p F N) (request : SignRequest Message N)
    (R : Digest) (ℓ : Bytes → Option HashOutput)
    (known : ∀ c, Option ((hypertree hp S).Val N c))
    (o : Fin (digestCalls p F) → HashOutput) : ℝ≥0∞ :=
  if Merkle.Landed p (pk request.user).parameter (ptD F hp o).1.val then
    min 1 (signedX hp Snd pk qH r g request R ℓ known (ptD F hp o))
  else 0

/-- An answer to a call of the digest of the signature does not change this potential. -/
theorem signedX_update_le (hpk : Function.Injective pk)
    (hle : digestCalls p F ≤ 2 ^ 32) (qH r : ℕ) (g : GameState p F N)
    (request : SignRequest Message N) (R : Digest) (ℓ : Bytes → Option HashOutput)
    (known : ∀ c, Option ((hypertree hp S).Val N c))
    (d : Fin (2 ^ p.totalHeight) × F.Selection) (i : Fin (digestCalls p F)) (y : HashOutput) :
    signedX hp Snd pk qH r g request R
        (Function.update ℓ (dIn pk (request.user, request.message, R) i.val) (some y)) known d ≤
      signedX hp Snd pk qH r g request R ℓ known d := by
  unfold signedX
  refine coverX_mono le_rfl (fun tape fill => ?_) fun _ => le_rfl
  rintro ⟨π, hc⟩
  have hne : π ≠ (request.user, request.message, R) := fun heq => hc.2.1 (Or.inr heq)
  exact ⟨π, hc.of_update hpk hle hne⟩

/-- **A signature on a uniform kept instance does not raise the potential on average**: its
digest is a slot of the tape. -/
theorem average_signedX_le (qH r : ℕ) {g : GameState p F N} (request : SignRequest Message N)
    (hlt : g.requests request.user < r) (R : Digest) (z : SimState hp S N) :
    average (fun d : Fin (2 ^ p.keptHeight) × F.Selection =>
        signedX hp Snd pk qH r g request R z.1.log z.2.known
          (placeDigest (place hp pk) request.user d)) ≤
      coverGameX hp Snd pk qH r (g, z) := by
  have : Nonempty F.Selection := ⟨F.select []⟩
  unfold coverGameX
  refine le_trans (le_of_eq ?_) (coverX_mono (ℓ' := z.1.log)
    (excl' := fun π => SigPt g π ∨ π = (request.user, request.message, R))
    (dead' := Dead z.2.known) (β' := qH - g.hashes) (L' := finalL hp pk g.opened g.requests)
    le_rfl (fun tape fill ⟨π, ht, hex, hd, hc⟩ => ⟨π, ht, fun hs => hex (Or.inl hs), hd, hc⟩)
    fun _ => le_rfl)
  rw [← average_coverX_slot (hp := hp) (covers := Snd.Covers) (pk := pk) z.1.log
    (fun π => SigPt g π ∨ π = (request.user, request.message, R)) (Dead z.2.known)
    (qH - g.hashes) (finalL hp pk g.opened g.requests)
    (request.user, ⟨g.requests request.user, hlt⟩)]
  refine congrArg average (funext fun d => ?_)
  unfold signedX
  exact congrArg (coverX (r := r) hp Snd.Covers pk z.1.log _ (Dead z.2.known) (qH - g.hashes))
    (funext fun tape => finalL_append_place g.opened g.requests request.user hlt tape d)

/-- A request that is answered with no signature does not raise the potential. -/
theorem coverGameX_after_none_le
    (hmono : ∀ L L' s, L ⊆ L' → Snd.Covers L s → Snd.Covers L' s) (qH r : ℕ)
    (g : GameState p F N) (request : SignRequest Message N) (z : SimState hp S N) :
    coverGameX hp Snd pk qH r (g.after request none, z) ≤ coverGameX hp Snd pk qH r (g, z) := by
  have hO : (g.after request none).opened ⊆ g.opened := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact he
    · exact absurd he (by simp)
  have hsub : ∀ (tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) (v : Fin N),
      finalL hp pk (g.after request none).opened (g.after request none).requests tape v ⊆
        finalL hp pk g.opened g.requests tape v := fun tape v =>
    finalL_subset hO (fun v => by rw [GameState.requests_after]; exact Nat.le_add_right _ _)
      tape v
  unfold coverGameX
  refine coverX_mono le_rfl (fun tape fill => ?_) fun tape => maxFraction_mono hmono (hsub tape)
  rintro ⟨π, ht, hex, hd, hc⟩
  refine ⟨π, ht, fun hs => hex ?_, hd, digestCovered_mono Snd.Covers hmono _ _ _ (hsub tape π.1) hc⟩
  obtain ⟨entry, hmem, rest⟩ := hs
  exact ⟨entry, List.mem_append_left _ hmem, rest⟩

/-- **The potential after the end of a signature**: at most the potential after a signature
with its digest, seen from before the digest. The point of the signature does not count after
the signature: the game gave a signature with its randomizer, or its instance is dead. -/
theorem coverGameX_after_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    {z₂ : SimState hp S N} (h : KInv hG pk g.opened z₂) (request : SignRequest Message N)
    (R : Digest) {r3 : Bytes × SimState hp S N}
    (hr3 : r3 ∈ support ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld
      (MessageDigest.digest p F (pk request.user) request.message R))).run z₂))
    {r4 : Tail p F × SimState hp S N}
    (hr4 : r4 ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (revealTail hF request.user
      ⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩
      (MessageDigest.selection p F r3.1))).run r3.2)) :
    coverGameX hp Snd pk qH r (g.after request (r4.1.map fun tail =>
        (({ randomizer := R, opening := tail.1, layers := tail.2 } : Signature p F),
          (⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩ :
            Fin (2 ^ p.totalHeight)),
          MessageDigest.selection p F r3.1)), r4.2) ≤
      signedX hp Snd pk qH r g request R z₂.1.log z₂.2.known
        (ptD F hp fun i =>
          logFun r3.2.1.log (dIn pk (request.user, request.message, R) i.val)) := by
  classical
  obtain ⟨dig, z₃⟩ := r3
  have hpk : Function.Injective pk := h.params.inj
  obtain ⟨-, -, htr⟩ :=
    h.trace (MessageDigest.agrees_digest p F (pk request.user) request.message R) hr3
  obtain ⟨hval, hlogged⟩ := htr (logFun z₃.1.log) fun x' y' hxy => logFun_of_some hxy
  have hall : ∀ i : Fin (digestCalls p F),
      (z₃.1.log (dIn pk (request.user, request.message, R) i.val)).isSome = true := by
    intro i
    refine hlogged _ ?_
    rw [MessageDigest.digest, log_bind, log_pure, List.append_nil, mem_log_sequenceFin]
    exact ⟨i, by rw [log_call]; exact List.mem_singleton.mpr rfl⟩
  have hdig : dig = digestOf p F fun i =>
      logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val) :=
    hval.trans (eval_digest_eq (logFun z₃.1.log) pk (request.user, request.message, R))
  subst hdig
  have hframe : ∀ π : Pt N, π ≠ (request.user, request.message, R) →
      ∀ i : Fin (digestCalls p F), z₃.1.log (dIn pk π i.val) = z₂.1.log (dIn pk π i.val) := by
    intro π hπ i
    refine logFrame_of_mem_liftWorld (MessageDigest.agrees_digest p F _ _ _)
      (fun x => ∃ i : Fin (digestCalls p F),
        x = dIn pk (request.user, request.message, R) i.val)
      (fun H input hin => mem_log_digest _ _ _ _ hin) hr3 ?_
    rintro ⟨i', heq⟩
    exact hπ (dIn_inj hpk (i.isLt.trans_le hB.le) (i'.isLt.trans_le hB.le) heq).1
  have hknown3 : z₃.2.known = z₂.2.known :=
    (digestFrame_of_mem_liftWorld (MessageDigest.agrees_digest p F _ _ _)
      (fun H input hin => isDigestInput_of_mem_log_digest _ _ _ _ hin) hr3).known
  obtain ⟨T₄, hT₄⟩ : ∃ T₄ : (hypertree hp S).Table N, KnownT T₄ r4.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have h4 : r4.2.1 = z₃.1 := congrArg (fun a => a.2.1) (of_mem_lazy_revealTail hr4 hT₄)
  have hle : KnownLE z₂.2.known r4.2.2.known := by
    rw [← hknown3]
    exact knownLE_of_mem_simulateQ_lazySim _ _ hr4
  have hmono : ∀ L L' s, L ⊆ L' → Snd.Covers L s → Snd.Covers L' s :=
    fun L L' s hsub hc => hG.covers_mono L L' s (fun a ha => hsub ha) hc
  have hO : (g.after request (r4.1.map fun tail =>
      (({ randomizer := R, opening := tail.1, layers := tail.2 } : Signature p F),
        (⟨MessageDigest.index p (digestOf p F fun i =>
            logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val)),
          MessageDigest.index_lt p hp _⟩ : Fin (2 ^ p.totalHeight)),
        MessageDigest.selection p F (digestOf p F fun i =>
          logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val))))).opened ⊆
      g.opened ++ [(request.user, ptD F hp fun i =>
        logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val))] := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · refine List.mem_append_right _ ?_
      cases hr41 : r4.1 with
      | none =>
        rw [hr41] at he
        exact absurd he (by simp)
      | some tail =>
        rw [hr41] at he
        exact he
  have hsub : ∀ (tape : Fin N × Fin r → Fin (2 ^ p.keptHeight) × F.Selection) (v : Fin N),
      finalL hp pk (g.after request (r4.1.map fun tail =>
        (({ randomizer := R, opening := tail.1, layers := tail.2 } : Signature p F),
          (⟨MessageDigest.index p (digestOf p F fun i =>
              logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val)),
            MessageDigest.index_lt p hp _⟩ : Fin (2 ^ p.totalHeight)),
          MessageDigest.selection p F (digestOf p F fun i =>
            logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val))))).opened
        (g.after request (r4.1.map fun tail =>
        (({ randomizer := R, opening := tail.1, layers := tail.2 } : Signature p F),
          (⟨MessageDigest.index p (digestOf p F fun i =>
              logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val)),
            MessageDigest.index_lt p hp _⟩ : Fin (2 ^ p.totalHeight)),
          MessageDigest.selection p F (digestOf p F fun i =>
            logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val))))).requests
        tape v ⊆
      finalL hp pk (g.opened ++ [(request.user, ptD F hp fun i =>
        logFun z₃.1.log (dIn pk (request.user, request.message, R) i.val))])
        (fun v => g.requests v + if request.user = v then 1 else 0) tape v := fun tape v =>
    finalL_subset hO (fun v => le_of_eq (g.requests_after request _ v).symm) tape v
  unfold coverGameX signedX
  refine coverX_mono le_rfl (fun tape fill => ?_) fun tape => maxFraction_mono hmono (hsub tape)
  rintro ⟨π, ht, hex, hd, hc⟩
  dsimp only at ht hex hd hc
  have hπ : π ≠ (request.user, request.message, R) := by
    rintro rfl
    cases hr41 : r4.1 with
    | none =>
      refine hd ?_
      have hdead := dead_of_tail_none hr4 hr41
      rw [h4, outs_of_logged hall]
      exact hdead
    | some tail =>
      refine hex ?_
      rw [hr41]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, _, rfl, rfl⟩
  have hlogπ : ∀ i : Fin (digestCalls p F),
      r4.2.1.log (dIn pk π i.val) = z₂.1.log (dIn pk π i.val) := fun i => by
    rw [h4]
    exact hframe π hπ i
  rw [outs_congr hlogπ] at hd hc
  refine ⟨π, (touched_congr hlogπ).mp ht, ?_, fun hdead => hd (hdead.mono hle),
    digestCovered_mono Snd.Covers hmono _ _ _ (hsub tape π.1) hc⟩
  rintro (hs | he)
  · obtain ⟨entry, hmem, rest⟩ := hs
    exact hex ⟨entry, List.mem_append_left _ hmem, rest⟩
  · exact hπ he

/-- **The end of a signature whose first call landed**: in expectation, the potential after it
is at most the average, over the digest of its point, of the potential after a signature with
this digest. -/
theorem expectedValue_signEnd_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    {z₂ : SimState hp S N} (h : KInv hG pk g.opened z₂) (request : SignRequest Message N)
    (R : Digest) {y₀ : HashOutput}
    (hfirst : z₂.1.log (dIn pk (request.user, request.message, R) 0) = some y₀)
    (hland : Merkle.Landed p (pk request.user).parameter
      (MessageDigest.index p (bytes 32 y₀))) :
    expectedValue ((simulateQ (lazyGame hF)
          (signEnd hp (pk request.user) request.user request.message R)).run z₂)
        (fun w => min 1 (coverGameX hp Snd pk qH r (g.after request w.1, w.2))) ≤
      stagePot pk (request.user, request.message, R)
        (signedG hp Snd pk qH r g request R z₂.1.log z₂.2.known) z₂.1.log := by
  have key := expectedValue_stagePot_world_le (hF := hF) hB.le h
    (request.user, request.message, R)
    (signedG hp Snd pk qH r g request R z₂.1.log z₂.2.known)
    (MessageDigest.digest p F (pk request.user) request.message R)
  unfold signEnd
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine (expectedValue_mono_of_support (h := fun r3 : Bytes × SimState hp S N =>
    stagePot pk (request.user, request.message, R)
      (signedG hp Snd pk qH r g request R z₂.1.log z₂.2.known) r3.2.1.log)
    fun r3 hr3 => ?_).trans key
  obtain ⟨-, hgrow, htr⟩ :=
    h.trace (MessageDigest.agrees_digest p F (pk request.user) request.message R) hr3
  obtain ⟨-, hlogged⟩ := htr (logFun r3.2.1.log) fun x' y' hxy => logFun_of_some hxy
  have hall : ∀ i : Fin (digestCalls p F),
      (r3.2.1.log (dIn pk (request.user, request.message, R) i.val)).isSome = true := by
    intro i
    refine hlogged _ ?_
    rw [MessageDigest.digest, log_bind, log_pure, List.append_nil, mem_log_sequenceFin]
    exact ⟨i, by rw [log_call]; exact List.mem_singleton.mpr rfl⟩
  have hl : Merkle.Landed p (pk request.user).parameter
      (ptD F hp fun i =>
        logFun r3.2.1.log (dIn pk (request.user, request.message, R) i.val)).1.val := by
    change Merkle.Landed p _ (MessageDigest.index p (digestOf p F _))
    rw [index_digestOf hp _ hB.pos, logFun_of_some (hgrow _ _ hfirst)]
    exact hland
  rw [stagePot_of_logged hall]
  unfold signedG
  rw [if_pos hl, simulateQ_bind, StateT.run_bind, expectedValue_bind]
  have htail : simulateQ (lazyGame (hp := hp) hF) (askTail request.user
      ⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩
      (MessageDigest.selection p F r3.1)) =
      simulateQ (lazySim (keyGraph hp S N)) (revealTail hF request.user
        ⟨MessageDigest.index p r3.1, MessageDigest.index_lt p hp r3.1⟩
        (MessageDigest.selection p F r3.1)) :=
    simulateQ_spec_query _ _
  rw [htail]
  refine expectedValue_le_of_support fun r4 hr4 => ?_
  rw [simulateQ_pure, StateT.run_pure, expectedValue_pure]
  exact min_le_min le_rfl (coverGameX_after_le hB qH r h request R hr3 hr4)

/-! ## The walk -/

/-- **A candidate whose index does not land does not raise the potential**: its point is never
covered. -/
theorem coverGameX_reject_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    {z z' : SimState hp S N} (h : KInv hG pk g.opened z) (π₀ : Pt N) {y : HashOutput}
    (hlog : z'.1.log = Function.update z.1.log (dIn pk π₀ 0) (some y))
    (hknown : z'.2.known = z.2.known)
    (hnl : ¬ Merkle.Landed p (pk π₀.1).parameter (MessageDigest.index p (bytes 32 y))) :
    coverGameX hp Snd pk qH r (g, z') ≤ coverGameX hp Snd pk qH r (g, z) := by
  unfold coverGameX
  dsimp only
  rw [hlog, hknown]
  refine coverX_mono le_rfl (fun tape fill => ?_) fun _ => le_rfl
  rintro ⟨π, hc⟩
  have hne : π ≠ π₀ := by
    rintro rfl
    refine not_digestCovered_of_not_landed hG.covers_nil h.landed ?_ hc.2.2.2
    change ¬ Merkle.Landed p _ (MessageDigest.index p (digestOf p F _))
    rw [index_digestOf hp _ hB.pos]
    have hout : outs pk (Function.update z.1.log (dIn pk π 0) (some y)) fill π
        ⟨0, hB.pos⟩ = y := by
      unfold outs
      dsimp only
      rw [Function.update_self]
      rfl
    rw [hout]
    exact hnl
  exact ⟨π, hc.of_update (i := ⟨0, hB.pos⟩) h.params.inj hB.le hne⟩

/-- **The walk of a signature**: in expectation, the potential after the signature is at most
the potential before it and the loss of the walk to the touched points of the request. -/
theorem expectedValue_signFrom_le (hB : Balanced hp F) (qH r : ℕ) {g : GameState p F N}
    (request : SignRequest Message N) (hlt : g.requests request.user < r) {δ : Digest}
    (hodd : δ.toNat % 2 = 1) :
    ∀ n : ℕ, n ≤ 2 ^ 32 → ∀ (R : Digest) (z : SimState hp S N), KInv hG pk g.opened z →
      expectedValue ((simulateQ (lazyGame hF)
            (signFrom hp (pk request.user) request.user request.message δ n R)).run z)
          (fun w => min 1 (coverGameX hp Snd pk qH r (g.after request w.1, w.2))) ≤
        min 1 (coverGameX hp Snd pk qH r (g, z)) +
          walkLoss (1 - landProb p)
            (fun R' => meet p F pk z.1.log (request.user, request.message, R')) δ n R := by
  classical
  have hmono : ∀ L L' s, L ⊆ L' → Snd.Covers L s → Snd.Covers L' s :=
    fun L L' s hsub hc => hG.covers_mono L L' s (fun a ha => hsub ha) hc
  intro n
  induction n with
  | zero =>
    intro _ R z h
    rw [signFrom, simulateQ_pure, StateT.run_pure, expectedValue_pure]
    exact le_trans (min_le_min le_rfl (coverGameX_after_none_le hmono qH r g request z))
      le_self_add
  | succ n ih =>
    intro hn R z h
    have hpk : Function.Injective pk := h.params.inj
    have hP := landProb_le_one hp
    have hPt := landProb_ne_top hp
    rcases hfirst : z.1.log (dIn pk (request.user, request.message, R) 0) with _ | y₀
    · -- the first call of the candidate is a new answer
      obtain ⟨W, hW⟩ : ∃ W : ℝ≥0∞, W = walkLoss (1 - landProb p)
          (fun R' => meet p F pk z.1.log (request.user, request.message, R')) δ n (R + δ) :=
        ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = min 1 (coverGameX hp Snd pk qH r (g, z)) := ⟨_, rfl⟩
      -- what the walk loses at this candidate
      have hloss : (if Touched p F pk z.1.log (request.user, request.message, R)
            then landProb p else 0) + (1 - landProb p) * W =
          walkLoss (1 - landProb p)
            (fun R' => meet p F pk z.1.log (request.user, request.message, R')) δ (n + 1) R := by
        rw [walkLoss, hW]
        by_cases hT : Touched p F pk z.1.log (request.user, request.message, R)
        · have hm : meet p F pk z.1.log (request.user, request.message, R) = .ajar := by
            unfold meet
            rw [hfirst]
            exact if_pos hT
          rw [if_pos hT, hm, ENNReal.sub_sub_cancel one_ne_top hP]
        · have hm : meet p F pk z.1.log (request.user, request.message, R) = .free := by
            unfold meet
            rw [hfirst]
            exact if_neg hT
          rw [if_neg hT, zero_add, hm]
      rw [← hloss, ← hX]
      obtain ⟨s, hs⟩ := z
      have hlog0 : s.log (dIn pk (request.user, request.message, R)
          (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) = none := hfirst
      have hbase : hs.base (dIn pk (request.user, request.message, R)
          (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) = none := h.fresh _ hlog0
      have hrun : (lazyHash (keyGraph hp S N)
            (Hashing.digestInput (pk request.user) request.message 0 R)).run (s, hs) =
          (fun y => (y,
            ({ log := Function.update s.log (dIn pk (request.user, request.message, R)
                (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) (some y), flag := s.flag } :
              State Bytes HashOutput),
            { hs with base := hs.base.cacheQuery (dIn pk (request.user, request.message, R)
                (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) y })) <$> ($ᵗ HashOutput) :=
        Layout.lazyHash_run_digest (pk request.user) request.message 0 R hlog0 hbase
      have hkinv : ∀ y : HashOutput, KInv hG pk g.opened
          (({ log := Function.update s.log (dIn pk (request.user, request.message, R)
              (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) (some y), flag := s.flag } :
            State Bytes HashOutput),
            { hs with base := hs.base.cacheQuery (dIn pk (request.user, request.message, R)
              (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) y }) := by
        intro y
        refine h.hash (Hashing.digestInput (pk request.user) request.message 0 R)
          (w := (y, _, _)) ?_
        rw [hrun, support_map, support_uniformSample]
        exact ⟨y, Set.mem_univ _, rfl⟩
      rw [run_signFrom_succ, expectedValue_bind, hrun, expectedValue_map,
        expectedValue_uniformSample]
      refine (average_mono (g := fun y : HashOutput =>
        stagePot pk (request.user, request.message, R)
            (signedG hp Snd pk qH r g request R s.log hs.known)
            (Function.update s.log (dIn pk (request.user, request.message, R)
              (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) (some y)) +
          (if Merkle.Landed p (pk request.user).parameter (MessageDigest.index p (bytes 32 y))
            then 0 else X + W)) fun y => ?_).trans ?_
      · dsimp only
        by_cases hl : Merkle.Landed p (pk request.user).parameter
            (MessageDigest.index p (bytes 32 y))
        · -- the index lands: the end of the signature
          rw [if_pos hl, if_pos hl, add_zero]
          refine (expectedValue_signEnd_le hB qH r (hkinv y) request R (y₀ := y)
            (Function.update_self _ _ _) hl).trans (stagePot_mono (fun o => ?_) _)
          unfold signedG
          split_ifs
          · exact min_le_min le_rfl
              (signedX_update_le hpk hB.le qH r g request R s.log hs.known _ ⟨0, hB.pos⟩ y)
          · exact le_rfl
        · -- the index does not land: the next candidate
          rw [if_neg hl, if_neg hl]
          refine le_trans ?_ le_add_self
          rw [hX, hW]
          refine (ih (by omega) (R + δ) _ (hkinv y)).trans
            (add_le_add (min_le_min le_rfl ?_) (le_of_eq ?_))
          · exact coverGameX_reject_le hB qH r h (request.user, request.message, R) rfl rfl hl
          · refine walkLoss_congr _ δ n (R + δ) fun j hj => ?_
            refine meet_congr hB.pos fun i' => Function.update_of_ne (fun heq => ?_) _ _
            have hπ := (dIn_inj hpk (i'.isLt.trans_le hB.le)
              ((⟨0, hB.pos⟩ : Fin (digestCalls p F)).isLt.trans_le hB.le) heq).1
            have hR : R + δ + (j : Digest) * δ = R := congrArg (fun π : Pt N => π.2.2) hπ
            have hlt128 : j + 1 < 2 ^ 128 := by
              have : (2 : ℕ) ^ 32 < 2 ^ 128 := by norm_num
              omega
            refine walk_ne_start hodd R (k := j + 1) (Nat.succ_pos j) hlt128 ?_
            rw [Nat.cast_add, Nat.cast_one,
              show R + ((j : Digest) + 1) * δ = R + δ + (j : Digest) * δ by ring]
            exact hR
      · -- the average over the answer
        have hXle : X ≤ 1 := by
          rw [hX]
          exact min_le_left _ _
        have hnl : average (fun y : HashOutput =>
            if Merkle.Landed p (pk request.user).parameter (MessageDigest.index p (bytes 32 y))
            then (0 : ℝ≥0∞) else 1) = 1 - landProb p := by
          refine ENNReal.eq_sub_of_add_eq hPt ?_
          rw [← average_landed_first hB pk request.user, ← average_add]
          rw [show (fun y : HashOutput =>
              (if Merkle.Landed p (pk request.user).parameter
                  (MessageDigest.index p (bytes 32 y)) then (0 : ℝ≥0∞) else 1) +
                (if Merkle.Landed p (pk request.user).parameter
                  (MessageDigest.index p (bytes 32 y)) then (1 : ℝ≥0∞) else 0)) = fun _ => 1 from
            funext fun y => by split_ifs <;> simp, average_const]
        have hrej : ∀ c : ℝ≥0∞, average (fun y : HashOutput =>
            if Merkle.Landed p (pk request.user).parameter (MessageDigest.index p (bytes 32 y))
            then (0 : ℝ≥0∞) else c) = (1 - landProb p) * c := by
          intro c
          rw [← hnl, mul_comm, ← average_const_mul]
          refine congrArg average (funext fun y => ?_)
          split_ifs <;> simp
        have hupd : average (fun y : HashOutput =>
            stagePot pk (request.user, request.message, R)
              (signedG hp Snd pk qH r g request R s.log hs.known)
              (Function.update s.log (dIn pk (request.user, request.message, R)
                (⟨0, hB.pos⟩ : Fin (digestCalls p F)).val) (some y))) =
            stagePot pk (request.user, request.message, R)
              (signedG hp Snd pk qH r g request R s.log hs.known) s.log :=
          average_stagePot_update hpk hB.le hlog0
        rw [average_add, hrej, hupd]
        by_cases hT : Touched p F pk s.log (request.user, request.message, R)
        · -- another call of the point was answered: the signature can lose everything
          have hstage : stagePot pk (request.user, request.message, R)
              (signedG hp Snd pk qH r g request R s.log hs.known) s.log ≤ landProb p := by
            unfold stagePot
            refine (average_mono (g := fun fill : Fill p F N =>
              if Merkle.Landed p (pk request.user).parameter (MessageDigest.index p (bytes 32
                (fill ((request.user, request.message, R),
                  (⟨0, hB.pos⟩ : Fin (digestCalls p F))))))
              then (1 : ℝ≥0∞) else 0) fun fill => ?_).trans (le_of_eq ?_)
            · have hidx : (ptD F hp (outs pk s.log fill
                  (request.user, request.message, R))).1.val =
                  MessageDigest.index p (bytes 32 (fill ((request.user, request.message, R),
                    (⟨0, hB.pos⟩ : Fin (digestCalls p F))))) := by
                change MessageDigest.index p (digestOf p F _) = _
                rw [index_digestOf hp _ hB.pos]
                unfold outs
                rw [hlog0]
                rfl
              unfold signedG
              rw [hidx]
              split_ifs
              · exact min_le_left _ _
              · exact le_rfl
            · rw [average_coord ((request.user, request.message, R),
                (⟨0, hB.pos⟩ : Fin (digestCalls p F))) fun y : HashOutput =>
                  if Merkle.Landed p (pk request.user).parameter
                    (MessageDigest.index p (bytes 32 y)) then (1 : ℝ≥0∞) else 0]
              exact average_landed_first hB pk request.user
          rw [if_pos hT]
          calc _ ≤ landProb p + (1 - landProb p) * (X + W) := add_le_add hstage le_rfl
            _ = landProb p + ((1 - landProb p) * X + (1 - landProb p) * W) := by rw [mul_add]
            _ ≤ landProb p + (X + (1 - landProb p) * W) :=
                add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' tsub_le_self) le_rfl)
            _ = X + (landProb p + (1 - landProb p) * W) := by ring
        · -- no call of the point was answered: its digest is uniform
          have hstage : stagePot pk (request.user, request.message, R)
              (signedG hp Snd pk qH r g request R s.log hs.known) s.log ≤ landProb p * X := by
            rw [stagePot_of_not_touched hT, hX]
            have h1 := hB.uniform fun d : Fin (2 ^ p.totalHeight) × F.Selection =>
              if Merkle.Landed p (pk request.user).parameter d.1.val then
                min 1 (signedX hp Snd pk qH r g request R s.log hs.known d) else 0
            have h2 := average_landed (hp := hp) pk request.user
              fun d : Fin (2 ^ p.totalHeight) × F.Selection =>
                min 1 (signedX hp Snd pk qH r g request R s.log hs.known d)
            refine le_trans (le_of_eq (h1.trans h2)) (mul_le_mul' le_rfl (le_min
              (average_le_of_le fun _ => min_le_left _ _)
              ((average_mono fun _ => min_le_right _ _).trans
                (average_signedX_le qH r request hlt R (s, hs)))))
          rw [if_neg hT, zero_add]
          calc _ ≤ landProb p * X + (1 - landProb p) * (X + W) := add_le_add hstage le_rfl
            _ = (landProb p + (1 - landProb p)) * X + (1 - landProb p) * W := by ring
            _ = _ := by rw [add_tsub_cancel_of_le hP, one_mul]
    · -- the first call of the candidate was answered
      obtain ⟨s, hs⟩ := z
      have hrun : (lazyHash (keyGraph hp S N)
            (Hashing.digestInput (pk request.user) request.message 0 R)).run (s, hs) =
          pure (y₀, s, hs) := lazyHash_run_logged _ hfirst
      by_cases hl : Merkle.Landed p (pk request.user).parameter
          (MessageDigest.index p (bytes 32 y₀))
      · -- its index lands: the walk ends at a touched point and pays 1
        have hm : meet p F pk s.log (request.user, request.message, R) = .stop := by
          unfold meet
          rw [show s.log (dIn pk (request.user, request.message, R) 0) = some y₀ from hfirst]
          exact if_pos hl
        rw [walkLoss]
        dsimp only
        rw [hm]
        exact le_trans (expectedValue_le_of_le _ fun _ => min_le_left _ _) le_add_self
      · -- its index does not land: the walk passes the point
        have hm : meet p F pk s.log (request.user, request.message, R) = .pass := by
          unfold meet
          rw [show s.log (dIn pk (request.user, request.message, R) 0) = some y₀ from hfirst]
          exact if_neg hl
        rw [run_signFrom_succ, hrun, pure_bind, walkLoss]
        dsimp only
        rw [if_neg hl, hm]
        exact ih (by omega) (R + δ) (s, hs) h

end Sphincs.LeanSphincs
