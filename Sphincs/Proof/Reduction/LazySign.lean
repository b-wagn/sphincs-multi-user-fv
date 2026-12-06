import Sphincs.Proof.Reduction.LazyInvariant

/-!
# A signature with the lazy table: what it leaves as it is

The signer hashes calls of the message digest only: in the search for a randomizer and in the
digest. Under the lazy table such a call is a plain call of the random oracle: it reveals
nothing, makes no guess and leaves the flag (`DigestFrame`). The walk of the randomizers and the
tail of the signature only reveal. So a signature changes neither the cost of the guesses nor
the flag (`cost_flag_of_mem_signVia`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.Proof.Sim

variable {κ : Type} {R : κ → Type} {σ : Type} [DecidableEq κ] (T : ∀ c, R c)

/-- Reveals make no guess. -/
@[simp] theorem revealAllT_cost (cs : List κ) (hs : Hidden.State κ R σ) :
    (revealAllT T cs hs).cost = hs.cost := by
  induction cs generalizing hs with
  | nil => rfl
  | cons c cs ih => rw [revealAllT_cons, ih, revealStepT_cost]

end Sphincs.Proof.Sim

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

/-! ## Programs with hash calls only, whose inputs are known -/

/-- **A program under a handler that logs its answers, when its inputs are known.** The hash
calls keep `I` for the inputs `P`, and the program hashes such inputs only, under every hash
function that extends the log. Then the program keeps `I` and lets the log grow. -/
theorem Agrees.trace_of {σ α : Type} {x : OracleComp OracleWorld α} {y : Det α} (h : Agrees x y)
    (impl : QueryImpl OracleWorld (StateT σ ProbComp)) (I : σ → Prop)
    (ℓ : σ → Bytes → Option HashOutput) (P : Bytes → Prop)
    (hstep : ∀ input s, P input → I s → ∀ r ∈ support ((impl (.inr input)).run s),
      I r.2 ∧ (∀ x' y', ℓ s x' = some y' → ℓ r.2 x' = some y') ∧ ℓ r.2 input = some r.1)
    {s : σ} (hs : I s)
    (hP : ∀ H : HashFun, (∀ x' y', ℓ s x' = some y' → H x' = y') → ∀ input ∈ log H y, P input)
    {r : α × σ} (hr : r ∈ support ((simulateQ impl x).run s)) :
    I r.2 ∧ ∀ x' y', ℓ s x' = some y' → ℓ r.2 x' = some y' := by
  obtain ⟨program, rfl, rfl⟩ := h
  induction program using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hs, fun _ _ h => h⟩
  | query_bind input rest ih =>
    have hhash : hashImpl (OracleComp OracleWorld) input =
        (Hashing.hash input : OracleComp OracleWorld HashOutput) := rfl
    have hdet : hashImpl Det input = (Hashing.hash input : Det HashOutput) := rfl
    simp only [simulateQ_bind, simulateQ_spec_query] at hr hP
    rw [hhash, simulateQ_hash, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    have hPin : P input := by
      refine hP (fun x' => (ℓ s x').getD default) (fun x' y' hxy => by simp [hxy]) input ?_
      rw [hdet, log_bind, log_hash]
      simp
    obtain ⟨hI1, hmono1, hlog1⟩ := hstep input s hPin hs r1 hr1
    have hP1 : ∀ H : HashFun, (∀ x' y', ℓ r1.2 x' = some y' → H x' = y') →
        ∀ input' ∈ log H (simulateQ (hashImpl Det) (rest r1.1)), P input' := by
      intro H hH input' hin
      refine hP H (fun x' y' hxy => hH x' y' (hmono1 x' y' hxy)) input' ?_
      rw [hdet, log_bind, log_hash, eval_hash, hH input r1.1 hlog1]
      exact List.mem_append_right _ hin
    obtain ⟨hI, hmono⟩ := ih r1.1 hI1 hr hP1
    exact ⟨hI, fun x' y' hxy => hmono x' y' (hmono1 x' y' hxy)⟩

/-! ## The calls of the message digest -/

/-- The input of a call of a message digest. -/
def IsDigestInput (x : Bytes) : Prop :=
  ∃ pk message call randomizer, x = Hashing.digestInput pk message call randomizer

variable {p : Params} {F : FewTime} {H : HashFun}

theorem log_call (pk : PublicKey) (message : Message) (randomizer : Digest) (i : ℕ) :
    log H (MessageDigest.call pk message randomizer i) =
      [Hashing.digestInput pk message i randomizer] := by
  rw [MessageDigest.call, log_bind, log_hash, log_pure, List.append_nil]

/-- The search for a randomizer hashes calls of the message digest only. -/
theorem isDigestInput_of_mem_log_grind (sk : SecretKey) (message : Message) (step : Digest) :
    ∀ (attempts : ℕ) (start : Digest) (input : Bytes),
      input ∈ log H (grind p sk message step attempts start) → IsDigestInput input
  | 0, _, input, h => by
    rw [grind, log_pure] at h
    exact absurd h (by simp)
  | attempts + 1, start, input, h => by
    rw [grind, log_bind, log_call, log_ite, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact ⟨_, _, _, _, rfl⟩
    · split at h
      · rw [log_pure] at h
        exact absurd h (by simp)
      · exact isDigestInput_of_mem_log_grind sk message step attempts _ input h

/-- The message digest hashes its calls only. -/
theorem isDigestInput_of_mem_log_digest (pk : PublicKey) (message : Message) (randomizer : Digest)
    (input : Bytes) (h : input ∈ log H (MessageDigest.digest p F pk message randomizer)) :
    IsDigestInput input := by
  rw [MessageDigest.digest, log_bind, log_pure, List.append_nil, mem_log_sequenceFin] at h
  obtain ⟨i, hi⟩ := h
  rw [log_call, List.mem_singleton] at hi
  exact ⟨_, _, _, _, hi⟩

/-! ## What these calls leave as it is -/

variable {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {hF : S.Describes F} {N : ℕ}

/-- **What the calls of message digests leave as it is**: the revealed values, the cost of the
guesses, the flag, and the log and the random oracle at all other inputs. -/
structure DigestFrame (z w : SimState hp S N) : Prop where
  known : w.2.known = z.2.known
  cost : w.2.cost = z.2.cost
  flag : w.1.flag = z.1.flag
  base : ∀ x, ¬ IsDigestInput x → w.2.base x = z.2.base x
  log : ∀ x, ¬ IsDigestInput x → w.1.log x = z.1.log x

theorem DigestFrame.refl (z : SimState hp S N) : DigestFrame z z :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem DigestFrame.trans {z w v : SimState hp S N} (h : DigestFrame z w)
    (h' : DigestFrame w v) : DigestFrame z v :=
  ⟨h'.known.trans h.known, h'.cost.trans h.cost, h'.flag.trans h.flag,
    fun x hx => (h'.base x hx).trans (h.base x hx), fun x hx => (h'.log x hx).trans (h.log x hx)⟩

/-- A call of a message digest, under the lazy table. -/
theorem digestFrame_of_mem_lazyHash {x : Bytes} (hx : IsDigestInput x) {z : SimState hp S N}
    {w : HashOutput × SimState hp S N}
    (hw : w ∈ support ((lazyHash (keyGraph hp S N) x).run z)) : DigestFrame z w.2 := by
  obtain ⟨pk, message, call, randomizer, rfl⟩ := hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := Layout.of_mem_lazyHash_digest pk message call randomizer hw
  exact ⟨h1, h2, h3, fun x hx => h4 x fun h => hx ⟨_, _, _, _, h⟩,
    fun x hx => h5 x fun h => hx ⟨_, _, _, _, h⟩⟩

/-- **A program that hashes calls of message digests only**, in the game with the lazy table. -/
theorem digestFrame_of_mem_liftWorld {α : Type} {x : OracleComp OracleWorld α} {y : Det α}
    (hxy : Agrees x y) (hP : ∀ (H : HashFun), ∀ input ∈ log H y, IsDigestInput input)
    {z : SimState hp S N} {r : α × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame (hp := hp) (N := N) hF) (liftWorld x)).run z)) :
    DigestFrame z r.2 := by
  rw [simulateQ_liftWorld] at hr
  have hstep : ∀ input (s : SimState hp S N), IsDigestInput input → DigestFrame z s →
      ∀ r : HashOutput × SimState hp S N,
        r ∈ support ((lazyGame (hp := hp) (N := N) hF (.inl (.inr input))).run s) →
        DigestFrame z r.2 ∧ (∀ x' y', s.1.log x' = some y' → r.2.1.log x' = some y') ∧
          r.2.1.log input = some r.1 := by
    intro input s hin hs r hr
    rw [lazyGame_hash] at hr
    exact ⟨hs.trans (digestFrame_of_mem_lazyHash hin hr),
      (log_of_mem_lazyHash (keyGraph hp S N) hr).1, (log_of_mem_lazyHash (keyGraph hp S N) hr).2⟩
  exact (hxy.trace_of (fun t => lazyGame (hp := hp) (N := N) hF (.inl t))
    (fun s => DigestFrame z s) (fun s => s.1.log) IsDigestInput hstep (DigestFrame.refl z)
    (fun H _ => hP H) hr).1

/-! ## A signature -/

/-- **A signature changes neither the cost of the guesses nor the flag.** -/
theorem cost_flag_of_mem_signVia {pk : PublicKey} {u : Fin N} {message : Message}
    {z : SimState hp S N}
    {r : Option (Signature p F × Fin (2 ^ p.totalHeight) × F.Selection) × SimState hp S N}
    (hr : r ∈ support ((simulateQ (lazyGame hF) (signVia hp pk u message)).run z)) :
    r.2.2.cost = z.2.cost ∧ r.2.1.flag = z.1.flag := by
  unfold LeanSphincs.signVia at hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨r1, hr1, hr⟩ := hr
  -- the walk of the randomizers
  have hwalk : simulateQ (lazyGame (hp := hp) hF) (askWalk u message) =
      simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message) := simulateQ_spec_query _ _
  rw [hwalk] at hr1
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (hypertree hp S).Table N, KnownT T₁ r1.2.2.known :=
    ⟨_, knownT_overlay _ fun _ => default⟩
  have h1 := of_mem_lazy_revealWalk hr1 hT₁
  have h1c : r1.2.2.cost = z.2.cost := by
    rw [show r1.2.2 = revealAllT T₁ (walkCoords u message) z.2 from
      congrArg (fun a => a.2.2) h1, revealAllT_cost]
  have h1f : r1.2.1.flag = z.1.flag := by
    rw [show r1.2.1 = z.1 from congrArg (fun a => a.2.1) h1]
  -- the search for a randomizer
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨found, z2⟩, hr2, hr⟩ := hr
  have h2 := digestFrame_of_mem_liftWorld (agrees_grind p _ _ _ _ _)
    (fun H input hin => isDigestInput_of_mem_log_grind _ _ _ _ _ _ hin) hr2
  cases found with
  | none =>
    dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨h2.cost.trans h1c, h2.flag.trans h1f⟩
  | some randomizer =>
    dsimp only at hr
    -- the digest
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨digest, z3⟩, hr3, hr⟩ := hr
    have h3 := digestFrame_of_mem_liftWorld (MessageDigest.agrees_digest p F _ _ _)
      (fun H input hin => isDigestInput_of_mem_log_digest _ _ _ _ hin) hr3
    dsimp only at hr
    -- the tail
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r4, hr4, hr⟩ := hr
    have htail : simulateQ (lazyGame (hp := hp) hF) (askTail u
        ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
        (MessageDigest.selection p F digest)) =
        simulateQ (lazySim (keyGraph hp S N)) (revealTail hF u
          ⟨MessageDigest.index p digest, MessageDigest.index_lt p hp digest⟩
          (MessageDigest.selection p F digest)) :=
      simulateQ_spec_query _ _
    rw [htail] at hr4
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨T₄, hT₄⟩ : ∃ T₄ : (hypertree hp S).Table N, KnownT T₄ r4.2.2.known :=
      ⟨_, knownT_overlay _ fun _ => default⟩
    have h4 := of_mem_lazy_revealTail hr4 hT₄
    refine ⟨?_, ?_⟩
    · change r4.2.2.cost = z.2.cost
      rw [show r4.2.2 = revealAllT T₄ _ z3.2 from congrArg (fun a => a.2.2) h4, revealAllT_cost]
      exact h3.cost.trans (h2.cost.trans h1c)
    · change r4.2.1.flag = z.1.flag
      rw [show r4.2.1 = z3.1 from congrArg (fun a => a.2.1) h4]
      exact h3.flag.trans (h2.flag.trans h1f)

end Sphincs.LeanSphincs
