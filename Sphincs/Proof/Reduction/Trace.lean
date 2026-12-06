import Sphincs.Proof.Completeness.Agrees

/-!
# Programs with hash calls only, under a handler that keeps a log

Let a handler of the random-oracle world keep a log of the hash calls that it answered. A program
with hash calls only that runs under it returns the value that it has under every hash function
that extends the log at the end, and all the inputs that it hashes under such a function are in
the log.

The handler may stop answering (`ok`): then nothing is said.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

/-- **A program under a handler with a log.** `I` is kept by the hash calls, the log `ℓ` only
grows, and as long as the handler answers (`ok`) the answer of a hash call is logged. Then a
program with hash calls only keeps `I`, lets the log grow, and returns its value under every hash
function that extends the log; under such a function it hashes logged inputs only. -/
theorem Agrees.trace {σ α : Type} {x : OracleComp OracleWorld α} {y : Det α} (h : Agrees x y)
    (impl : QueryImpl OracleWorld (StateT σ ProbComp)) (I : σ → Prop)
    (ℓ : σ → Bytes → Option HashOutput) (ok : σ → Prop)
    (hstep : ∀ input s, I s → ∀ r ∈ support ((impl (.inr input)).run s),
      I r.2 ∧ (∀ x' y', ℓ s x' = some y' → ℓ r.2 x' = some y') ∧
        (ok r.2 → ok s ∧ ℓ r.2 input = some r.1))
    {s : σ} (hs : I s) {r : α × σ} (hr : r ∈ support ((simulateQ impl x).run s)) :
    I r.2 ∧ (∀ x' y', ℓ s x' = some y' → ℓ r.2 x' = some y') ∧
      (ok r.2 → ok s ∧ ∀ H : HashFun, (∀ x' y', ℓ r.2 x' = some y' → H x' = y') →
        r.1 = eval H y ∧ ∀ input ∈ log H y, (ℓ r.2 input).isSome = true) := by
  obtain ⟨program, rfl, rfl⟩ := h
  induction program using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hs, fun _ _ h => h, fun hok => ⟨hok, fun H _ => ⟨by simp, by simp⟩⟩⟩
  | query_bind input rest ih =>
    have hhash : hashImpl (OracleComp OracleWorld) input =
        (Hashing.hash input : OracleComp OracleWorld HashOutput) := rfl
    have hdet : hashImpl Det input = (Hashing.hash input : Det HashOutput) := rfl
    simp only [simulateQ_bind, simulateQ_spec_query] at hr ⊢
    rw [hhash, simulateQ_hash, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    obtain ⟨hI1, hmono1, hok1⟩ := hstep input s hs r1 hr1
    obtain ⟨hI, hmono, hok⟩ := ih r1.1 hI1 hr
    refine ⟨hI, fun x' y' hxy => hmono x' y' (hmono1 x' y' hxy), fun hokr => ?_⟩
    obtain ⟨hok1', hrest⟩ := hok hokr
    obtain ⟨hoks, hlog⟩ := hok1 hok1'
    refine ⟨hoks, fun H hH => ?_⟩
    have hHin : H input = r1.1 := hH input r1.1 (hmono input r1.1 hlog)
    obtain ⟨hval, hlogs⟩ := hrest H hH
    rw [hdet, eval_bind, eval_hash, log_bind, log_hash, eval_hash, hHin]
    refine ⟨hval, fun x' hx' => ?_⟩
    rcases List.mem_append.mp hx' with hx' | hx'
    · rw [List.mem_singleton] at hx'
      subst hx'
      rw [hmono _ _ hlog]
      rfl
    · exact hlogs x' hx'

end Sphincs.LeanSphincs
