import Sphincs.Proof.Correctness.Eval

/-!
# WOTS+C under one hash function

Walking a chain in two parts is walking it at once, so the signature of a key reaches its leaf.
-/

namespace Sphincs.LeanSphincs.WotsC

variable (H : HashFun) (p : Params)

@[simp] theorem eval_chain_zero (parameter : Digest) (address : Address) (start : ℕ)
    (value : Digest) : eval H (chain parameter address start 0 value) = value := by
  rw [chain, eval_pure]

theorem eval_chain_succ (parameter : Digest) (address : Address) (start steps : ℕ)
    (value : Digest) :
    eval H (chain parameter address start (steps + 1) value) =
      eval H (chain parameter address (start + 1) steps
        (firstHalf (H (Hashing.tweakableInput parameter { address with hashOrIndex := start }
          (bytes 16 value))))) := by
  rw [chain, eval_bind, eval_tweakable]

/-- Walking `a + b` steps is walking `a` steps and then `b`. -/
theorem eval_chain_add (parameter : Digest) (address : Address) (a b start : ℕ) (value : Digest) :
    eval H (chain parameter address start (a + b) value) =
      eval H (chain parameter address (start + a) b
        (eval H (chain parameter address start a value))) := by
  induction a generalizing start value with
  | zero => rw [Nat.zero_add, eval_chain_zero, Nat.add_zero]
  | succ a ih =>
    rw [Nat.add_right_comm a 1 b, eval_chain_succ, ih, eval_chain_succ, Nat.add_assoc,
      Nat.add_comm 1 a]

/-- A digit is a position of the chain. -/
theorem digits_lt (digest : Digest) (i : Fin p.chains) : digits p digest i < p.chainLength :=
  (digest.extractLsb' (digitOffset p i.val) p.winternitzBits).isLt

/-- The digits of a valid encoding are positions of the chains. -/
theorem lt_of_eval_encode (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) {digit : Fin p.chains → ℕ}
    (h : eval H (encode p parameter layer tree leaf message counter) = some digit)
    (i : Fin p.chains) : digit i < p.chainLength := by
  rw [encode, eval_bind, eval_pure] at h
  split at h
  · rw [Option.some.injEq] at h
    rw [← h]
    exact digits_lt p _ i
  · exact absurd h (by simp)

/-- A signature is a counter with a valid encoding and the chains opened at its digits. -/
theorem eval_signFrom_some (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message : Bytes) (attempts start : ℕ) {counter : Counter} {values : Fin p.chains → Digest}
    (h : eval H (signFrom p parameter seed layer tree leaf message attempts start) =
      some (counter, values)) :
    ∃ digit, eval H (encode p parameter layer tree leaf message counter) = some digit ∧
      values = fun i => eval H (chain parameter
        { address layer tree leaf .wotsHash with chainOrHeight := i.val } 0 (digit i)
        (eval H (secrets p parameter seed layer tree leaf) i)) := by
  induction attempts generalizing start with
  | zero =>
    rw [signFrom, eval_pure] at h
    exact absurd h (by simp)
  | succ attempts ih =>
    rw [signFrom, eval_bind] at h
    cases hE : eval H (encode p parameter layer tree leaf message (BitVec.ofNat 32 start)) with
    | none =>
      simp only [hE] at h
      exact ih (start + 1) h
    | some digit =>
      simp only [hE, eval_bind, eval_pure, eval_sequenceFin, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨digit, hE, rfl⟩

/-- **The signature of a key reaches its leaf.** -/
theorem eval_leafFromSignature_sign (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message : Bytes) {counter : Counter} {values : Fin p.chains → Digest}
    (h : eval H (sign p parameter seed layer tree leaf message) = some (counter, values)) :
    eval H (leafFromSignature p parameter layer tree leaf message counter values) =
      some (eval H (publicKey p parameter seed layer tree leaf)) := by
  rw [sign] at h
  obtain ⟨digit, hE, rfl⟩ :=
    eval_signFrom_some H p parameter seed layer tree leaf message counterLimit 0 h
  rw [leafFromSignature, eval_bind, hE]
  simp only [eval_bind, eval_pure, eval_sequenceFin, publicKey]
  refine congrArg some (congrArg (fun ends => eval H (leafHash p parameter layer tree leaf ends))
    (funext fun i => ?_))
  have hlt := lt_of_eval_encode H p parameter layer tree leaf message counter hE i
  have hsplit : p.chainLength - 1 = digit i + (p.chainLength - 1 - digit i) := by omega
  conv_rhs => rw [hsplit, eval_chain_add, Nat.zero_add]

end Sphincs.LeanSphincs.WotsC
