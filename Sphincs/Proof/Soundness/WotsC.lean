import Sphincs.Proof.Correctness.WotsC
import Sphincs.Proof.Soundness.Collision

/-!
# A WOTS+C signature that reaches the leaf of a key

Chain values that walk to the leaf of a key are the values of its chains at the digits of the
encoding, or the walk hashed a collision. Against the signature of the key, another message or
counter with the same digits is a collision of the encoding, and other digits open some chain
below the position that the signature reveals.
-/

namespace Sphincs.LeanSphincs.WotsC

variable (H : HashFun) (p : Params)

/-! ## Chains -/

/-- The input of the step that leaves position `position` of a chain. -/
def stepInput (parameter : Digest) (address : Address) (position : ℕ) (value : Digest) : Bytes :=
  Hashing.tweakableInput parameter { address with hashOrIndex := position } (bytes 16 value)

/-- A walk hashes one input per step. -/
theorem log_chain (parameter : Digest) (address : Address) (start steps : ℕ) (value : Digest) :
    log H (chain parameter address start steps value) =
      (List.range steps).map fun t =>
        stepInput parameter address (start + t) (eval H (chain parameter address start t value)) := by
  induction steps generalizing start value with
  | zero =>
    rw [chain, log_pure]
    rfl
  | succ steps ih =>
    rw [chain, log_bind, log_tweakable, eval_tweakable, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.singleton_append]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun t _ => ?_)
    · rw [eval_chain_zero, Nat.add_zero]
      rfl
    · simp only [Function.comp]
      rw [eval_chain_succ, Nat.add_assoc, Nat.add_comm 1 t]

theorem stepInput_mem_log (parameter : Digest) (address : Address) (start : ℕ) {steps : ℕ}
    (value : Digest) (h : 0 < steps) :
    stepInput parameter address start value ∈ log H (chain parameter address start steps value) := by
  rw [log_chain]
  refine List.mem_map.mpr ⟨0, List.mem_range.mpr h, ?_⟩
  rw [eval_chain_zero, Nat.add_zero]

/-- One step from the start of a chain. -/
theorem eval_chain_step (parameter : Digest) (address : Address) (position : ℕ)
    (secret : Digest) :
    eval H (chain parameter address 0 (position + 1) secret) =
      firstHalf (H (stepInput parameter address position
        (eval H (chain parameter address 0 position secret)))) := by
  rw [eval_chain_add, eval_chain_succ, eval_chain_zero, Nat.zero_add]
  rfl

/-- **A walk that reaches a position of a chain** started at the value of the chain, or hashed a
collision with one of its steps. -/
theorem chain_sound (parameter : Digest) (address : Address) (secret : Digest)
    {inputs : List Bytes} :
    ∀ (steps start : ℕ) (value : Digest),
      log H (chain parameter address start steps value) ⊆ inputs →
      eval H (chain parameter address start steps value) =
        eval H (chain parameter address 0 (start + steps) secret) →
      value = eval H (chain parameter address 0 start secret) ∨
        ∃ position forged, start ≤ position ∧ position < start + steps ∧
          Collision H parameter inputs { address with hashOrIndex := position } (bytes 16 forged)
            (bytes 16 (eval H (chain parameter address 0 position secret)))
  | 0, start, value, _, h => by
    rw [eval_chain_zero, Nat.add_zero] at h
    exact Or.inl h
  | steps + 1, start, value, hlog, h => by
    have hfirst : stepInput parameter address start value ∈ inputs :=
      hlog (stepInput_mem_log H parameter address start value (Nat.succ_pos steps))
    rw [chain, log_bind, log_tweakable, eval_tweakable] at hlog
    have harith : start + (steps + 1) = start + 1 + steps := by omega
    rw [eval_chain_succ, harith] at h
    rcases chain_sound parameter address secret steps (start + 1) _
        (fun x hx => hlog (List.mem_append_right _ hx)) h with hnext | ⟨position, forged, h1, h2, hc⟩
    · by_cases hv : value = eval H (chain parameter address 0 start secret)
      · exact Or.inl hv
      · refine Or.inr ⟨start, value, le_rfl, by omega, ⟨fun hb => hv (bytes_injective 16 hb),
          hfirst, ?_, by rw [length_bytes, length_bytes]⟩⟩
        rw [eval_chain_step] at hnext
        exact hnext
    · exact Or.inr ⟨position, forged, by omega, by omega, hc⟩

/-! ## The encoding -/

/-- Every bit of a hash lies in one digit. -/
theorem digit_position (w n : ℕ) (hw : w ∣ 8) (hpos : 0 < w) (hn : n < 128) :
    ∃ i, i < 128 / w ∧
      8 * (i / (8 / w)) + (8 - w) - w * (i % (8 / w)) + n % w = n ∧ n % w < w := by
  have hle : w ≤ 8 := Nat.le_of_dvd (by norm_num) hw
  refine ⟨8 / w * (n / w / (8 / w)) + (8 / w - 1 - n / w % (8 / w)), ?_, ?_, Nat.mod_lt _ hpos⟩ <;>
    interval_cases w <;> simp only [Nat.reduceDiv, Nat.reduceSub] at * <;> omega

/-- The digits determine the hash. -/
theorem digits_injective (hp : p.Valid) : Function.Injective (digits p) := by
  intro D D' h
  refine BitVec.eq_of_getLsbD_eq fun n hn => ?_
  obtain ⟨i, hi, hoff, hlt⟩ :=
    digit_position p.winternitzBits n hp.winternitzBits_dvd hp.winternitzBits_pos hn
  have hchains : 128 / p.winternitzBits = p.chains := by
    rw [← hp.chains_mul, Nat.mul_div_cancel _ hp.winternitzBits_pos]
  have hD := congrFun h ⟨i, hchains ▸ hi⟩
  have hbv : D.extractLsb' (digitOffset p i) p.winternitzBits =
      D'.extractLsb' (digitOffset p i) p.winternitzBits := BitVec.eq_of_toNat_eq hD
  have hbit := congrArg (fun v => v.getLsbD (n % p.winternitzBits)) hbv
  simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and] at hbit
  rw [digitOffset, hoff] at hbit
  exact hbit

/-- The input of the encoding of a message with a counter. -/
def encodeInput (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes) (counter : Counter) :
    Bytes :=
  Hashing.tweakableInput parameter (address layer tree leaf .wotsEncoding)
    (message ++ bytesBE 4 counter.toNat)

theorem log_encode (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) :
    log H (encode p parameter layer tree leaf message counter) =
      [encodeInput parameter layer tree leaf message counter] := by
  rw [encode, log_bind, log_tweakable, log_pure, List.append_nil]
  rfl

/-- A valid encoding is the digits of its hash, and they sum to the target. -/
theorem eval_encode_some (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) {digit : Fin p.chains → ℕ}
    (h : eval H (encode p parameter layer tree leaf message counter) = some digit) :
    digit = digits p (firstHalf (H (encodeInput parameter layer tree leaf message counter))) ∧
      ∑ i, digit i = p.targetSum := by
  rw [encode, eval_bind, eval_pure, eval_tweakable] at h
  split at h
  · rename_i hsum
    rw [Option.some.injEq] at h
    subst h
    exact ⟨rfl, hsum⟩
  · exact absurd h (by simp)

theorem encodePayload_injective {message message' : Bytes} {counter counter' : Counter}
    (h : message' ++ bytesBE 4 counter'.toNat = message ++ bytesBE 4 counter.toNat) :
    message' = message ∧ counter' = counter := by
  obtain ⟨hm, hc⟩ := List.append_inj' h (by rw [length_bytesBE, length_bytesBE])
  exact ⟨hm, BitVec.eq_of_toNat_eq (bytesBE_injective 4 counter'.isLt counter.isLt hc)⟩

/-! ## Keys -/

/-- The value at `position` of chain `i` of a key. -/
def chainValue (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) (i : Fin p.chains)
    (position : ℕ) : Digest :=
  eval H (chain parameter { address layer tree leaf .wotsHash with chainOrHeight := i.val } 0
    position (eval H (secrets p parameter seed layer tree leaf) i))

/-- The input of the leaf of a key: its chain ends. -/
def leafInput (parameter : Digest) (layer tree leaf : ℕ) (ends : Fin p.chains → Digest) : Bytes :=
  Hashing.tweakableInput parameter (address layer tree leaf .wotsPk)
    (List.ofFn fun i => bytes 16 (ends i)).flatten

theorem eval_leafHash (parameter : Digest) (layer tree leaf : ℕ) (ends : Fin p.chains → Digest) :
    eval H (leafHash p parameter layer tree leaf ends) =
      firstHalf (H (leafInput p parameter layer tree leaf ends)) := by
  rw [leafHash, eval_tweakable]
  rfl

theorem log_leafHash (parameter : Digest) (layer tree leaf : ℕ) (ends : Fin p.chains → Digest) :
    log H (leafHash p parameter layer tree leaf ends) =
      [leafInput p parameter layer tree leaf ends] := by
  rw [leafHash, log_tweakable]
  rfl

theorem eval_publicKey (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ) :
    eval H (publicKey p parameter seed layer tree leaf) =
      firstHalf (H (leafInput p parameter layer tree leaf fun i =>
        chainValue H p parameter seed layer tree leaf i (p.chainLength - 1))) := by
  rw [publicKey]
  simp only [eval_bind, eval_sequenceFin]
  rw [eval_leafHash]
  rfl

/-- The signature of a key opens its chains at the digits of the encoding. -/
theorem eval_sign_some (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message : Bytes) {counter : Counter} {values : Fin p.chains → Digest}
    (h : eval H (sign p parameter seed layer tree leaf message) = some (counter, values)) :
    ∃ digit, eval H (encode p parameter layer tree leaf message counter) = some digit ∧
      values = fun i => chainValue H p parameter seed layer tree leaf i (digit i) := by
  rw [sign] at h
  exact eval_signFrom_some H p parameter seed layer tree leaf message counterLimit 0 h

/-! ## Signatures -/

/-- What the verifier hashes: the encoding, the walks, and the leaf. -/
theorem mem_log_leafFromSignature (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) (values : Fin p.chains → Digest) {digit : Fin p.chains → ℕ}
    (hE : eval H (encode p parameter layer tree leaf message counter) = some digit) (x : Bytes) :
    x ∈ log H (leafFromSignature p parameter layer tree leaf message counter values) ↔
      x = encodeInput parameter layer tree leaf message counter ∨
      (∃ i : Fin p.chains, x ∈ log H (chain parameter
        { address layer tree leaf .wotsHash with chainOrHeight := i.val } (digit i)
        (p.chainLength - 1 - digit i) (values i))) ∨
      x = leafInput p parameter layer tree leaf fun i => eval H (chain parameter
        { address layer tree leaf .wotsHash with chainOrHeight := i.val } (digit i)
        (p.chainLength - 1 - digit i) (values i)) := by
  rw [leafFromSignature, log_bind, hE]
  simp only [log_bind, log_pure, eval_sequenceFin, List.mem_append, mem_log_sequenceFin,
    List.append_nil, log_encode, log_leafHash, List.mem_singleton]

theorem eval_leafFromSignature_some (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) (values : Fin p.chains → Digest) {digit : Fin p.chains → ℕ}
    (hE : eval H (encode p parameter layer tree leaf message counter) = some digit) :
    eval H (leafFromSignature p parameter layer tree leaf message counter values) =
      some (firstHalf (H (leafInput p parameter layer tree leaf fun i => eval H (chain parameter
        { address layer tree leaf .wotsHash with chainOrHeight := i.val } (digit i)
        (p.chainLength - 1 - digit i) (values i))))) := by
  rw [leafFromSignature, eval_bind, hE]
  simp only [eval_bind, eval_pure, eval_sequenceFin, eval_leafHash]

/-- A leaf that a signature reaches is the hash of chain ends that the verifier hashed. -/
theorem eval_leafFromSignature_eq_some (parameter : Digest) (layer tree leaf : ℕ)
    (message : Bytes) (counter : Counter) (values : Fin p.chains → Digest) {leafValue : Digest}
    (h : eval H (leafFromSignature p parameter layer tree leaf message counter values) =
      some leafValue) :
    ∃ ends, leafValue = firstHalf (H (leafInput p parameter layer tree leaf ends)) ∧
      leafInput p parameter layer tree leaf ends ∈
        log H (leafFromSignature p parameter layer tree leaf message counter values) := by
  cases hE : eval H (encode p parameter layer tree leaf message counter) with
  | none =>
    rw [leafFromSignature, eval_bind, hE] at h
    simp only [eval_pure] at h
    exact absurd h (by simp)
  | some digit =>
    rw [eval_leafFromSignature_some H p parameter layer tree leaf message counter values hE,
      Option.some.injEq] at h
    exact ⟨_, h.symm, (mem_log_leafFromSignature H p parameter layer tree leaf message counter
      values hE _).mpr (Or.inr (Or.inr rfl))⟩

/-- **A signature that reaches the leaf of a key** has a valid encoding, and it hashed a
collision with the chain ends of the key, or it hashed these ends and its values are those of
the chains at the digits, or a walk hashed a collision with a step of a chain. -/
theorem leafFromSignature_sound (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message : Bytes) (counter : Counter) (values : Fin p.chains → Digest) {inputs : List Bytes}
    (hinputs : log H (leafFromSignature p parameter layer tree leaf message counter values) ⊆
      inputs)
    (h : eval H (leafFromSignature p parameter layer tree leaf message counter values) =
      some (eval H (publicKey p parameter seed layer tree leaf))) :
    ∃ digit, eval H (encode p parameter layer tree leaf message counter) = some digit ∧
      ((∃ forged, Collision H parameter inputs (address layer tree leaf .wotsPk) forged
          (List.ofFn fun i => bytes 16
            (chainValue H p parameter seed layer tree leaf i (p.chainLength - 1))).flatten) ∨
        (leafInput p parameter layer tree leaf (fun i =>
            chainValue H p parameter seed layer tree leaf i (p.chainLength - 1)) ∈ inputs ∧
          ((∀ i, values i = chainValue H p parameter seed layer tree leaf i (digit i)) ∨
            ∃ (i : Fin p.chains) (position : ℕ) (forged : Digest), digit i ≤ position ∧
              position < p.chainLength - 1 ∧
              Collision H parameter inputs
                { address layer tree leaf .wotsHash with
                  chainOrHeight := i.val, hashOrIndex := position }
                (bytes 16 forged)
                (bytes 16 (chainValue H p parameter seed layer tree leaf i position))))) := by
  cases hE : eval H (encode p parameter layer tree leaf message counter) with
  | none =>
    rw [leafFromSignature, eval_bind, hE] at h
    simp only [eval_pure] at h
    exact absurd h (by simp)
  | some digit =>
    refine ⟨digit, rfl, ?_⟩
    have hlt := lt_of_eval_encode H p parameter layer tree leaf message counter hE
    have hmem := fun x => (mem_log_leafFromSignature H p parameter layer tree leaf message counter
      values hE x).mpr
    rw [eval_leafFromSignature_some H p parameter layer tree leaf message counter values hE,
      eval_publicKey, Option.some.injEq] at h
    by_cases hends : (fun i => eval H (chain parameter
        { address layer tree leaf .wotsHash with chainOrHeight := i.val } (digit i)
        (p.chainLength - 1 - digit i) (values i))) =
        fun i => chainValue H p parameter seed layer tree leaf i (p.chainLength - 1)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← hends]
        exact hinputs (hmem _ (Or.inr (Or.inr rfl)))
      · by_cases hall : ∀ i, values i = chainValue H p parameter seed layer tree leaf i (digit i)
        · exact Or.inl hall
        · push Not at hall
          obtain ⟨i, hi⟩ := hall
          have hsum : digit i + (p.chainLength - 1 - digit i) = p.chainLength - 1 := by
            have := hlt i
            omega
          have hend := congrFun hends i
          rcases chain_sound H parameter
              { address layer tree leaf .wotsHash with chainOrHeight := i.val }
              (eval H (secrets p parameter seed layer tree leaf) i) (p.chainLength - 1 - digit i)
              (digit i) (values i)
              (fun x hx => hinputs (hmem x (Or.inr (Or.inl ⟨i, hx⟩))))
              (by rw [hsum]; exact hend) with hv | ⟨position, forged, h1, h2, hc⟩
          · exact absurd hv hi
          · exact Or.inr ⟨i, position, forged, h1, by omega, hc⟩
    · refine Or.inl ⟨_, fun hflat => hends (flatten_bytes_injective 16 _ _ hflat), ?_, h,
        by rw [length_flatten_bytes, length_flatten_bytes]⟩
      exact hinputs (hmem _ (Or.inr (Or.inr rfl)))

/-- **Against the signature of a key.** A signature whose values are those of the chains at its
digits has the message and the counter of the key's signature, or its encoding collides with
that one, or it hashed a step of a chain below the position that the key's signature opens. -/
theorem forged_encoding (hp : p.Valid) (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message message' : Bytes) (counter counter' : Counter) (values' : Fin p.chains → Digest)
    {digit digit' : Fin p.chains → ℕ} {inputs : List Bytes}
    (hE : eval H (encode p parameter layer tree leaf message counter) = some digit)
    (hE' : eval H (encode p parameter layer tree leaf message' counter') = some digit')
    (hvalues : ∀ i, values' i = chainValue H p parameter seed layer tree leaf i (digit' i))
    (hinputs : log H (leafFromSignature p parameter layer tree leaf message' counter' values') ⊆
      inputs) :
    (message' = message ∧ counter' = counter) ∨
      (message' ++ bytesBE 4 counter'.toNat ≠ message ++ bytesBE 4 counter.toNat ∧
        Hashing.tweakableInput parameter (address layer tree leaf .wotsEncoding)
          (message' ++ bytesBE 4 counter'.toNat) ∈ inputs ∧
        firstHalf (H (Hashing.tweakableInput parameter (address layer tree leaf .wotsEncoding)
          (message' ++ bytesBE 4 counter'.toNat))) =
        firstHalf (H (Hashing.tweakableInput parameter (address layer tree leaf .wotsEncoding)
          (message ++ bytesBE 4 counter.toNat)))) ∨
      ∃ i, digit' i < digit i ∧
        stepInput parameter { address layer tree leaf .wotsHash with chainOrHeight := i.val }
          (digit' i) (chainValue H p parameter seed layer tree leaf i (digit' i)) ∈ inputs := by
  have hmem := fun x => (mem_log_leafFromSignature H p parameter layer tree leaf message' counter'
    values' hE' x).mpr
  obtain ⟨hdigit, hsum⟩ := eval_encode_some H p parameter layer tree leaf message counter hE
  obtain ⟨hdigit', hsum'⟩ := eval_encode_some H p parameter layer tree leaf message' counter' hE'
  by_cases hd : digit' = digit
  · by_cases hmc : message' = message ∧ counter' = counter
    · exact Or.inl hmc
    · refine Or.inr (Or.inl ⟨fun hpay => hmc (encodePayload_injective hpay),
        hinputs (hmem _ (Or.inl rfl)), ?_⟩)
      rw [hdigit, hdigit'] at hd
      exact digits_injective p hp hd
  · refine Or.inr (Or.inr ?_)
    by_contra hno
    push Not at hno
    have hle : ∀ i, digit i ≤ digit' i := fun i => by
      by_contra hlt
      have hlt' : digit' i < digit i := by omega
      have hpos : 0 < p.chainLength - 1 - digit' i := by
        have := lt_of_eval_encode H p parameter layer tree leaf message counter hE i
        omega
      refine hno i hlt' (hinputs (hmem _ (Or.inr (Or.inl ⟨i, ?_⟩))))
      rw [hvalues i]
      exact stepInput_mem_log H parameter _ (digit' i) _ hpos
    obtain ⟨i, hi⟩ : ∃ i, digit' i ≠ digit i := by
      by_contra hall
      push Not at hall
      exact hd (funext hall)
    have hlt : ∑ i, digit i < ∑ i, digit' i :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, by have := hle i; omega⟩
    omega

end Sphincs.LeanSphincs.WotsC
