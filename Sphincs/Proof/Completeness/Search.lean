import Sphincs.Proof.Completeness.Game
import Sphincs.Proof.Reduction.Formats

/-!
# When the searches of the signer succeed

The signer returns `⊥` only when one of its two searches runs out of attempts: the walk of the
randomizers, or the counters of a WOTS+C key. Both depend on the hash function alone.

* `Lands`: every walk with an odd step finds an index in the kept subtree, whatever the key, the
  message and the start.
* `Encodes`: every input of a given length has a counter whose digits sum to `T`.

Under a hash function with both properties, the signer returns a signature for every key and
every message (`eval_sign_ne_none`).
-/

namespace Sphincs.LeanSphincs

variable (H : HashFun) (p : Params) {F : FewTime}

/-- **Every walk lands.** Under `H`, one of the first `attemptLimit` candidates of every walk
with an odd step has its index in the kept subtree. -/
def Lands : Prop :=
  ∀ (pk : PublicKey) (message : Message) (start step : Digest), step.toNat % 2 = 1 →
    ∃ j < attemptLimit, Merkle.Landed p pk.parameter (MessageDigest.index p
      (bytes 32 (H (Hashing.digestInput pk message 0 (start + (j : Digest) * step)))))

/-- **Every message has a counter.** Under `H`, every byte string `front` of `48 + length`
bytes, a parameter, an address and a message of `length` bytes, has one of the first
`counterLimit` counters whose digits sum to `T`. -/
def Encodes (length : ℕ) : Prop :=
  ∀ front : Bytes, front.length = 48 + length → ∃ c < WotsC.counterLimit,
    ∑ i, WotsC.digits p (firstHalf (H (front ++ bytesBE 4 c))) i = p.targetSum

variable {H p} in
/-- Whether every walk lands depends on the answers to the calls of a digest only. -/
theorem Lands.congr {H' : HashFun} (hL : Lands H p)
    (h : ∀ x : Bytes, x.length = 84 → H' x = H x) : Lands H' p := by
  intro pk message start step hodd
  obtain ⟨j, hj, hland⟩ := hL pk message start step hodd
  refine ⟨j, hj, ?_⟩
  rwa [h _ (Hashing.length_digestInput _ _ _ _)]

variable {H p} in
/-- Whether every message has a counter depends on the answers to the inputs of its length
only. -/
theorem Encodes.congr {H' : HashFun} {length : ℕ} (hE : Encodes H p length)
    (h : ∀ x : Bytes, x.length = 52 + length → H' x = H x) : Encodes H' p length := by
  intro front hfront
  obtain ⟨c, hc, hsum⟩ := hE front hfront
  refine ⟨c, hc, ?_⟩
  rwa [h _ (by rw [List.length_append, hfront, length_bytesBE]; omega)]

/-! ## The walk -/

theorem eval_call (pk : PublicKey) (message : Message) (randomizer : Digest) (i : ℕ) :
    eval H (MessageDigest.call pk message randomizer i) =
      bytes 32 (H (Hashing.digestInput pk message i randomizer)) := by
  rw [MessageDigest.call, eval_bind, eval_pure, eval_hash]

/-- A walk that finds nothing has met no candidate whose index lands. -/
theorem eval_grind_none (sk : SecretKey) (message : Message) (step : Digest) :
    ∀ (attempts : ℕ) (start : Digest),
      eval H (grind p sk message step attempts start) = none →
        ∀ j < attempts, ¬Merkle.Landed p sk.publicKey.parameter (MessageDigest.index p
          (bytes 32 (H (Hashing.digestInput sk.publicKey message 0
            (start + (j : Digest) * step)))))
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | attempts + 1, start, h, j, hj => by
    rw [grind, eval_bind, eval_ite, eval_call] at h
    split at h
    · rw [eval_pure] at h
      exact absurd h (by simp)
    · rename_i hland
      cases j with
      | zero => simpa using hland
      | succ j =>
        have key := eval_grind_none sk message step attempts (start + step) h j
          (Nat.lt_of_succ_lt_succ hj)
        have e : start + ((j + 1 : ℕ) : Digest) * step = start + step + (j : Digest) * step := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rwa [e]

/-! ## The counters -/

theorem eval_encode (parameter : Digest) (layer tree leaf : ℕ) (message : Bytes)
    (counter : Counter) :
    eval H (WotsC.encode p parameter layer tree leaf message counter) =
      if ∑ i, WotsC.digits p (firstHalf (H (Hashing.tweakableInput parameter
          (WotsC.address layer tree leaf .wotsEncoding)
          (message ++ bytesBE 4 counter.toNat)))) i = p.targetSum
      then some (WotsC.digits p (firstHalf (H (Hashing.tweakableInput parameter
        (WotsC.address layer tree leaf .wotsEncoding) (message ++ bytesBE 4 counter.toNat)))))
      else none := by
  rw [WotsC.encode, eval_bind, eval_pure, eval_tweakable]

/-- A search that finds nothing has met no counter whose digits sum to `T`. -/
theorem eval_signFrom_none (parameter : Digest) (seed : Seed) (layer tree leaf : ℕ)
    (message : Bytes) :
    ∀ (attempts counter : ℕ),
      eval H (WotsC.signFrom p parameter seed layer tree leaf message attempts counter) = none →
        ∀ i < attempts, ∑ k, WotsC.digits p (firstHalf (H (Hashing.tweakableInput parameter
          (WotsC.address layer tree leaf .wotsEncoding)
          (message ++ bytesBE 4 (BitVec.ofNat 32 (counter + i)).toNat)))) k ≠ p.targetSum
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | attempts + 1, counter, h, i, hi => by
    rw [WotsC.signFrom, eval_bind, eval_encode] at h
    split at h
    · simp only [eval_bind, eval_pure] at h
      exact absurd h (by simp)
    · rename_i hsum
      cases i with
      | zero => simpa using hsum
      | succ i =>
        have key := eval_signFrom_none parameter seed layer tree leaf message attempts
          (counter + 1) h i (Nat.lt_of_succ_lt_succ hi)
        rwa [Nat.add_assoc, Nat.add_comm 1 i] at key

/-- The bytes of a counter are those of its number. -/
theorem bytesBE_ofNat_toNat (c : ℕ) : bytesBE 4 (BitVec.ofNat 32 c).toNat = bytesBE 4 c := by
  unfold bytesBE
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A key signs every message that has a counter.** -/
theorem eval_wots_sign_ne_none {length : ℕ} (hE : Encodes H p length) (parameter : Digest)
    (seed : Seed) (layer tree leaf : ℕ) {message : Bytes} (hm : message.length = length) :
    eval H (WotsC.sign p parameter seed layer tree leaf message) ≠ none := by
  intro h
  obtain ⟨c, hc, hsum⟩ := hE (bytes 16 parameter ++
      (WotsC.address layer tree leaf .wotsEncoding).toBytes ++ message) (by
    simp only [List.length_append, length_bytes, Address.length_toBytes, hm])
  have key := eval_signFrom_none H p parameter seed layer tree leaf message WotsC.counterLimit 0
    h c hc
  rw [Nat.zero_add, bytesBE_ofNat_toNat] at key
  refine key ?_
  rw [← hsum]
  simp only [Hashing.tweakableInput, List.append_assoc]

/-! ## The signer -/

/-- What a WOTS+C key of layer `j` signs has the length of a node, or of the key of an
instance. -/
theorem length_eval_layerMessage {keyLength : ℕ}
    (hlen : ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ),
      (eval H (F.publicKey parameter seed tree leaf)).length = keyLength)
    (sk : SecretKey) (index j : ℕ) :
    (eval H (layerMessage p F sk index j)).length = if j = 0 then keyLength else 16 := by
  cases j with
  | zero => exact hlen H _ _ _ _
  | succ j =>
    rw [layerMessage, eval_bind, eval_pure, length_bytes]
    rfl

theorem eval_sequenceOption_ne_none {size : ℕ} {α : Fin size → Type}
    (f : (i : Fin size) → Det (Option (α i))) (h : ∀ i, eval H (f i) ≠ none) :
    eval H (sequenceOption f) ≠ none := by
  induction size with
  | zero =>
    rw [sequenceOption, eval_pure]
    simp
  | succ size ih =>
    rw [sequenceOption, eval_bind]
    cases h0 : eval H (f 0) with
    | none => exact absurd h0 (h 0)
    | some first =>
      simp only [eval_bind]
      cases hrest : eval H (sequenceOption fun i => f i.succ) with
      | none => exact absurd hrest (ih (fun i => f i.succ) fun i => h i.succ)
      | some rest => simp

/-- **Under a hash function whose walks land and whose messages have counters, the signer
returns a signature**, for every key and every message. -/
theorem eval_sign_ne_none {keyLength : ℕ}
    (hlen : ∀ (H : HashFun) (parameter : Digest) (seed : Seed) (tree leaf : ℕ),
      (eval H (F.publicKey parameter seed tree leaf)).length = keyLength)
    (hL : Lands H p) (hK : Encodes H p keyLength) (hN : Encodes H p 16) (sk : SecretKey)
    (message : Message) : eval H (sign p F sk message) ≠ none := by
  intro h
  rw [sign, eval_bind] at h
  have hw : eval H (randomizerWalk sk message) =
      (firstHalf (H (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)),
        secondHalf (H (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)) ||| 1) := by
    rw [randomizerWalk, eval_bind, eval_pure, eval_hash]
  simp only [hw, eval_bind] at h
  cases hg : eval H (grind p sk message
      (secondHalf (H (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)) ||| 1)
      attemptLimit
      (firstHalf (H (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)))) with
  | none =>
    obtain ⟨j, hj, hland⟩ := hL sk.publicKey message
      (firstHalf (H (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)))
      (secondHalf (H (Hashing.randomizerInput sk.prf sk.publicKey.parameter message)) ||| 1) (by
        rw [BitVec.toNat_or]
        simp [Nat.or_mod_two_eq_one])
    exact eval_grind_none H p sk message _ attemptLimit _ hg j hj hland
  | some randomizer =>
    simp only [hg, eval_bind] at h
    have hlayers : eval H (sequenceOption fun j => signLayer p F sk (MessageDigest.index p
        (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j) ≠ none := by
      refine eval_sequenceOption_ne_none H _ fun j hj => ?_
      simp only [signLayer, eval_bind] at hj
      cases hs : eval H (WotsC.sign p sk.publicKey.parameter sk.seed j.val
          (treeAt p (MessageDigest.index p
            (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j.val)
          (leafAt p (MessageDigest.index p
            (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j.val)
          (eval H (layerMessage p F sk (MessageDigest.index p
            (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j.val))) with
      | none =>
        have hm := length_eval_layerMessage H p hlen sk (MessageDigest.index p
          (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j.val
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0] at hm
          exact eval_wots_sign_ne_none H p hK _ _ _ _ _ hm hs
        · rw [if_neg hj0] at hm
          exact eval_wots_sign_ne_none H p hN _ _ _ _ _ hm hs
      | some pair =>
        obtain ⟨counter, values⟩ := pair
        simp only [hs, eval_bind, eval_pure] at hj
        exact absurd hj (by simp)
    cases hl : eval H (sequenceOption fun j => signLayer p F sk (MessageDigest.index p
        (eval H (MessageDigest.digest p F sk.publicKey message randomizer))) j) with
    | none => exact hlayers hl
    | some layers =>
      simp only [hl, eval_pure] at h
      exact absurd h (by simp)

end Sphincs.LeanSphincs
