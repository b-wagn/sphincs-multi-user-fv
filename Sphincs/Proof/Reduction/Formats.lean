import Sphincs.Proof.Soundness.Collision

/-!
# The formats of the hash inputs

The four formats of the inputs of the hash function are told apart, and each determines its
parts: by its length, a hash input is a seed derivation (44 bytes), a randomizer derivation
(93 bytes), a call of the message digest (84 bytes) or a tweakable hash (48 bytes and a payload).
A hash output is its two halves.
-/

namespace Sphincs.LeanSphincs

/-! ## Halves -/

/-- The hash output with these halves. -/
def glue (first second : Digest) : HashOutput := (second ++ first : BitVec (128 + 128))

@[simp] theorem firstHalf_glue (first second : Digest) : firstHalf (glue first second) = first := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [firstHalf, glue, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

@[simp] theorem secondHalf_glue (first second : Digest) :
    secondHalf (glue first second) = second := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [secondHalf, glue, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

@[simp] theorem glue_halves (output : HashOutput) :
    glue (firstHalf output) (secondHalf output) = output := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [firstHalf, secondHalf, glue, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases h : i < 128
  · simp [h]
  · have h' : i - 128 < 128 := by omega
    have h'' : 128 + (i - 128) = i := by omega
    simp [h, h', h'']

/-- A hash output is its two halves. -/
def halvesEquiv : HashOutput ≃ Digest × Digest where
  toFun output := (firstHalf output, secondHalf output)
  invFun halves := glue halves.1 halves.2
  left_inv := glue_halves
  right_inv halves := by simp

theorem half_glue (n : ℕ) (first second : Digest) :
    half n (glue first second) = if n % 2 = 0 then first else second := by
  unfold half
  split <;> simp

/-! ## Addresses -/

/-- Every field of the address fits its bytes. -/
structure Address.Fits (address : Address) : Prop where
  layer : address.layer < 2 ^ 32
  tree : address.tree < 2 ^ 96
  keyPair : address.keyPair < 2 ^ 32
  chainOrHeight : address.chainOrHeight < 2 ^ 32
  hashOrIndex : address.hashOrIndex < 2 ^ 32

theorem AddressType.code_injective : Function.Injective AddressType.code := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem AddressType.code_lt (kind : AddressType) : kind.code < 2 ^ 32 := by
  cases kind <;> decide

theorem Address.length_toBytes (address : Address) : address.toBytes.length = 32 := by
  simp [Address.toBytes, length_bytesBE]

/-- Addresses that fit their bytes are told apart. -/
theorem Address.toBytes_injective {a a' : Address} (ha : a.Fits) (ha' : a'.Fits)
    (h : a.toBytes = a'.toBytes) : a = a' := by
  unfold Address.toBytes at h
  obtain ⟨h, h5⟩ := List.append_inj' h (by rw [length_bytesBE, length_bytesBE])
  obtain ⟨h, h4⟩ := List.append_inj' h (by rw [length_bytesBE, length_bytesBE])
  obtain ⟨h, h3⟩ := List.append_inj' h (by rw [length_bytesBE, length_bytesBE])
  obtain ⟨h, h2⟩ := List.append_inj' h (by rw [length_bytesBE, length_bytesBE])
  obtain ⟨h0, h1⟩ := List.append_inj' h (by rw [length_bytesBE, length_bytesBE])
  have e0 := bytesBE_injective 4 ha.layer ha'.layer h0
  have e1 := bytesBE_injective 12 ha.tree ha'.tree h1
  have e2 := AddressType.code_injective
    (bytesBE_injective 4 (AddressType.code_lt _) (AddressType.code_lt _) h2)
  have e3 := bytesBE_injective 4 ha.keyPair ha'.keyPair h3
  have e4 := bytesBE_injective 4 ha.chainOrHeight ha'.chainOrHeight h4
  have e5 := bytesBE_injective 4 ha.hashOrIndex ha'.hashOrIndex h5
  cases a
  cases a'
  simp_all

namespace Hashing

/-! ## Lengths -/

theorem length_tweakableInput (parameter : Digest) (address : Address) (payload : Bytes) :
    (tweakableInput parameter address payload).length = 48 + payload.length := by
  simp only [tweakableInput, List.length_append, length_bytes, Address.length_toBytes]

theorem length_seedInput (seed : Seed) (domain : UInt8) : (seedInput seed domain).length = 44 := by
  simp [seedInput, tag, length_bytes]

theorem length_randomizerInput (prf : HashOutput) (parameter : Digest) (message : Message) :
    (randomizerInput prf parameter message).length = 93 := by
  simp [randomizerInput, framedMessage, tag, length_bytes]

theorem length_digestInput (pk : PublicKey) (message : Message) (call : ℕ) (randomizer : Digest) :
    (digestInput pk message call randomizer).length = 84 := by
  simp [digestInput, length_bytes, length_bytesBE]

/-! ## Parts -/

/-- A tweakable hash input determines its parameter, its address and its payload. -/
theorem tweakableInput_injective {parameter parameter' : Digest} {address address' : Address}
    {payload payload' : Bytes} (ha : address.Fits) (ha' : address'.Fits)
    (h : tweakableInput parameter address payload = tweakableInput parameter' address' payload') :
    parameter = parameter' ∧ address = address' ∧ payload = payload' := by
  unfold tweakableInput at h
  obtain ⟨h, hpayload⟩ := List.append_inj h (by
    simp [length_bytes, Address.length_toBytes])
  obtain ⟨hparameter, haddress⟩ := List.append_inj h (by rw [length_bytes, length_bytes])
  exact ⟨bytes_injective 16 hparameter, Address.toBytes_injective ha ha' haddress, hpayload⟩

/-- A seed derivation determines its seed and its domain. -/
theorem seedInput_injective {seed seed' : Seed} {domain domain' : UInt8}
    (h : seedInput seed domain = seedInput seed' domain') : seed = seed' ∧ domain = domain' := by
  unfold seedInput at h
  obtain ⟨h, hdomain⟩ := List.append_inj' h rfl
  obtain ⟨-, hseed⟩ := List.append_inj h rfl
  exact ⟨bytes_injective 32 hseed, by simpa using hdomain⟩

/-- A randomizer derivation determines its key, its parameter and its message. -/
theorem randomizerInput_injective {prf prf' : HashOutput} {parameter parameter' : Digest}
    {message message' : Message}
    (h : randomizerInput prf parameter message = randomizerInput prf' parameter' message') :
    prf = prf' ∧ parameter = parameter' ∧ message = message' := by
  unfold randomizerInput framedMessage at h
  obtain ⟨h, hframed⟩ := List.append_inj h (by simp [length_bytes])
  obtain ⟨hprf, hparameter⟩ := List.append_inj h (by rw [length_bytes, length_bytes])
  obtain ⟨-, hmessage⟩ := List.append_inj hframed rfl
  exact ⟨bytes_injective 32 hprf, bytes_injective 16 hparameter, bytes_injective 32 hmessage⟩

end Hashing

end Sphincs.LeanSphincs
