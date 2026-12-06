import Sphincs.Proof.Correctness.Eval

/-!
# Collisions

What a forger needs, short of the secrets of a key: a payload that the key does not hash under
an address, with the hash of the one it does. `Collision` records that such a payload is among
given hashed inputs. Values are told apart by their bytes.
-/

namespace Sphincs.LeanSphincs

theorem length_bytes (byteCount : ℕ) (value : BitVec (8 * byteCount)) :
    (bytes byteCount value).length = byteCount := by
  simp [bytes]

/-- Different values have different bytes. -/
theorem bytes_injective (byteCount : ℕ) : Function.Injective (bytes byteCount) := by
  intro v w h
  have hfun := List.ofFn_injective h
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have hbyte := congrFun hfun ⟨i / 8, by omega⟩
  simp only [UInt8.ofBitVec.injEq] at hbyte
  have hbit := congrArg (fun byte : BitVec 8 => byte.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb'] at hbit
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by omega)
  have hi8 : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  simpa [hlt, hi8] using hbit

/-- Values of one size, written one after the other, are told apart. -/
theorem flatten_bytes_injective (byteCount : ℕ) :
    ∀ {n : ℕ} (f g : Fin n → BitVec (8 * byteCount)),
      (List.ofFn fun i => bytes byteCount (f i)).flatten =
        (List.ofFn fun i => bytes byteCount (g i)).flatten → f = g
  | 0, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, hrest⟩ := List.append_inj h (by rw [length_bytes, length_bytes])
    have ih := flatten_bytes_injective byteCount (fun i => f i.succ) (fun i => g i.succ) hrest
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact bytes_injective byteCount h0
    · exact congrFun ih i

/-- Byte strings of the same lengths, written one after the other, are told apart. -/
theorem flatten_ofFn_injective :
    ∀ {n : ℕ} (f g : Fin n → Bytes), (∀ i, (f i).length = (g i).length) →
      (List.ofFn f).flatten = (List.ofFn g).flatten → f = g
  | 0, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hlen, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, hrest⟩ := List.append_inj h (hlen 0)
    have ih := flatten_ofFn_injective (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hlen i.succ) hrest
    funext i
    exact Fin.cases h0 (fun i => congrFun ih i) i

theorem length_bytesBE (byteCount value : ℕ) : (bytesBE byteCount value).length = byteCount := by
  rw [bytesBE, List.length_reverse, length_bytes]

/-- Integers that fit their bytes are told apart. -/
theorem bytesBE_injective (byteCount : ℕ) {a b : ℕ} (ha : a < 2 ^ (8 * byteCount))
    (hb : b < 2 ^ (8 * byteCount)) (h : bytesBE byteCount a = bytesBE byteCount b) : a = b := by
  have h' := bytes_injective byteCount (List.reverse_injective h)
  have h'' := congrArg BitVec.toNat h'
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h''

/-- Under `address` the key hashes `honest`; `forged` is another payload of the same length,
hashed among `inputs`, with the same hash. -/
structure Collision (H : HashFun) (parameter : Digest) (inputs : List Bytes) (address : Address)
    (forged honest : Bytes) : Prop where
  ne : forged ≠ honest
  mem : Hashing.tweakableInput parameter address forged ∈ inputs
  eq : firstHalf (H (Hashing.tweakableInput parameter address forged)) =
    firstHalf (H (Hashing.tweakableInput parameter address honest))
  len : forged.length = honest.length

/-- A collision among some inputs is one among more. -/
theorem Collision.mono {H : HashFun} {parameter : Digest} {inputs inputs' : List Bytes}
    {address : Address} {forged honest : Bytes}
    (h : Collision H parameter inputs address forged honest) (hsub : inputs ⊆ inputs') :
    Collision H parameter inputs' address forged honest :=
  ⟨h.ne, hsub h.mem, h.eq, h.len⟩

/-- The length of values of one size, written one after the other. -/
theorem length_flatten_bytes (byteCount : ℕ) :
    ∀ {n : ℕ} (f : Fin n → BitVec (8 * byteCount)),
      (List.ofFn fun i => bytes byteCount (f i)).flatten.length = n * byteCount
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, length_bytes,
      length_flatten_bytes byteCount fun i => f i.succ]
    ring

end Sphincs.LeanSphincs
