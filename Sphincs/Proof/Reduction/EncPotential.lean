import Sphincs.Proof.Reduction.LazyPotential

/-!
# The potential of the collisions with signed encodings

A WOTS+C key signs the first valid encoding of its message. The event `EncColl` is a collision
with it: the encoding with another counter has the same value, or the random oracle gave an
answer with this first half under the address of the encodings of the key.

The potential is a sum over the keys of all users (`encPot`). For a key whose first valid
encoding is revealed it is the indicator of its collision (`KeyColl`). For any other key it is a
deposit (`deposit`): the share of the valid encodings that the random oracle already gave under
the address of its encodings. When the counter of the key is searched, its first valid encoding
is uniform among the valid ones, so it meets one of these answers with the probability of the
deposit.

The potential depends on the revealed encodings and on the random oracle at the inputs of
encodings only, and such an input is not as long as a call of the message digest. An answer of
the random oracle is under the address of the encodings of one key of every user with the
parameter of the input, so it raises the potential by at most `sharing pk / 2^128`.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser Sphincs.Cover

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

/-! ## The valid encodings and the first one -/

variable (p) in
/-- The valid encodings. -/
noncomputable def validSet : Finset Digest :=
  Finset.univ.filter fun d => (validDigits p d).isSome = true

theorem mem_validSet {d : Digest} : d ∈ validSet p ↔ (validDigits p d).isSome = true := by
  simp [validSet]

variable {known known' : ∀ c, Option ((hypertree hp S).Val N c)} {u : Fin N} {key : KeyAt p}

/-- A key has one first valid encoding. -/
theorem FirstValid.unique {c c' : Counter} {d d' : Digest} (h : FirstValid known u key c d)
    (h' : FirstValid known u key c' d') : c = c' ∧ d = d' := by
  have hlt : ∀ {a a' : Counter} {e e' : Digest}, FirstValid known u key a e →
      FirstValid known u key a' e' → ¬ a.toNat < a'.toNat := by
    intro a a' e e' ha ha' hlt
    obtain ⟨e'', hk, hinv⟩ := ha'.2.2 a.toNat hlt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ha.1] at hk
    have hval := ha.2.1
    rw [Option.some.inj hk, hinv] at hval
    exact absurd hval (by simp)
  have hc : c = c' := BitVec.eq_of_toNat_eq (by
    have h1 := hlt h h'
    have h2 := hlt h' h
    omega)
  subst hc
  exact ⟨rfl, Option.some.inj (h.1.symm.trans h'.1)⟩

/-- The first valid encoding of a key depends on the revealed encodings of the key only. -/
theorem firstValid_congr (hk : ∀ c, known' (encC u key c) = known (encC u key c)) (c : Counter)
    (d : Digest) : FirstValid known' u key c d ↔ FirstValid known u key c d := by
  unfold FirstValid
  simp only [hk]

/-! ## The potential of a key -/

/-- The address of the encodings of a key. -/
abbrev encAddr (key : KeyAt p) : Address :=
  WotsC.address key.layer.val key.tree.val key.leaf.val .wotsEncoding

theorem encAddr_injective {key key' : KeyAt p} (h : encAddr key = encAddr key') : key = key' := by
  have h' : (HNode.enc key 0).addr 0 = (HNode.enc key' 0).addr 0 := h
  rcases HNode.eq_of_addr_eq h' with h1 | ⟨k, c, c', h1, h2⟩
  · injection h1
  · injection h1 with h1 _
    injection h2 with h2 _
    exact h1.trans h2.symm

theorem encAddr_fits (hp : p.Valid) (key : KeyAt p) : (encAddr key).Fits :=
  (HNode.enc key 0).fits hp 0

/-- The random oracle gave an answer with first half `d` to a payload under the address of the
encodings of the key, the payload not 36 bytes long. -/
def Hit (pk : Fin N → PublicKey) (base : Eager.Cache Bytes HashOutput) (u : Fin N)
    (key : KeyAt p) (d : Digest) : Prop :=
  ∃ (payload : Bytes) (y : HashOutput), payload.length ≠ 36 ∧
    base (Hashing.tweakableInput (pk u).parameter (encAddr key) payload) = some y ∧
    firstHalf y = d

/-- **The collision of a key**: its first valid encoding is the encoding with another counter,
or the first half of an answer of the random oracle under the address of its encodings. -/
def KeyColl (pk : Fin N → PublicKey) (known : ∀ c, Option ((hypertree hp S).Val N c))
    (base : Eager.Cache Bytes HashOutput) (u : Fin N) (key : KeyAt p) : Prop :=
  ∃ c d, FirstValid known u key c d ∧
    ((∃ c' : Counter, c' ≠ c ∧ known (encC u key c') = some d) ∨ Hit pk base u key d)

open Classical in
/-- **The deposit of a key**: the share of the valid encodings that the random oracle gave under
the address of the encodings of the key. -/
noncomputable def deposit (pk : Fin N → PublicKey) (base : Eager.Cache Bytes HashOutput)
    (u : Fin N) (key : KeyAt p) : ℝ≥0∞ :=
  (((validSet p).filter fun d => Hit pk base u key d).card : ℝ≥0∞) / (validSet p).card

open Classical in
/-- **The potential of a key**: the indicator of its collision once its first valid encoding is
revealed, its deposit before. -/
noncomputable def keyPot (pk : Fin N → PublicKey) (known : ∀ c, Option ((hypertree hp S).Val N c))
    (base : Eager.Cache Bytes HashOutput) (u : Fin N) (key : KeyAt p) : ℝ≥0∞ :=
  if ∃ c d, FirstValid known u key c d then (if KeyColl pk known base u key then 1 else 0)
  else deposit pk base u key

/-- **The potential of the collisions with signed encodings**: the sum over the keys of all
users. -/
noncomputable def encPot (pk : Fin N → PublicKey)
    (known : ∀ c, Option ((hypertree hp S).Val N c)) (base : Eager.Cache Bytes HashOutput) :
    ℝ≥0∞ :=
  ∑ uk : Fin N × KeyAt p, keyPot pk known base uk.1 uk.2

variable {pk : Fin N → PublicKey} {base base' : Eager.Cache Bytes HashOutput}

/-- The potential of a key is at most that of all keys. -/
theorem keyPot_le_encPot (u : Fin N) (key : KeyAt p) :
    keyPot pk known base u key ≤ encPot pk known base := by
  have h := Finset.single_le_sum
    (f := fun uk : Fin N × KeyAt p => keyPot pk known base uk.1 uk.2)
    (s := Finset.univ) (fun _ _ => zero_le) (Finset.mem_univ (u, key))
  exact h

/-- **The potential bounds the event.** -/
theorem indicator_encColl_le (h : Layout.KnownParams pk known) :
    (open Classical in if EncColl known base then (1 : ℝ≥0∞) else 0) ≤ encPot pk known base := by
  classical
  split
  · rename_i henc
    obtain ⟨u, key, c, d, hfv, hcoll⟩ := henc
    have hkc : KeyColl pk known base u key := by
      refine ⟨c, d, hfv, ?_⟩
      rcases hcoll with hother | ⟨P, payload, y, hlen, hP, hbase, hy⟩
      · exact Or.inl hother
      · have hPeq : P = (pk u).parameter := Option.some.inj (hP.symm.trans (h.params u))
        rw [hPeq] at hbase
        exact Or.inr ⟨payload, y, hlen, hbase, hy⟩
    have hone : keyPot pk known base u key = 1 := by
      unfold keyPot
      rw [if_pos ⟨c, d, hfv⟩, if_pos hkc]
    exact hone.symm.le.trans (keyPot_le_encPot u key)
  · exact zero_le

/-! ## What the potential depends on -/

theorem hit_congr (hb : ∀ payload : Bytes, payload.length ≠ 36 →
      base' (Hashing.tweakableInput (pk u).parameter (encAddr key) payload) =
        base (Hashing.tweakableInput (pk u).parameter (encAddr key) payload)) (d : Digest) :
    Hit pk base' u key d ↔ Hit pk base u key d := by
  constructor
  · rintro ⟨payload, y, hlen, hy, hd⟩
    exact ⟨payload, y, hlen, by rw [← hb payload hlen]; exact hy, hd⟩
  · rintro ⟨payload, y, hlen, hy, hd⟩
    exact ⟨payload, y, hlen, by rw [hb payload hlen]; exact hy, hd⟩

/-- The potential of a key depends on the revealed encodings of the key and on the answers of
the random oracle under the address of its encodings. -/
theorem keyPot_congr (hk : ∀ c, known' (encC u key c) = known (encC u key c))
    (hb : ∀ payload : Bytes, payload.length ≠ 36 →
      base' (Hashing.tweakableInput (pk u).parameter (encAddr key) payload) =
        base (Hashing.tweakableInput (pk u).parameter (encAddr key) payload)) :
    keyPot pk known' base' u key = keyPot pk known base u key := by
  have h1 : (∃ c d, FirstValid known' u key c d) ↔ ∃ c d, FirstValid known u key c d := by
    simp only [firstValid_congr hk]
  have h2 : KeyColl pk known' base' u key ↔ KeyColl pk known base u key := by
    unfold KeyColl
    simp only [firstValid_congr hk, hk, hit_congr hb]
  have h3 : deposit pk base' u key = deposit pk base u key := by
    classical
    unfold deposit
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞) / (validSet p).card)
      (congrArg Finset.card (Finset.filter_congr fun d _ => hit_congr hb d))
  unfold keyPot
  classical
  exact if_congr h1 (if_congr h2 rfl rfl) h3

theorem encPot_congr (hk : ∀ u key c, known' (encC u key c) = known (encC u key c))
    (hb : ∀ (u : Fin N) (key : KeyAt p) (payload : Bytes), payload.length ≠ 36 →
      base' (Hashing.tweakableInput (pk u).parameter (encAddr key) payload) =
        base (Hashing.tweakableInput (pk u).parameter (encAddr key) payload)) :
    encPot pk known' base' = encPot pk known base :=
  Finset.sum_congr rfl fun uk _ => keyPot_congr (hk uk.1 uk.2) (hb uk.1 uk.2)

/-- The input of an encoding with a payload that is not 36 bytes long is no call of a message
digest. -/
theorem not_isDigestInput_enc (P : Digest) (address : Address) {payload : Bytes}
    (hlen : payload.length ≠ 36) : ¬ IsDigestInput (Hashing.tweakableInput P address payload) := by
  rintro ⟨pk, message, call, randomizer, h⟩
  have hl := congrArg List.length h
  rw [Hashing.length_tweakableInput, Hashing.length_digestInput] at hl
  omega

/-- **Calls of message digests leave the potential.** -/
theorem encPot_of_digestFrame {z w : SimState hp S N} (h : DigestFrame z w) :
    encPot pk w.2.known w.2.base = encPot pk z.2.known z.2.base :=
  encPot_congr (fun u key c => by rw [h.known])
    fun u key payload hlen => h.base _ (not_isDigestInput_enc _ _ hlen)

/-! ## One key grows -/

/-- The potentials of all keys but one are kept and that of the one grows by `δ`: the potential
grows by `δ`. -/
theorem encPot_le_add_of_key (u₀ : Fin N) (key₀ : KeyAt p) (δ : ℝ≥0∞)
    (hother : ∀ u key, (u, key) ≠ (u₀, key₀) →
      keyPot pk known' base' u key = keyPot pk known base u key)
    (hkey : keyPot pk known' base' u₀ key₀ ≤ keyPot pk known base u₀ key₀ + δ) :
    encPot pk known' base' ≤ encPot pk known base + δ := by
  classical
  unfold encPot
  calc ∑ uk : Fin N × KeyAt p, keyPot pk known' base' uk.1 uk.2
      ≤ ∑ uk : Fin N × KeyAt p,
          (keyPot pk known base uk.1 uk.2 + if uk = (u₀, key₀) then δ else 0) :=
        Finset.sum_le_sum fun uk _ => by
          by_cases h : uk = (u₀, key₀)
          · subst h
            rw [if_pos rfl]
            exact hkey
          · rw [if_neg h, add_zero]
            exact (hother uk.1 uk.2 h).le
    _ = ∑ uk : Fin N × KeyAt p, keyPot pk known base uk.1 uk.2 + δ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (u₀, key₀) fun _ => δ,
          if_pos (Finset.mem_univ _)]

/-- A uniform digest is a given one with probability `2^-128`. -/
theorem average_eq_digest (d : Digest) :
    average (fun v : Digest => if v = d then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ 128 := by
  rw [average_indicator, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton,
    show Fintype.card Digest = Fintype.card (BitVec 128) from rfl, Fintype.card_bitVec]
  norm_num

/-- The first half of a uniform output is uniform. -/
theorem average_firstHalf (f : Digest → ℝ≥0∞) :
    average (fun y : HashOutput => f (firstHalf y)) = average f := by
  let e : Digest × Digest ≃ HashOutput :=
    ⟨fun ab => glue ab.1 ab.2, fun y => (firstHalf y, secondHalf y), fun ab => by simp,
      fun y => glue_halves y⟩
  rw [← average_equiv e, average_prod]
  simp only [e, Equiv.coe_fn_mk, firstHalf_glue]
  exact congrArg average (funext fun a => average_const _)

/-! ## A new encoding of a key whose first valid encoding is revealed -/

/-- **A new encoding of a key whose first valid encoding is revealed**: the potential grows only
if the new encoding is the first valid one. -/
theorem encPot_reveal_le {c₀ c : Counter} {d : Digest} (hfv : FirstValid known u key c d)
    (hnone : known (encC u key c₀) = none) (v : Digest) :
    encPot pk (Function.update known (encC u key c₀) (some v)) base ≤
      encPot pk known base + if v = d then 1 else 0 := by
  classical
  have hle : KnownLE known (Function.update known (encC u key c₀) (some v)) := by
    intro c' r hc'
    have hne : c' ≠ encC u key c₀ := fun h => by
      subst h
      rw [hnone] at hc'
      exact absurd hc' (by simp)
    rw [Function.update_of_ne hne]
    exact hc'
  refine encPot_le_add_of_key u key _
    (fun u' key' hne => keyPot_congr (fun c' => ?_) fun _ _ => rfl) ?_
  · refine Function.update_of_ne (fun h => hne ?_) _ _
    obtain ⟨h1, h2, -⟩ := encC_inj h
    rw [h1, h2]
  · have hfv' := hfv.mono hle
    have hex : ∃ c d, FirstValid known u key c d := ⟨c, d, hfv⟩
    have hex' : ∃ c d, FirstValid (Function.update known (encC u key c₀) (some v)) u key c d :=
      ⟨c, d, hfv'⟩
    unfold keyPot
    rw [if_pos hex', if_pos hex]
    by_cases hcoll : KeyColl pk (Function.update known (encC u key c₀) (some v)) base u key
    · rw [if_pos hcoll]
      obtain ⟨c₁, d₁, hfv₁, hc⟩ := hcoll
      obtain ⟨hc₁, hd₁⟩ := hfv₁.unique hfv'
      rw [hc₁, hd₁] at hc
      rcases hc with ⟨c', hc', hk⟩ | hhit
      · by_cases hcc : c' = c₀
        · subst hcc
          rw [Function.update_self] at hk
          have hvd : v = d := Option.some.inj hk
          rw [if_pos hvd]
          exact le_add_self
        · rw [Function.update_of_ne (fun h => hcc (encC_inj h).2.2)] at hk
          have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inl ⟨c', hc', hk⟩⟩
          rw [if_pos hkc]
          exact le_self_add
      · have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inr hhit⟩
        rw [if_pos hkc]
        exact le_self_add
    · rw [if_neg hcoll]
      exact zero_le

/-! ## A new answer of the random oracle -/

/-- The input of an encoding of the key, with a payload that is not 36 bytes long. -/
def EncInput (pk : Fin N → PublicKey) (u : Fin N) (key : KeyAt p) (x : Bytes) : Prop :=
  ∃ payload : Bytes, payload.length ≠ 36 ∧
    x = Hashing.tweakableInput (pk u).parameter (encAddr key) payload

/-- An answer to an input of an encoding of the key adds the first half of the answer. -/
theorem hit_cacheQuery {x : Bytes} (hx : EncInput pk u key x) (hbase : base x = none)
    (y : HashOutput) (d : Digest) :
    Hit pk (base.cacheQuery x y) u key d ↔ Hit pk base u key d ∨ firstHalf y = d := by
  obtain ⟨payload₀, hlen₀, rfl⟩ := hx
  constructor
  · rintro ⟨payload, y', hlen, hy', hd⟩
    by_cases hpay : Hashing.tweakableInput (pk u).parameter (encAddr key) payload =
        Hashing.tweakableInput (pk u).parameter (encAddr key) payload₀
    · rw [hpay, QueryCache.cacheQuery_self] at hy'
      rw [← Option.some.inj hy'] at hd
      exact Or.inr hd
    · rw [QueryCache.cacheQuery_of_ne _ _ hpay] at hy'
      exact Or.inl ⟨payload, y', hlen, hy', hd⟩
  · rintro (⟨payload, y', hlen, hy', hd⟩ | hd)
    · have hne : Hashing.tweakableInput (pk u).parameter (encAddr key) payload ≠
          Hashing.tweakableInput (pk u).parameter (encAddr key) payload₀ := fun h => by
        rw [h, hbase] at hy'
        exact absurd hy' (by simp)
      exact ⟨payload, y', hlen, by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hy', hd⟩
    · exact ⟨payload₀, y, hlen₀, QueryCache.cacheQuery_self _ _ _, hd⟩

/-- An answer to an input of an encoding of the key lets its deposit grow only if the first half
of the answer is a valid encoding, by one of the valid encodings. -/
theorem deposit_cacheQuery_le {x : Bytes} (hx : EncInput pk u key x) (hbase : base x = none)
    (y : HashOutput) :
    deposit pk (base.cacheQuery x y) u key ≤ deposit pk base u key +
      (if firstHalf y ∈ validSet p then 1 else 0) / (validSet p).card := by
  classical
  unfold deposit
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have hsub : ((validSet p).filter fun d => Hit pk (base.cacheQuery x y) u key d) ⊆
      ((validSet p).filter fun d => Hit pk base u key d) ∪
        (if firstHalf y ∈ validSet p then {firstHalf y} else ∅) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_union, Finset.mem_filter]
    rcases (hit_cacheQuery hx hbase y d).mp hd.2 with h | h
    · exact Or.inl ⟨hd.1, h⟩
    · refine Or.inr ?_
      rw [h, if_pos hd.1]
      exact Finset.mem_singleton_self d
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases hy : firstHalf y ∈ validSet p
  · rw [if_pos hy] at hcard ⊢
    rw [Finset.card_singleton] at hcard
    exact_mod_cast hcard
  · rw [if_neg hy] at hcard ⊢
    rw [Finset.card_empty] at hcard
    exact_mod_cast hcard

/-- The first half of a uniform answer is a valid encoding, weighted by one of the valid
encodings, with probability at most `2^-128`. -/
theorem average_validShare_le :
    average (fun y : HashOutput =>
      (if firstHalf y ∈ validSet p then (1 : ℝ≥0∞) else 0) / (validSet p).card) ≤
      1 / 2 ^ 128 := by
  classical
  have h1 : ∀ y : HashOutput,
      (if firstHalf y ∈ validSet p then (1 : ℝ≥0∞) else 0) / (validSet p).card =
        ((validSet p).card : ℝ≥0∞)⁻¹ * (if firstHalf y ∈ validSet p then (1 : ℝ≥0∞) else 0) :=
    fun y => by rw [div_eq_mul_inv, mul_comm]
  have hV : (Finset.univ.filter fun d : Digest => d ∈ validSet p) = validSet p := by
    ext d
    simp
  simp only [h1]
  rw [average_const_mul,
    average_firstHalf (fun d => if d ∈ validSet p then (1 : ℝ≥0∞) else 0), average_indicator,
    hV, show Fintype.card Digest = Fintype.card (BitVec 128) from rfl, Fintype.card_bitVec,
    div_eq_mul_inv, ← mul_assoc]
  refine (mul_le_mul' (ENNReal.inv_mul_le_one _) le_rfl).trans (le_of_eq ?_)
  rw [one_mul, one_div]
  norm_num

open Classical in
/-- **A new answer of the random oracle lets the potential of a key grow by at most `2^-128`**
on average, and only if it answers the input of an encoding of the key. If the first valid
encoding of the key is revealed, the first half of the answer is this encoding with probability
`2^-128`; otherwise the deposit of the key grows by one of the valid encodings, if the first
half of the answer is one of them. -/
theorem average_keyPot_cacheQuery_le {x : Bytes} (hbase : base x = none) (u : Fin N)
    (key : KeyAt p) :
    average (fun y : HashOutput => keyPot pk known (base.cacheQuery x y) u key) ≤
      keyPot pk known base u key + if EncInput pk u key x then 1 / 2 ^ 128 else 0 := by
  by_cases hx : EncInput pk u key x
  · rw [if_pos hx]
    by_cases hfv : ∃ c d, FirstValid known u key c d
    · obtain ⟨c, d, hfv⟩ := hfv
      refine (average_mono (g := fun y : HashOutput =>
        keyPot pk known base u key + if firstHalf y = d then 1 else 0) fun y => ?_).trans ?_
      · have hex : ∃ c d, FirstValid known u key c d := ⟨c, d, hfv⟩
        unfold keyPot
        simp only [if_pos hex]
        by_cases hcoll : KeyColl pk known (base.cacheQuery x y) u key
        · rw [if_pos hcoll]
          obtain ⟨c₁, d₁, hfv₁, hc⟩ := hcoll
          obtain ⟨hc₁, hd₁⟩ := hfv₁.unique hfv
          rw [hc₁, hd₁] at hc
          rcases hc with hcounter | hhit
          · have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inl hcounter⟩
            rw [if_pos hkc]
            exact le_self_add
          · rcases (hit_cacheQuery hx hbase y d).mp hhit with hhit | hy
            · have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inr hhit⟩
              rw [if_pos hkc]
              exact le_self_add
            · rw [if_pos hy]
              exact le_add_self
        · rw [if_neg hcoll]
          exact zero_le
      · rw [average_add, average_const, Layout.average_firstHalf_eq]
    · refine (average_mono (g := fun y : HashOutput => keyPot pk known base u key +
        (if firstHalf y ∈ validSet p then 1 else 0) / (validSet p).card) fun y => ?_).trans ?_
      · unfold keyPot
        simp only [if_neg hfv]
        exact deposit_cacheQuery_le hx hbase y
      · rw [average_add, average_const]
        exact add_le_add le_rfl average_validShare_le
  · rw [if_neg hx, add_zero]
    refine average_le_of_le fun y => le_of_eq ?_
    exact keyPot_congr (fun _ => rfl) fun payload hlen =>
      QueryCache.cacheQuery_of_ne _ _ fun h => hx ⟨payload, hlen, h.symm⟩

/-- **A new answer of the random oracle lets the potential grow by at most `sharing pk / 2^128`**
on average: the answer is to the input of an encoding of one key of every user with the
parameter of the input, at most. -/
theorem average_encPot_cacheQuery_le (hv : p.Valid) {x : Bytes} (hbase : base x = none) :
    average (fun y : HashOutput => encPot pk known (base.cacheQuery x y)) ≤
      encPot pk known base + sharing pk / 2 ^ 128 := by
  classical
  have hstep : ∀ uk : Fin N × KeyAt p,
      average (fun y : HashOutput => keyPot pk known (base.cacheQuery x y) uk.1 uk.2) ≤
        keyPot pk known base uk.1 uk.2 +
          if EncInput pk uk.1 uk.2 x then (1 : ℝ≥0∞) / 2 ^ 128 else 0 :=
    fun uk => average_keyPot_cacheQuery_le hbase uk.1 uk.2
  have hcount : ∑ uk : Fin N × KeyAt p,
      (if EncInput pk uk.1 uk.2 x then (1 : ℝ≥0∞) / 2 ^ 128 else 0) ≤
        (sharing pk : ℝ≥0∞) * (1 / 2 ^ 128) := by
    refine sum_le_sharing pk _ _ (fun uk => by split_ifs <;> simp) fun uk uk' huk huk' => ?_
    obtain ⟨payload, -, rfl⟩ : EncInput pk uk.1 uk.2 x := by_contra fun hc => huk (if_neg hc)
    obtain ⟨payload', -, hx⟩ : EncInput pk uk'.1 uk'.2 _ :=
      by_contra fun hc => huk' (if_neg hc)
    obtain ⟨hP, haddr, -⟩ :=
      Hashing.tweakableInput_injective (encAddr_fits hv uk.2) (encAddr_fits hv uk'.2) hx
    exact ⟨hP, fun hu => Prod.ext hu (encAddr_injective haddr)⟩
  unfold encPot
  rw [average_sum_finset]
  refine (Finset.sum_le_sum fun uk _ => hstep uk).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (hcount.trans (le_of_eq (mul_one_div _ _)))

/-! ## Reveals with the lazy table -/

section Reveal

variable {κ : Type} {R : κ → Type} {D Rng : Type} [DecidableEq κ] [∀ c, DecidableEq (R c)]
  [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng]

/-- Reading a list of coordinates: a reveal of the first, then the others. -/
theorem run_readAll_cons_lazy (c : κ) (cs : List κ) (g : ∀ c, R c) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) (readAll (c :: cs) g)).run hs =
      (simulateQ (withLazy (impl D Rng)) (reveal c)).run hs >>= fun r =>
        (simulateQ (withLazy (impl D Rng)) (readAll cs (Function.update g c r.1))).run r.2 := by
  rw [readAll, simulateQ_bind, StateT.run_bind]

/-- A reveal of a coordinate that was not revealed: a uniform value. -/
theorem expectedValue_reveal_lazy_none {c : κ} {hs : HState κ R D Rng} (hc : hs.known c = none)
    (f : R c × HState κ R D Rng → ℝ≥0∞) :
    expectedValue ((simulateQ (withLazy (impl D Rng)) (reveal c)).run hs) f =
      average fun r => f (r, { hs with known := Function.update hs.known c (some r) }) := by
  rw [run_reveal_lazy, hc]
  dsimp only
  rw [expectedValue_map, expectedValue_uniformSample]

end Reveal

/-- Reveals that reveal no new encoding leave the potential. -/
theorem encPot_of_mem_readAll {cs : List ((hypertree hp S).Coord N)}
    {g : (hypertree hp S).Table N}
    {hs : HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput}
    {r : (hypertree hp S).Table N ×
      HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput}
    (hr : r ∈ support ((simulateQ (withLazy (impl Bytes HashOutput)) (readAll cs g)).run hs))
    (hcs : ∀ (u : Fin N) (key : KeyAt p) (c : Counter), encC u key c ∈ cs →
      (hs.known (encC u key c)).isSome = true) :
    encPot pk r.2.known r.2.base = encPot pk hs.known hs.base := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := of_mem_support_readAll_lazy _ _ _ r hr
  refine encPot_congr (fun u key c => ?_) fun u key payload _ => by rw [h1]
  by_cases hmem : encC u key c ∈ cs
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hcs u key c hmem)
    rw [h4 _ v hv, hv]
  · exact (h6 _ hmem).1

/-! ## A hash call -/

variable {hF : S.Describes F} {Snd : F.Sound} {hG : S.Guards hF Snd}
  {O : List (Fin N × Fin (2 ^ p.totalHeight) × F.Selection)}

/-- **A hash call lets the potential grow by at most `sharing pk / 2^128`** in expectation. An
answer of the random oracle is `average_encPot_cacheQuery_le`. An answer from the table reveals
a label; if it is a new encoding of a key, its payload is revealed, so the search of the key is over
(`KInv.searched_of_ins`) and its first valid encoding is revealed: the new encoding is uniform
and collides with it with probability `2^-128`. -/
theorem expectedValue_encPot_lazyHash_le {z : SimState hp S N} (h : KInv hG pk O z) (x : Bytes) :
    expectedValue ((lazyHash (keyGraph hp S N) x).run z)
        (fun w => encPot pk w.2.2.known w.2.2.base) ≤
      encPot pk z.2.known z.2.base + sharing pk / 2 ^ 128 := by
  obtain ⟨s, hs⟩ := z
  rcases hlog : s.log x with _ | y
  · rcases hfind : findL hs.known ((keyGraph hp S N).claims x) with _ | b
    · rw [expectedValue_lazyHash_fresh _ hlog hfind (h.fresh x hlog)]
      exact average_encPot_cacheQuery_le hp (h.fresh x hlog)
    · rw [lazyHash_run, hlog]
      dsimp only
      rw [hfind]
      dsimp only
      rw [expectedValue_map]
      by_cases hall : ∀ (u : Fin N) (key : KeyAt p) (c : Counter),
          encC u key c ∈ (keyGraph hp S N).outs b → (hs.known (encC u key c)).isSome = true
      · refine (expectedValue_le_of_support fun r hr => ?_).trans le_self_add
        exact (encPot_of_mem_readAll hr hall).le
      · simp only [not_forall, exists_prop] at hall
        obtain ⟨u, key, c, hmem, hnone⟩ := hall
        have hb : b = Layout.twNode (L := hypertree hp S) u (.inl (.enc key c)) := by
          have hmem' : encC u key c ∈ [Layout.halfC b 0, Layout.halfC b 1] := hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
          rcases hmem' with h' | h' <;> exact (Prod.mk.inj (Sum.inr.inj h')).1.symm
        subst hb
        have hnone' : hs.known (encC u key c) = none := by
          simpa using hnone
        obtain ⟨T₀, -, hins⟩ := Builder.build_of_findL _ hfind
        have hsearched : Searched hs.known u key :=
          h.searched_of_ins (T₀ := T₀) (c := c) fun c' hc' => by rw [hins c' hc']; rfl
        obtain ⟨c₁, d₁, hfv⟩ : ∃ c₁ d₁, FirstValid hs.known u key c₁ d₁ := by
          rcases hsearched with hfv | hinv
          · exact hfv
          · obtain ⟨d', hk, -⟩ := hinv c.toNat c.isLt
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hnone'] at hk
            exact absurd hk (by simp)
        rw [show (keyGraph hp S N).outs
            (Layout.twNode (L := hypertree hp S) u (.inl (.enc key c))) =
            [encC u key c,
              Layout.halfC (Layout.twNode (L := hypertree hp S) u (.inl (.enc key c))) 1] from rfl,
          run_readAll_cons_lazy, expectedValue_bind, expectedValue_reveal_lazy_none (hs := addCost _ hs) hnone']
        refine (average_mono (g := fun v : Digest =>
          encPot pk hs.known hs.base + if v = d₁ then 1 else 0) fun v => ?_).trans ?_
        · refine (expectedValue_le_of_support fun r hr => ?_).trans (encPot_reveal_le hfv hnone' v)
          refine (encPot_of_mem_readAll hr fun u' key' c' hmem' => ?_).le
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
          exact absurd (Prod.mk.inj (Sum.inr.inj hmem')).2 (by decide)
        · rw [average_add, average_const, average_eq_digest]
          exact add_le_add le_rfl (one_div_le_sharing_div pk)
  · rw [lazyHash_run_logged _ hlog, expectedValue_pure]
    exact le_self_add

end Sphincs.LeanSphincs
