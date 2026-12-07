import Sphincs.Proof.Completeness.Search
import Sphincs.Proof.Completeness.Independent
import Sphincs.Proof.Reduction.Walk
import Sphincs.Proof.Reduction.ForsDigest
import Sphincs.Proof.Completeness.Error
import Mathlib.Data.Set.Finite.List

/-!
# A uniform table lets every search succeed

Draw the answers of the hash function to all short inputs as one uniform table. The inputs of a
walk are different, and so are the inputs of the counters of a message, so their answers are
independent:

* a walk finds no index in the kept subtree with probability `(1 - landProb) ^ attemptLimit`
  (`average_walk_fails`), and there are at most `2^768` walks;
* a message has no counter with probability `(1 - encodeProb) ^ counterLimit`
  (`average_front_fails`).

So the table lets some search fail with probability at most `completenessError`
(`average_badTable_le`).
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

/-- The inputs whose answers are drawn in advance: the byte strings of at most `size` bytes. -/
def Short (size : ℕ) (x : Bytes) : Prop := x.length ≤ size

instance (size : ℕ) : DecidablePred (Short size) := fun x => Nat.decLe x.length size

noncomputable instance (size : ℕ) : Fintype {x : Bytes // Short size x} :=
  (List.finite_length_le UInt8 size).fintype

/-- A table as a hash function. -/
def tableFun (size : ℕ) (g : {x : Bytes // Short size x} → HashOutput) : HashFun :=
  fun x => if h : Short size x then g ⟨x, h⟩ else default

theorem tableFun_of_short {size : ℕ} (g : {x : Bytes // Short size x} → HashOutput) {x : Bytes}
    (h : Short size x) : tableFun size g x = g ⟨x, h⟩ := dif_pos h

variable {p : Params}

/-! ## A walk -/

/-- **A uniform first call lands with probability `landProb`**, whatever the parameter. -/
theorem average_ind_landed (hp : p.Valid) (parameter : Digest) :
    average (fun y : HashOutput =>
      ind (Merkle.Landed p parameter (MessageDigest.index p (bytes 32 y)))) = landProb p := by
  have hB : Balanced hp (fors 24 10) := Fors.balanced hp (by decide)
  have h := average_landed_first hB (fun _ : Fin 1 => (⟨parameter, 0⟩ : PublicKey)) 0
  simpa only [ind_eq_ite] using h

theorem walk_lt_ne {step : Digest} (hodd : step.toNat % 2 = 1) (start : Digest) {i j : ℕ}
    (hij : i < j) (hj : j < 2 ^ 128) :
    start + (j : Digest) * step ≠ start + (i : Digest) * step := by
  have h := walk_ne_start hodd (start + (i : Digest) * step) (k := j - i) (by omega) (by omega)
  have e : start + (i : Digest) * step + ((j - i : ℕ) : Digest) * step =
      start + (j : Digest) * step := by
    have hc : ((j - i : ℕ) : Digest) = (j : Digest) - (i : Digest) := Nat.cast_sub hij.le
    rw [hc]
    ring
  rwa [e] at h

/-- The candidates of a walk with an odd step are different. -/
theorem walk_injective {step : Digest} (hodd : step.toNat % 2 = 1) (start : Digest) {i j : ℕ}
    (hi : i < 2 ^ 128) (hj : j < 2 ^ 128)
    (h : start + (i : Digest) * step = start + (j : Digest) * step) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd h.symm (walk_lt_ne hodd start hij hj)
  · exact hij
  · exact absurd h (walk_lt_ne hodd start hij hi)

/-- **A walk finds no index in the kept subtree with probability
`(1 - landProb) ^ attemptLimit`**: its candidates are different inputs. -/
theorem average_walk_fails (hp : p.Valid) {size : ℕ} (hsize : 84 ≤ size) (pk : PublicKey)
    (message : Message) (start : Digest) {step : Digest} (hodd : step.toNat % 2 = 1) :
    average (fun g : {x : Bytes // Short size x} → HashOutput =>
      ind (∀ j < attemptLimit, ¬Merkle.Landed p pk.parameter (MessageDigest.index p
        (bytes 32 (tableFun size g
          (Hashing.digestInput pk message 0 (start + (j : Digest) * step))))))) =
      (1 - landProb p) ^ attemptLimit := by
  have hshort : ∀ j : ℕ,
      Short size (Hashing.digestInput pk message 0 (start + (j : Digest) * step)) := fun j => by
    unfold Short
    rw [Hashing.length_digestInput]
    exact hsize
  have hlim : attemptLimit ≤ 2 ^ 128 := by
    unfold attemptLimit
    norm_num
  have h := average_ind_forall (α := {x : Bytes // Short size x}) (β := HashOutput)
    (fun y => ¬Merkle.Landed p pk.parameter (MessageDigest.index p (bytes 32 y))) attemptLimit
    (fun j => ⟨_, hshort j⟩) (fun i hi j hj e =>
      walk_injective hodd start (lt_of_lt_of_le hi hlim) (lt_of_lt_of_le hj hlim)
        (Hashing.digestInput_injective (by norm_num) (by norm_num) (Subtype.ext_iff.mp e)).2.2.2)
  rw [average_ind_not, average_ind_landed hp] at h
  rw [← h]
  refine congrArg average (funext fun g => congrArg ind (propext (forall₂_congr fun j _ => ?_)))
  rw [tableFun_of_short g (hshort j)]

/-- **A uniform table lets some walk fail with probability at most
`2^768 · (1 - landProb) ^ attemptLimit`.** -/
theorem average_not_lands_le (hp : p.Valid) {size : ℕ} (hsize : 84 ≤ size) :
    average (fun g : {x : Bytes // Short size x} → HashOutput =>
      ind (¬Lands (tableFun size g) p)) ≤ 2 ^ 768 * (1 - landProb p) ^ attemptLimit := by
  have hpt : ∀ g : {x : Bytes // Short size x} → HashOutput,
      ind (¬Lands (tableFun size g) p) ≤
        ∑ w : Digest × Digest × Message × Digest × Digest,
          ind (w.2.2.2.2.toNat % 2 = 1 ∧ ∀ j < attemptLimit, ¬Merkle.Landed p w.1
            (MessageDigest.index p (bytes 32 (tableFun size g (Hashing.digestInput ⟨w.1, w.2.1⟩
              w.2.2.1 0 (w.2.2.2.1 + (j : Digest) * w.2.2.2.2)))))) := by
    intro g
    refine (ind_mono fun h => ?_).trans (ind_exists_le_sum _)
    unfold Lands at h
    push Not at h
    obtain ⟨pk, message, start, step, hodd, hfail⟩ := h
    exact ⟨(pk.parameter, pk.root, message, start, step), hodd, fun j hj => hfail j hj⟩
  calc average (fun g : {x : Bytes // Short size x} → HashOutput =>
        ind (¬Lands (tableFun size g) p))
      ≤ average (fun g : {x : Bytes // Short size x} → HashOutput =>
          ∑ w : Digest × Digest × Message × Digest × Digest,
            ind (w.2.2.2.2.toNat % 2 = 1 ∧ ∀ j < attemptLimit, ¬Merkle.Landed p w.1
              (MessageDigest.index p (bytes 32 (tableFun size g (Hashing.digestInput
                ⟨w.1, w.2.1⟩ w.2.2.1 0 (w.2.2.2.1 + (j : Digest) * w.2.2.2.2))))))) :=
        average_mono hpt
    _ = ∑ w : Digest × Digest × Message × Digest × Digest,
          average (fun g : {x : Bytes // Short size x} → HashOutput =>
            ind (w.2.2.2.2.toNat % 2 = 1 ∧ ∀ j < attemptLimit, ¬Merkle.Landed p w.1
              (MessageDigest.index p (bytes 32 (tableFun size g (Hashing.digestInput
                ⟨w.1, w.2.1⟩ w.2.2.1 0 (w.2.2.2.1 + (j : Digest) * w.2.2.2.2))))))) :=
        average_sum _ _
    _ ≤ ∑ _w : Digest × Digest × Message × Digest × Digest, (1 - landProb p) ^ attemptLimit := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hodd : w.2.2.2.2.toNat % 2 = 1
        · refine (average_mono fun g => ind_mono fun h => h.2).trans (le_of_eq ?_)
          exact average_walk_fails hp hsize ⟨w.1, w.2.1⟩ w.2.2.1 w.2.2.2.1 hodd
        · refine (average_le_of_le (c := 0) fun g => ?_).trans bot_le
          rw [ind_of_not fun h => hodd h.1]
    _ = 2 ^ 768 * (1 - landProb p) ^ attemptLimit := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_bitVec]
        have hcard : (2 ^ 128 * (2 ^ 128 * (2 ^ 256 * (2 ^ 128 * 2 ^ 128))) : ℕ) = 2 ^ 768 := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-! ## The counters of a message -/

/-- Every byte string is the bytes of a function. -/
theorem exists_bytesOf {n : ℕ} (x : Bytes) (h : x.length = n) :
    ∃ b : Fin n → BitVec 8, bytesOf b = x := by
  subst h
  exact ⟨fun i => (x.get i).toBitVec, by simp [bytesOf]⟩

/-- A uniform hash output encodes with probability `encodeProb`. -/
theorem average_ind_encodes (p : Params) :
    average (fun y : HashOutput =>
      ind (∑ i, WotsC.digits p (firstHalf y) i = p.targetSum)) = encodeProb p := by
  rw [average_firstHalf fun d => ind (∑ i, WotsC.digits p d i = p.targetSum)]
  unfold encodeProb
  simp only [ind_eq_ite]

/-- **A message has no counter with probability `(1 - encodeProb) ^ counterLimit`**: its
counters give different inputs. -/
theorem average_front_fails (p : Params) {size length : ℕ} (hsize : 52 + length ≤ size)
    {front : Bytes} (hfront : front.length = 48 + length) :
    average (fun g : {x : Bytes // Short size x} → HashOutput =>
      ind (∀ c < WotsC.counterLimit, ¬∑ i, WotsC.digits p
        (firstHalf (tableFun size g (front ++ bytesBE 4 c))) i = p.targetSum)) =
      (1 - encodeProb p) ^ WotsC.counterLimit := by
  have hshort : ∀ c : ℕ, Short size (front ++ bytesBE 4 c) := fun c => by
    unfold Short
    rw [List.length_append, hfront, length_bytesBE]
    omega
  have h := average_ind_forall (α := {x : Bytes // Short size x}) (β := HashOutput)
    (fun y => ¬∑ i, WotsC.digits p (firstHalf y) i = p.targetSum) WotsC.counterLimit
    (fun c => ⟨_, hshort c⟩) (fun i hi j hj e =>
      bytesBE_injective 4 hi hj (List.append_cancel_left (Subtype.ext_iff.mp e)))
  rw [average_ind_not, average_ind_encodes] at h
  rw [← h]
  refine congrArg average (funext fun g => congrArg ind (propext (forall₂_congr fun c _ => ?_)))
  rw [tableFun_of_short g (hshort c)]

/-- **A uniform table leaves some message of `length` bytes without a counter with probability
at most `256^(48 + length) · (1 - encodeProb) ^ counterLimit`.** -/
theorem average_not_encodes_le (p : Params) {size length : ℕ} (hsize : 52 + length ≤ size) :
    average (fun g : {x : Bytes // Short size x} → HashOutput =>
      ind (¬Encodes (tableFun size g) p length)) ≤
      256 ^ (48 + length) * (1 - encodeProb p) ^ WotsC.counterLimit := by
  have hpt : ∀ g : {x : Bytes // Short size x} → HashOutput,
      ind (¬Encodes (tableFun size g) p length) ≤
        ∑ b : Fin (48 + length) → BitVec 8,
          ind (∀ c < WotsC.counterLimit, ¬∑ i, WotsC.digits p
            (firstHalf (tableFun size g (bytesOf b ++ bytesBE 4 c))) i = p.targetSum) := by
    intro g
    refine (ind_mono fun h => ?_).trans (ind_exists_le_sum _)
    unfold Encodes at h
    push Not at h
    obtain ⟨front, hfront, hfail⟩ := h
    obtain ⟨b, rfl⟩ := exists_bytesOf front hfront
    exact ⟨b, fun c hc => hfail c hc⟩
  calc average (fun g : {x : Bytes // Short size x} → HashOutput =>
        ind (¬Encodes (tableFun size g) p length))
      ≤ average (fun g : {x : Bytes // Short size x} → HashOutput =>
          ∑ b : Fin (48 + length) → BitVec 8,
            ind (∀ c < WotsC.counterLimit, ¬∑ i, WotsC.digits p
              (firstHalf (tableFun size g (bytesOf b ++ bytesBE 4 c))) i = p.targetSum)) :=
        average_mono hpt
    _ = ∑ b : Fin (48 + length) → BitVec 8,
          average (fun g : {x : Bytes // Short size x} → HashOutput =>
            ind (∀ c < WotsC.counterLimit, ¬∑ i, WotsC.digits p
              (firstHalf (tableFun size g (bytesOf b ++ bytesBE 4 c))) i = p.targetSum)) :=
        average_sum _ _
    _ = ∑ _b : Fin (48 + length) → BitVec 8, (1 - encodeProb p) ^ WotsC.counterLimit :=
        Finset.sum_congr rfl fun b _ => average_front_fails p hsize (length_bytesOf b)
    _ = 256 ^ (48 + length) * (1 - encodeProb p) ^ WotsC.counterLimit := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bitVec, Fintype.card_fin]
        norm_num

/-! ## The table -/

/-- The tables under which some search of the signer can fail. -/
def BadTable (p : Params) (keyLength : ℕ)
    (g : {x : Bytes // Short (84 + keyLength) x} → HashOutput) : Prop :=
  ¬(Lands (tableFun (84 + keyLength) g) p ∧ Encodes (tableFun (84 + keyLength) g) p keyLength ∧
    Encodes (tableFun (84 + keyLength) g) p 16)

/-- **A uniform table lets some search fail with probability at most `completenessError`.** -/
theorem average_badTable_le (hp : p.Valid) (keyLength : ℕ) :
    average (fun g : {x : Bytes // Short (84 + keyLength) x} → HashOutput =>
      ind (BadTable p keyLength g)) ≤ completenessError p keyLength := by
  have hpt : ∀ g : {x : Bytes // Short (84 + keyLength) x} → HashOutput,
      ind (BadTable p keyLength g) ≤ ind (¬Lands (tableFun (84 + keyLength) g) p) +
        (ind (¬Encodes (tableFun (84 + keyLength) g) p 16) +
          ind (¬Encodes (tableFun (84 + keyLength) g) p keyLength)) := by
    intro g
    refine (ind_mono fun h => ?_).trans ((ind_or_le _ _).trans
      (add_le_add le_rfl (ind_or_le _ _)))
    unfold BadTable at h
    by_contra hc
    rw [not_or, not_or, not_not, not_not, not_not] at hc
    exact h ⟨hc.1, hc.2.2, hc.2.1⟩
  refine (average_mono hpt).trans ?_
  rw [average_add, average_add]
  have h1 := average_not_lands_le hp (size := 84 + keyLength) (by omega)
  have h2 := average_not_encodes_le p (size := 84 + keyLength) (length := 16) (by omega)
  have h3 := average_not_encodes_le p (size := 84 + keyLength) (length := keyLength) (by omega)
  refine (add_le_add h1 (add_le_add h2 h3)).trans (le_of_eq ?_)
  unfold completenessError landProb
  rw [add_mul]

end Sphincs.LeanSphincs
