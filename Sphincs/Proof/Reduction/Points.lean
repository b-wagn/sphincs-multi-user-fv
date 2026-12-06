import Sphincs.Proof.Reduction.EncSearch
import Sphincs.Proof.Cover.Instance

/-!
# The points of the message digest

A point is a user, a message and a randomizer: what a message digest is taken of. The digest of a
point is made of the answers of the random oracle to its calls. While some of these calls are not
answered, the digest of the point is open: `outs` completes the answers of the log with those of
a `fill`, and a uniform `fill` describes what the random oracle will answer.

The index and the selection of a digest are a function `ptD` of the answers to its calls. The
digest is *balanced* when uniform answers give a uniform index and a uniform selection.

The signatures of a user fall on its kept instances, which `place` puts among all instances.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Cover Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

/-! ## The calls of a digest -/

/-- A call of a message digest determines the key, the message, the number of the call and the
randomizer. -/
theorem Hashing.digestInput_injective {pk pk' : PublicKey} {message message' : Message}
    {call call' : ℕ} {randomizer randomizer' : Digest} (hc : call < 2 ^ 32)
    (hc' : call' < 2 ^ 32)
    (h : Hashing.digestInput pk message call randomizer =
      Hashing.digestInput pk' message' call' randomizer') :
    pk = pk' ∧ message = message' ∧ call = call' ∧ randomizer = randomizer' := by
  unfold Hashing.digestInput at h
  obtain ⟨h, hR⟩ := List.append_inj h (by simp [length_bytes, length_bytesBE])
  obtain ⟨h, hcall⟩ := List.append_inj h (by simp [length_bytes])
  obtain ⟨h, hm⟩ := List.append_inj h (by simp [length_bytes])
  obtain ⟨hP, hroot⟩ := List.append_inj h (by rw [length_bytes, length_bytes])
  refine ⟨?_, bytes_injective 32 hm, bytesBE_injective 4 hc hc' hcall, bytes_injective 16 hR⟩
  cases pk
  cases pk'
  rw [PublicKey.mk.injEq]
  exact ⟨bytes_injective 16 hP, bytes_injective 16 hroot⟩

variable {p : Params} {F : FewTime} {N : ℕ}

/-- A point: a user, a message and a randomizer. -/
abbrev Pt (N : ℕ) := Fin N × Message × Digest

/-- The input of call `i` of the message digest of a point. -/
def dIn (pk : Fin N → PublicKey) (π : Pt N) (i : ℕ) : Bytes :=
  Hashing.digestInput (pk π.1) π.2.1 i π.2.2

/-- The calls of the digests of the points have different inputs, when the public keys of the
users are different. -/
theorem dIn_inj {pk : Fin N → PublicKey} (hpk : Function.Injective pk)
    {π π' : Pt N} {i i' : ℕ} (hi : i < 2 ^ 32) (hi' : i' < 2 ^ 32)
    (h : dIn pk π i = dIn pk π' i') : π = π' ∧ i = i' := by
  obtain ⟨hk, hm, hcall, hR⟩ := Hashing.digestInput_injective hi hi' h
  exact ⟨Prod.ext (hpk hk) (Prod.ext hm hR), hcall⟩

theorem isDigestInput_dIn (pk : Fin N → PublicKey) (π : Pt N) (i : ℕ) :
    IsDigestInput (dIn pk π i) :=
  ⟨_, _, _, _, rfl⟩

variable (p F N) in
/-- Answers to all calls of the digests of all points. -/
abbrev Fill := Pt N × Fin (digestCalls p F) → HashOutput

variable (p F) in
/-- A call of the digest of the point was answered. -/
def Touched (pk : Fin N → PublicKey) (ℓ : Bytes → Option HashOutput) (π : Pt N) : Prop :=
  ∃ i : Fin (digestCalls p F), (ℓ (dIn pk π i.val)).isSome = true

/-- The answers to the calls of the digest of a point: those of the log, and those of `fill` to
the calls that were not answered. -/
def outs (pk : Fin N → PublicKey) (ℓ : Bytes → Option HashOutput) (fill : Fill p F N)
    (π : Pt N) : Fin (digestCalls p F) → HashOutput :=
  fun i => (ℓ (dIn pk π i.val)).getD (fill (π, i))

variable {pk : Fin N → PublicKey} {ℓ ℓ' : Bytes → Option HashOutput} {π : Pt N}

/-- When every call of the digest of a point was answered, its answers are those of the log. -/
theorem outs_of_logged
    (h : ∀ i : Fin (digestCalls p F), (ℓ (dIn pk π i.val)).isSome = true) (fill : Fill p F N) :
    outs pk ℓ fill π = fun i => logFun ℓ (dIn pk π i.val) := by
  funext i
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h i)
  unfold outs logFun
  rw [hy]
  rfl

/-- The answers to the calls of a point that was not touched are those of `fill`. -/
theorem outs_of_not_touched (h : ¬ Touched p F pk ℓ π) (fill : Fill p F N) :
    outs pk ℓ fill π = fun i => fill (π, i) := by
  funext i
  unfold outs
  rcases hi : ℓ (dIn pk π i.val) with _ | y
  · rfl
  · exact absurd ⟨i, by rw [hi]; rfl⟩ h

theorem touched_congr (h : ∀ i : Fin (digestCalls p F), ℓ' (dIn pk π i.val) = ℓ (dIn pk π i.val)) :
    Touched p F pk ℓ' π ↔ Touched p F pk ℓ π := by
  unfold Touched
  simp only [h]

theorem outs_congr (h : ∀ i : Fin (digestCalls p F), ℓ' (dIn pk π i.val) = ℓ (dIn pk π i.val))
    (fill : Fill p F N) : outs pk ℓ' fill π = outs pk ℓ fill π := by
  funext i
  unfold outs
  rw [h i]

/-- A new answer to a call of a point, in the log, is this answer in `fill`. -/
theorem outs_update (hpk : Function.Injective pk)
    (hle : digestCalls p F ≤ 2 ^ 32) {i : Fin (digestCalls p F)}
    (hnone : ℓ (dIn pk π i.val) = none) (y : HashOutput) (fill : Fill p F N) (π' : Pt N) :
    outs pk (Function.update ℓ (dIn pk π i.val) (some y)) fill π' =
      outs pk ℓ (Function.update fill (π, i) y) π' := by
  funext j
  unfold outs
  by_cases hj : (π', j) = (π, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    rw [Function.update_self, hnone, Function.update_self]
    rfl
  · have hne : dIn pk π' j.val ≠ dIn pk π i.val := fun h => by
      obtain ⟨h1, h2⟩ := dIn_inj hpk (lt_of_lt_of_le j.isLt hle) (lt_of_lt_of_le i.isLt hle) h
      exact hj (Prod.ext h1 (Fin.ext h2))
    rw [Function.update_of_ne hne, Function.update_of_ne hj]

/-- A new answer to a call of a point touches this point only. -/
theorem touched_update (hpk : Function.Injective pk)
    (hle : digestCalls p F ≤ 2 ^ 32) (i : Fin (digestCalls p F)) (y : HashOutput) (π' : Pt N) :
    Touched p F pk (Function.update ℓ (dIn pk π i.val) (some y)) π' ↔
      Touched p F pk ℓ π' ∨ π' = π := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : dIn pk π' j.val = dIn pk π i.val
    · exact Or.inr (dIn_inj hpk (lt_of_lt_of_le j.isLt hle) (lt_of_lt_of_le i.isLt hle) h).1
    · rw [Function.update_of_ne h] at hj
      exact Or.inl ⟨j, hj⟩
  · rintro (⟨j, hj⟩ | rfl)
    · refine ⟨j, ?_⟩
      by_cases h : dIn pk π' j.val = dIn pk π i.val
      · rw [h, Function.update_self]
        rfl
      · rw [Function.update_of_ne h]
        exact hj
    · exact ⟨i, by rw [Function.update_self]; rfl⟩

/-! ## The digest of the answers -/

variable (p F) in
/-- The digest that the answers to its calls make. -/
def digestOf (o : Fin (digestCalls p F) → HashOutput) : Bytes :=
  ((List.ofFn fun i => bytes 32 (o i)).flatten).take (digestBytes p F)

variable (F) in
/-- The index and the selection of the digest that the answers to its calls make. -/
def ptD (hp : p.Valid) (o : Fin (digestCalls p F) → HashOutput) :
    Fin (2 ^ p.totalHeight) × F.Selection :=
  (⟨MessageDigest.index p (digestOf p F o), MessageDigest.index_lt p hp _⟩,
    MessageDigest.selection p F (digestOf p F o))

theorem eval_call (H : HashFun) (pk : PublicKey) (message : Message) (randomizer : Digest)
    (i : ℕ) :
    eval H (MessageDigest.call pk message randomizer i) =
      bytes 32 (H (Hashing.digestInput pk message i randomizer)) := by
  rw [MessageDigest.call, eval_bind, eval_pure, eval_hash]

/-- The digest of a point under a hash function is the digest of its answers. -/
theorem eval_digest_eq (H : HashFun) (pk : Fin N → PublicKey) (π : Pt N) :
    eval H (MessageDigest.digest p F (pk π.1) π.2.1 π.2.2) =
      digestOf p F fun i => H (dIn pk π i.val) := by
  rw [eval_digest]
  unfold digestOf
  simp only [eval_call]
  rfl

/-- The index of a digest is that of the answer to its first call. -/
theorem index_digestOf (hp : p.Valid) (o : Fin (digestCalls p F) → HashOutput)
    (h0 : 0 < digestCalls p F) :
    MessageDigest.index p (digestOf p F o) = MessageDigest.index p (bytes 32 (o ⟨0, h0⟩)) := by
  refine MessageDigest.index_congr p ?_
  have hmin : min p.indexBytes (digestBytes p F) = p.indexBytes :=
    Nat.min_eq_left (by unfold digestBytes; omega)
  unfold digestOf
  rw [List.take_take, hmin]
  exact take_flatten_ofFn _ h0 (by rw [length_bytes]; exact hp.indexBytes_le)

/-- **The digest is balanced**: it has a call, its calls are told apart by their number, and
uniform answers to its calls give a uniform index and a uniform selection. -/
structure Balanced (hp : p.Valid) (F : FewTime) [Fintype F.Selection] : Prop where
  pos : 0 < digestCalls p F
  le : digestCalls p F ≤ 2 ^ 32
  uniform : ∀ f : Fin (2 ^ p.totalHeight) × F.Selection → ℝ≥0∞,
    average (fun o : Fin (digestCalls p F) → HashOutput => f (ptD F hp o)) = average f

/-- The answers that a uniform `fill` gives to the calls of one point are uniform. -/
theorem average_fill_point (π : Pt N) (f : (Fin (digestCalls p F) → HashOutput) → ℝ≥0∞) :
    average (fun fill : Fill p F N => f fun i => fill (π, i)) = average f := by
  have h1 := average_equiv (Equiv.curry (Pt N) (Fin (digestCalls p F)) HashOutput)
    (fun fc => f (fc π))
  have h2 := average_average_update π
    (fun fc : Pt N → Fin (digestCalls p F) → HashOutput => f (fc π))
  simp only [Function.update_self, average_const] at h2
  exact h1.trans h2.symm

/-! ## The kept instances -/

/-- The kept instance `i` of a user, among all instances. -/
def place (hp : p.Valid) (pk : Fin N → PublicKey) (u : Fin N) (i : Fin (2 ^ p.keptHeight)) :
    Fin (2 ^ p.totalHeight) :=
  ⟨Merkle.keptPosition p (pk u).parameter * 2 ^ p.keptHeight + i.val, by
    have hk : Merkle.keptPosition p (pk u).parameter < 2 ^ (p.totalHeight - p.keptHeight) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpow : 2 ^ p.totalHeight = 2 ^ (p.totalHeight - p.keptHeight) * 2 ^ p.keptHeight := by
      rw [← pow_add, Nat.sub_add_cancel hp.kept_le]
    rw [hpow]
    calc Merkle.keptPosition p (pk u).parameter * 2 ^ p.keptHeight + i.val
        < Merkle.keptPosition p (pk u).parameter * 2 ^ p.keptHeight + 2 ^ p.keptHeight :=
          Nat.add_lt_add_left i.isLt _
      _ = (Merkle.keptPosition p (pk u).parameter + 1) * 2 ^ p.keptHeight :=
          (Nat.succ_mul _ _).symm
      _ ≤ 2 ^ (p.totalHeight - p.keptHeight) * 2 ^ p.keptHeight := Nat.mul_le_mul_right _ hk⟩

variable {hp : p.Valid}

theorem place_injective (pk : Fin N → PublicKey) (u : Fin N) :
    Function.Injective (place hp pk u) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [place] at this
  exact Fin.ext (by omega)

/-- A kept instance lies in the kept subtree. -/
theorem landed_place (pk : Fin N → PublicKey) (u : Fin N) (i : Fin (2 ^ p.keptHeight)) :
    Merkle.Landed p (pk u).parameter (place hp pk u i).val := by
  unfold Merkle.Landed place
  dsimp only
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
    Nat.zero_add]

/-- An instance in the kept subtree is a kept instance. -/
theorem exists_place_of_landed {pk : Fin N → PublicKey} {u : Fin N}
    {index : Fin (2 ^ p.totalHeight)} (h : Merkle.Landed p (pk u).parameter index.val) :
    ∃ i, place hp pk u i = index := by
  refine ⟨⟨index.val % 2 ^ p.keptHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, Fin.ext ?_⟩
  unfold Merkle.Landed at h
  simp only [place]
  rw [← h]
  exact Nat.div_add_mod' _ _

end Sphincs.LeanSphincs
