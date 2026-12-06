import Sphincs.Proof.Reduction.Points

/-!
# Uniform bytes

The digest of a message is cut out of the answers of the random oracle to its calls. Uniform
answers give uniform bytes; a part of uniform bytes is uniform; the number of uniform bytes is
uniform; and a number that is uniform below `a b` has a uniform quotient and a uniform remainder
by `b`. So the index of a uniform digest is uniform, and the digest is balanced when the selection
of uniform bytes is uniform (`balanced_of_select`).
-/

open ENNReal

namespace Sphincs.LeanSphincs

open Sphincs.Cover

/-! ## Averages over numbers -/

/-- The average of `g` over the numbers below `M`. -/
noncomputable def avgFin (M : ℕ) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ := average fun t : Fin M => g t.val

theorem average_unique {α : Type} [Fintype α] [Unique α] (f : α → ℝ≥0∞) :
    average f = f default := by
  simp [average]

/-- A number below `a b` is a number below `a` and a number below `b`. -/
theorem avgFin_mul (a b : ℕ) (g : ℕ → ℝ≥0∞) :
    avgFin (a * b) g = average fun q : Fin a => average fun r : Fin b => g (r.val + b * q.val) := by
  unfold avgFin
  rw [← average_equiv finProdFinEquiv (fun t : Fin (a * b) => g t.val), average_prod]
  rfl

/-- The remainder of a uniform number below `a b` by `b` is uniform. -/
theorem avgFin_mul_mod {a b : ℕ} (ha : 0 < a) (g : ℕ → ℝ≥0∞) :
    avgFin (a * b) (fun t => g (t % b)) = avgFin b g := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [avgFin_mul]
  have h : ∀ q : Fin a, (average fun r : Fin b => g ((r.val + b * q.val) % b)) = avgFin b g := by
    intro q
    refine congrArg average (funext fun r => ?_)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  simp only [h, average_const]

/-- The quotient of a uniform number below `a b` by `b` is uniform. -/
theorem avgFin_mul_div {a b : ℕ} (hb : 0 < b) (g : ℕ → ℝ≥0∞) :
    avgFin (a * b) (fun t => g (t / b)) = avgFin a g := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [avgFin_mul]
  have h : ∀ q : Fin a, (average fun r : Fin b => g ((r.val + b * q.val) / b)) = g q.val := by
    intro q
    have : ∀ r : Fin b, g ((r.val + b * q.val) / b) = g q.val := fun r => by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    simp only [this, average_const]
  simp only [h]
  rfl

/-- Two uniform numbers make a uniform number. -/
theorem avgFin_avgFin (a b : ℕ) (g : ℕ → ℝ≥0∞) :
    (avgFin a fun t => avgFin b fun l => g (t * b + l)) = avgFin (a * b) g := by
  rw [avgFin_mul]
  refine congrArg average (funext fun q => congrArg average (funext fun r => ?_))
  rw [Nat.mul_comm, Nat.add_comm]

/-! ## Averages over byte strings -/

/-- The byte string of a function. -/
def bytesOf {n : ℕ} (b : Fin n → BitVec 8) : Bytes := List.ofFn fun i => UInt8.ofBitVec (b i)

@[simp] theorem length_bytesOf {n : ℕ} (b : Fin n → BitVec 8) : (bytesOf b).length = n :=
  List.length_ofFn

/-- The average of `f` over the byte strings of length `n`. -/
noncomputable def avgBytes (n : ℕ) (f : Bytes → ℝ≥0∞) : ℝ≥0∞ :=
  average fun b : Fin n → BitVec 8 => f (bytesOf b)

theorem avgBytes_congr {n : ℕ} {f g : Bytes → ℝ≥0∞} (h : ∀ x, x.length = n → f x = g x) :
    avgBytes n f = avgBytes n g :=
  congrArg average (funext fun b => h _ (length_bytesOf b))

theorem avgBytes_const (n : ℕ) (c : ℝ≥0∞) : avgBytes n (fun _ => c) = c := average_const c

theorem avgBytes_zero (f : Bytes → ℝ≥0∞) : avgBytes 0 f = f [] := by
  unfold avgBytes
  rw [average_unique]
  rfl

/-- Uniform bytes are a uniform start and a uniform rest. -/
theorem avgBytes_add (m n : ℕ) (f : Bytes → ℝ≥0∞) :
    avgBytes (m + n) f = avgBytes m fun x => avgBytes n fun y => f (x ++ y) := by
  unfold avgBytes
  rw [← average_equiv (Fin.appendEquiv m n) (fun b : Fin (m + n) → BitVec 8 => f (bytesOf b)),
    average_prod]
  refine congrArg average (funext fun x => congrArg average (funext fun y => congrArg f ?_))
  unfold bytesOf
  rw [← List.ofFn_fin_append]
  refine congrArg List.ofFn (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.appendEquiv]

/-- A start of uniform bytes is uniform. -/
theorem avgBytes_take {D M : ℕ} (h : D ≤ M) (f : Bytes → ℝ≥0∞) :
    avgBytes M (fun x => f (x.take D)) = avgBytes D f := by
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [avgBytes_add]
  refine avgBytes_congr fun x hx => ?_
  simp only [List.take_left' hx]
  exact avgBytes_const E _

theorem avgBytes_one (f : Bytes → ℝ≥0∞) :
    avgBytes 1 f = average fun c : BitVec 8 => f [UInt8.ofBitVec c] := by
  refine Eq.trans (congrArg average (funext fun b => ?_))
    (average_equiv (Equiv.funUnique (Fin 1) (BitVec 8)) fun c => f [UInt8.ofBitVec c])
  rfl

/-- The bytes of a bit string, as a function. -/
def byteFun (n : ℕ) (v : BitVec (8 * n)) : Fin n → BitVec 8 :=
  fun i => v.extractLsb' (8 * i.val) 8

theorem bytes_eq_bytesOf (n : ℕ) (v : BitVec (8 * n)) : bytes n v = bytesOf (byteFun n v) := rfl

theorem byteFun_bijective (n : ℕ) : Function.Bijective (byteFun n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun v w h => bytes_injective n (by rw [bytes_eq_bytesOf, bytes_eq_bytesOf, h]), ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr (BitVec.equivFin (m := 8 * n)).toEquiv,
    Fintype.card_congr (BitVec.equivFin (m := 8)).toEquiv, Fintype.card_fin, Fintype.card_fin,
    pow_mul]

/-- The bytes of a uniform bit string are uniform. -/
theorem average_bytes (n : ℕ) (f : Bytes → ℝ≥0∞) :
    average (fun v : BitVec (8 * n) => f (bytes n v)) = avgBytes n f :=
  average_equiv (Equiv.ofBijective _ (byteFun_bijective n)) fun b => f (bytesOf b)

/-- A tuple, by its start and its last entry. -/
theorem average_snoc {α : Type} [Fintype α] (n : ℕ) (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    average G = average fun g : Fin n → α => average fun a : α => G (Fin.snoc g a) := by
  rw [← average_equiv (Fin.snocEquiv fun _ => α) G, average_prod, average_comm]
  rfl

/-- The bytes of uniform bit strings, one after the other, are uniform. -/
theorem average_blocks (n : ℕ) : ∀ (c : ℕ) (f : Bytes → ℝ≥0∞),
    average (fun o : Fin c → BitVec (8 * n) => f (List.ofFn fun i => bytes n (o i)).flatten) =
      avgBytes (n * c) f
  | 0, f => by
    rw [average_unique]
    exact (avgBytes_zero f).symm
  | c + 1, f => by
    rw [average_snoc]
    have h : ∀ (g : Fin c → BitVec (8 * n)) (a : BitVec (8 * n)),
        (List.ofFn fun i => bytes n ((Fin.snoc g a : Fin (c + 1) → BitVec (8 * n)) i)).flatten =
          (List.ofFn fun i => bytes n (g i)).flatten ++ bytes n a := by
      intro g a
      rw [List.ofFn_succ']
      simp
    simp only [h]
    rw [average_blocks n c fun y => average fun a : BitVec (8 * n) => f (y ++ bytes n a)]
    have hb : ∀ y : Bytes, (average fun a : BitVec (8 * n) => f (y ++ bytes n a)) =
        avgBytes n fun x => f (y ++ x) := fun y => average_bytes n fun x => f (y ++ x)
    simp only [hb]
    exact (avgBytes_add (n * c) n f).symm

/-! ## The number of uniform bytes -/

theorem toInt_append_singleton (x : Bytes) (u : UInt8) :
    toInt (x ++ [u]) = 256 * toInt x + u.toNat := by
  simp [toInt, List.foldl_append]

theorem average_byte (g : ℕ → ℝ≥0∞) :
    average (fun c : BitVec 8 => g (UInt8.ofBitVec c).toNat) = avgFin 256 g :=
  average_equiv (BitVec.equivFin (m := 8)).toEquiv fun t : Fin (2 ^ 8) => g t.val

/-- **The number of uniform bytes is uniform.** -/
theorem avgBytes_toInt : ∀ (n : ℕ) (g : ℕ → ℝ≥0∞),
    avgBytes n (fun x => g (toInt x)) = avgFin (256 ^ n) g
  | 0, g => by
    rw [avgBytes_zero]
    exact (average_unique (α := Fin 1) fun t => g t.val).symm
  | n + 1, g => by
    rw [avgBytes_add n 1]
    simp only [avgBytes_one, toInt_append_singleton]
    rw [avgBytes_toInt n fun t => average fun c : BitVec 8 => g (256 * t + (UInt8.ofBitVec c).toNat)]
    have hb : ∀ t : ℕ, (average fun c : BitVec 8 => g (256 * t + (UInt8.ofBitVec c).toNat)) =
        avgFin 256 fun d => g (256 * t + d) := fun t => average_byte fun d => g (256 * t + d)
    simp only [hb]
    change _ = avgFin (256 ^ n * 256) g
    rw [← avgFin_avgFin]
    refine congrArg average (funext fun t => congrArg average (funext fun d => ?_))
    rw [Nat.mul_comm]

/-- The low bits of the number of uniform bytes are uniform. -/
theorem avgBytes_toInt_mod {n m : ℕ} (h : m ≤ 8 * n) (g : ℕ → ℝ≥0∞) :
    avgBytes n (fun x => g (toInt x % 2 ^ m)) = avgFin (2 ^ m) g := by
  rw [avgBytes_toInt n fun t => g (t % 2 ^ m)]
  have hpow : 256 ^ n = 2 ^ (8 * n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h, pow_mul]
    norm_num
  rw [hpow]
  exact avgFin_mul_mod (Nat.two_pow_pos _) g

/-- The high bits of the number of uniform bytes are uniform. -/
theorem avgBytes_toInt_div {n m : ℕ} (h : m ≤ 8 * n) (g : ℕ → ℝ≥0∞) :
    avgBytes n (fun x => g (toInt x / 2 ^ (8 * n - m))) = avgFin (2 ^ m) g := by
  rw [avgBytes_toInt n fun t => g (t / 2 ^ (8 * n - m))]
  have hpow : 256 ^ n = 2 ^ m * 2 ^ (8 * n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' h, pow_mul]
    norm_num
  rw [hpow]
  exact avgFin_mul_div (Nat.two_pow_pos _) g

/-! ## A balanced digest -/

variable {p : Params} {F : FewTime}

/-- **The digest is balanced** when the selection of uniform bytes is uniform: the index of a
uniform digest is uniform, and its bytes are apart from those of the selection. -/
theorem balanced_of_select (hp : p.Valid) [Fintype F.Selection] (hpos : 0 < digestCalls p F)
    (hle : digestCalls p F ≤ 2 ^ 32)
    (hsel : ∀ f : F.Selection → ℝ≥0∞,
      avgBytes F.selectionBytes (fun x => f (F.select x)) = average f) :
    Balanced hp F where
  pos := hpos
  le := hle
  uniform := by
    intro f
    have hb := hp.bottomHeight_le
    let G : ℕ → F.Selection → ℝ≥0∞ := fun n s =>
      if hn : n < 2 ^ p.totalHeight then f (⟨n, hn⟩, s) else 0
    have hG : ∀ d : Bytes, f (⟨MessageDigest.index p d, MessageDigest.index_lt p hp d⟩,
        MessageDigest.selection p F d) = G (MessageDigest.index p d)
          (MessageDigest.selection p F d) := fun d => by
      simp only [G, dif_pos (MessageDigest.index_lt p hp d)]
    have key : ∀ x1 x2 z : Bytes, x1.length = p.treeIndexBytes → x2.length = p.leafIndexBytes →
        G (MessageDigest.index p (x1 ++ x2 ++ z)) (MessageDigest.selection p F (x1 ++ x2 ++ z)) =
          G (toInt x1 % 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight +
            toInt x2 % 2 ^ p.bottomHeight) (F.select z) := by
      intro x1 x2 z h1 h2
      have ht : (x1 ++ x2 ++ z).take p.treeIndexBytes = x1 := by
        rw [List.append_assoc]
        exact List.take_left' h1
      have hl : ((x1 ++ x2 ++ z).drop p.treeIndexBytes).take p.leafIndexBytes = x2 := by
        rw [List.append_assoc, List.drop_left' h1]
        exact List.take_left' h2
      have hs : (x1 ++ x2 ++ z).drop p.indexBytes = z :=
        List.drop_left' (by rw [List.length_append, h1, h2]; rfl)
      unfold MessageDigest.index MessageDigest.tree MessageDigest.leaf MessageDigest.selection
      rw [ht, hl, hs]
    have e1 : average (fun o : Fin (digestCalls p F) → HashOutput => f (ptD F hp o))
        = average (fun o : Fin (digestCalls p F) → BitVec (8 * 32) =>
            (fun y : Bytes => G (MessageDigest.index p (y.take (digestBytes p F)))
              (MessageDigest.selection p F (y.take (digestBytes p F))))
              (List.ofFn fun i => bytes 32 (o i)).flatten) :=
          congrArg average (funext fun o => hG _)
    have e2 : average (fun o : Fin (digestCalls p F) → BitVec (8 * 32) =>
            (fun y : Bytes => G (MessageDigest.index p (y.take (digestBytes p F)))
              (MessageDigest.selection p F (y.take (digestBytes p F))))
              (List.ofFn fun i => bytes 32 (o i)).flatten)
        = avgBytes (32 * digestCalls p F) (fun y : Bytes =>
            G (MessageDigest.index p (y.take (digestBytes p F)))
              (MessageDigest.selection p F (y.take (digestBytes p F)))) :=
          average_blocks 32 (digestCalls p F) fun y : Bytes =>
            G (MessageDigest.index p (y.take (digestBytes p F)))
              (MessageDigest.selection p F (y.take (digestBytes p F)))
    have e3 : avgBytes (32 * digestCalls p F) (fun y : Bytes =>
            G (MessageDigest.index p (y.take (digestBytes p F)))
              (MessageDigest.selection p F (y.take (digestBytes p F))))
        = avgBytes (p.treeIndexBytes + p.leafIndexBytes + F.selectionBytes) (fun d : Bytes =>
            G (MessageDigest.index p d) (MessageDigest.selection p F d)) :=
          avgBytes_take (D := digestBytes p F) (by unfold digestCalls; omega)
            (fun d => G (MessageDigest.index p d) (MessageDigest.selection p F d))
    have e4 : avgBytes (p.treeIndexBytes + p.leafIndexBytes + F.selectionBytes) (fun d : Bytes =>
            G (MessageDigest.index p d) (MessageDigest.selection p F d))
        = avgBytes p.treeIndexBytes (fun x1 => avgBytes p.leafIndexBytes fun x2 =>
            avgBytes F.selectionBytes fun z =>
              G (MessageDigest.index p (x1 ++ x2 ++ z))
                (MessageDigest.selection p F (x1 ++ x2 ++ z))) := by
          rw [avgBytes_add, avgBytes_add]
    have e5 : avgBytes p.treeIndexBytes (fun x1 => avgBytes p.leafIndexBytes fun x2 =>
            avgBytes F.selectionBytes fun z =>
              G (MessageDigest.index p (x1 ++ x2 ++ z))
                (MessageDigest.selection p F (x1 ++ x2 ++ z)))
        = avgBytes p.treeIndexBytes (fun x1 => avgBytes p.leafIndexBytes fun x2 =>
            avgBytes F.selectionBytes fun z =>
              G (toInt x1 % 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight +
                toInt x2 % 2 ^ p.bottomHeight) (F.select z)) :=
          avgBytes_congr fun x1 h1 => avgBytes_congr fun x2 h2 => avgBytes_congr fun z _ =>
            key x1 x2 z h1 h2
    have e6 : avgBytes p.treeIndexBytes (fun x1 => avgBytes p.leafIndexBytes fun x2 =>
            avgBytes F.selectionBytes fun z =>
              G (toInt x1 % 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight +
                toInt x2 % 2 ^ p.bottomHeight) (F.select z))
        = avgBytes p.treeIndexBytes (fun x1 => avgBytes p.leafIndexBytes fun x2 =>
            average fun s =>
              G (toInt x1 % 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight +
                toInt x2 % 2 ^ p.bottomHeight) s) :=
          avgBytes_congr fun x1 _ => avgBytes_congr fun x2 _ => hsel (G _)
    have e7 : avgBytes p.treeIndexBytes (fun x1 => avgBytes p.leafIndexBytes fun x2 =>
            average fun s =>
              G (toInt x1 % 2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight +
                toInt x2 % 2 ^ p.bottomHeight) s)
        = avgFin (2 ^ (p.totalHeight - p.bottomHeight)) (fun t =>
            avgBytes p.leafIndexBytes fun x2 => average fun s =>
              G (t * 2 ^ p.bottomHeight + toInt x2 % 2 ^ p.bottomHeight) s) :=
          avgBytes_toInt_mod (by unfold Params.treeIndexBytes; omega) fun t =>
            avgBytes p.leafIndexBytes fun x2 => average fun s =>
              G (t * 2 ^ p.bottomHeight + toInt x2 % 2 ^ p.bottomHeight) s
    have e8 : avgFin (2 ^ (p.totalHeight - p.bottomHeight)) (fun t =>
            avgBytes p.leafIndexBytes fun x2 => average fun s =>
              G (t * 2 ^ p.bottomHeight + toInt x2 % 2 ^ p.bottomHeight) s)
        = avgFin (2 ^ (p.totalHeight - p.bottomHeight)) (fun t =>
            avgFin (2 ^ p.bottomHeight) fun l => average fun s =>
              G (t * 2 ^ p.bottomHeight + l) s) :=
          congrArg (avgFin _) (funext fun t =>
            avgBytes_toInt_mod (by unfold Params.leafIndexBytes; omega) fun l =>
              average fun s => G (t * 2 ^ p.bottomHeight + l) s)
    have e9 : avgFin (2 ^ (p.totalHeight - p.bottomHeight)) (fun t =>
            avgFin (2 ^ p.bottomHeight) fun l => average fun s =>
              G (t * 2 ^ p.bottomHeight + l) s)
        = avgFin (2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight) (fun i =>
            average fun s => G i s) :=
          avgFin_avgFin _ _ fun i => average fun s => G i s
    have e10 : avgFin (2 ^ (p.totalHeight - p.bottomHeight) * 2 ^ p.bottomHeight) (fun i =>
            average fun s => G i s)
        = avgFin (2 ^ p.totalHeight) (fun i => average fun s => G i s) := by
          rw [← pow_add, Nat.sub_add_cancel hb]
    have e11 : avgFin (2 ^ p.totalHeight) (fun i => average fun s => G i s)
        = average (fun i : Fin (2 ^ p.totalHeight) => average fun s => f (i, s)) :=
          congrArg average (funext fun i => congrArg average (funext fun s => dif_pos i.isLt))
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans
      (e9.trans (e10.trans (e11.trans (average_prod f).symm))))))))))

end Sphincs.LeanSphincs
