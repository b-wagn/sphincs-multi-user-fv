import Sphincs.Proof.Reduction.BridgePlay

/-!
# The keys of the two games

The model generates the keys one after the other, each from a fresh uniform seed. The seeds may
as well all be drawn first: the keys and the cache of the random oracle after key generation
have the same distribution (`expectedValue_keygen`). Every public key is the public key that its
secret key holds.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.MultiUser Sphincs.RandomOracleModel Sphincs.Proof Sphincs.Cover

variable {p : Params}

theorem sequenceFin_succ' {m : Type → Type} [Monad m] {α : Type} (n : ℕ)
    (f : Fin (n + 1) → m α) : sequenceFin (n + 1) f =
      (f 0 >>= fun first => sequenceFin n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons first rest : Fin (n + 1) → α)) := rfl

/-- A sequence of computations, with the last one apart. -/
theorem sequenceFin_snoc {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ (n : ℕ) (f : Fin (n + 1) → m α), sequenceFin (n + 1) f = do
      let rest ← sequenceFin n fun i => f i.castSucc
      let last ← f (Fin.last n)
      pure (Fin.snoc rest last : Fin (n + 1) → α)
  | 0, f => by
    have h : ∀ first : α, (Fin.cons first Fin.elim0 : Fin 1 → α) = Fin.snoc Fin.elim0 first := by
      intro first
      funext i
      obtain rfl : i = 0 := Fin.eq_zero i
      rfl
    have h0 : sequenceFin 0 (fun i : Fin 0 => f i.succ) = pure Fin.elim0 := rfl
    have h0' : sequenceFin 0 (fun i : Fin 0 => f i.castSucc) = pure Fin.elim0 := rfl
    rw [sequenceFin_succ', h0, h0']
    simp only [pure_bind]
    exact bind_congr fun first => congrArg pure (h first)
  | n + 1, f => by
    rw [sequenceFin_succ', sequenceFin_snoc n fun i => f i.succ]
    conv_rhs => rw [sequenceFin_succ']
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun first => bind_congr fun rest => ?_
    rw [Fin.succ_last]
    refine bind_congr fun last => congrArg pure ?_
    exact Fin.cons_snoc_eq_snoc_cons first rest last

/-- The vector of the results of a sequence of computations. -/
theorem ofFnM_eq_sequenceFin {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ (n : ℕ) (f : Fin n → m α),
      Vector.ofFnM f = (fun g => Vector.ofFn g) <$> sequenceFin n f
  | 0, f => by
    have h0 : sequenceFin 0 f = pure Fin.elim0 := rfl
    rw [h0, map_pure, Vector.ofFnM_zero]
    refine congrArg pure ?_
    ext i hi
    exact absurd hi (Nat.not_lt_zero _)
  | n + 1, f => by
    rw [Vector.ofFnM_succ, ofFnM_eq_sequenceFin n, sequenceFin_snoc]
    simp only [map_bind, bind_map_left, map_pure]
    refine bind_congr fun rest => bind_congr fun last => congrArg pure ?_
    ext i hi
    by_cases h : i < n
    · simp [h, Fin.snoc]
    · have hi' : i = n := by omega
      subst hi'
      simp [Fin.snoc]

/-- The mean over the functions on `Fin (n + 1)`: first the value at `0`, then the rest. -/
theorem average_fin_succ {α : Type} [Fintype α] {n : ℕ} (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    average G = average fun a : α => average fun g : Fin n → α => G (Fin.cons a g) := by
  rw [← average_equiv (Fin.consEquiv fun _ => α) G, average_prod]
  rfl

/-- Key generation under the lazy random oracle: a uniform seed, then the keys of the seed. -/
theorem run_keygen (c : Eager.Cache Bytes HashOutput) :
    (simulateQ (impl Bytes HashOutput) (keygen p)).run c =
      ($ᵗ Seed : ProbComp Seed) >>= fun seed =>
        (simulateQ (impl Bytes HashOutput) (keygenFromSeed p seed)).run c := by
  unfold keygen
  rw [simulateQ_bind, StateT.run_bind]
  unfold impl
  rw [roSim.run_liftM]
  simp

/-- **The seeds may be drawn first.** -/
theorem expectedValue_keygen : ∀ (n : ℕ) (c : Eager.Cache Bytes HashOutput)
    (Ψ : (Fin n → PublicKey × SecretKey) × Eager.Cache Bytes HashOutput → ℝ≥0∞),
    expectedValue ((simulateQ (impl Bytes HashOutput)
        (sequenceFin n fun _ => keygen p)).run c) Ψ =
      average fun seeds : Fin n → Seed =>
        expectedValue ((simulateQ (impl Bytes HashOutput)
          (sequenceFin n fun u => keygenFromSeed p (seeds u))).run c) Ψ
  | 0, c, Ψ => by
    have h0 : ∀ f : Fin 0 → OracleComp OracleWorld (PublicKey × SecretKey),
        sequenceFin 0 f = pure Fin.elim0 := fun _ => rfl
    simp only [h0, simulateQ_pure, StateT.run_pure, expectedValue_pure]
    exact (average_const _).symm
  | n + 1, c, Ψ => by
    rw [average_fin_succ]
    simp only [sequenceFin_succ', simulateQ_bind, StateT.run_bind, expectedValue_bind,
      simulateQ_pure, StateT.run_pure, expectedValue_pure, Fin.cons_zero, Fin.cons_succ]
    rw [run_keygen, expectedValue_bind, expectedValue_uniformSample]
    refine congrArg average (funext fun seed => ?_)
    rw [average_expectedValue]
    refine expectedValue_congr_of_support fun k _ => ?_
    exact expectedValue_keygen n k.2 _

/-- The public key that key generation returns is the one that the secret key holds. -/
theorem keygenFromSeed_eq_map {m : Type → Type} [Monad m] [LawfulMonad m] [HasQuery HashSpec m]
    (seed : Seed) :
    keygenFromSeed (m := m) p seed =
      (fun k : PublicKey × SecretKey => (k.2.publicKey, k.2)) <$> keygenFromSeed p seed := by
  simp [keygenFromSeed]

/-- The keys from the seeds: every public key is the one that its secret key holds. -/
theorem publicKey_of_mem_support_sequenceFin : ∀ (n : ℕ) (seeds : Fin n → Seed)
    (c : Eager.Cache Bytes HashOutput)
    (w : (Fin n → PublicKey × SecretKey) × Eager.Cache Bytes HashOutput),
    w ∈ support ((simulateQ (impl Bytes HashOutput)
      (sequenceFin n fun u => keygenFromSeed p (seeds u))).run c) →
    ∀ u, (w.1 u).1 = (w.1 u).2.publicKey
  | 0, _, _, _, _, u => u.elim0
  | n + 1, seeds, c, w, hw, u => by
    simp only [sequenceFin_succ', simulateQ_bind, StateT.run_bind, support_bind, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨k, hk, rest, hrest, rfl⟩ := hw
    refine Fin.cases ?_ (fun u => ?_) u
    · rw [keygenFromSeed_eq_map, simulateQ_map, StateT.run_map, support_map] at hk
      obtain ⟨z, -, rfl⟩ := hk
      rfl
    · exact publicKey_of_mem_support_sequenceFin n (fun u => seeds u.succ) k.2 rest hrest u

end Sphincs.LeanSphincs
