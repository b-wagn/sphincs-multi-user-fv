import Sphincs.Proof.Reduction.TableGame
import Sphincs.Proof.Infrastructure.Program
import Sphincs.Proof.Infrastructure.Product

/-!
# Uniform labels in place of hashes, for `N` keys

With uniform seeds and a random oracle, the labels of the nodes of `N` keys are uniform and
independent, unless two nodes hash the same input. So a game from uniform seeds under the random
oracle is, up to the tables that are not good (`Layout.Good`: two users share a seed, or share
a parameter and a half of a label), the game under a uniform table and the oracle that answers
the nodes by their labels (`average_seeds_le`).

For the game of `N` keys this gives the bound of the simulator: the tables that are not good or
lack a further property `Extra`, and what the game with revealed keys does under the lazy table
(`average_seededGame_le`).
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser Sphincs.Cover

/-! ## A table is its seeds and its labels -/

namespace Layout

variable {L : Layout} {N : ℕ}

/-- The table with these seeds and these labels. -/
def mkTable (seeds : Fin N → Seed) (labels : L.Node N → HashOutput) : L.Table N
  | .inl u => seeds u
  | .inr (b, h) => halfAt h (labels b)

@[simp] theorem seed_mkTable (seeds : Fin N → Seed) (labels : L.Node N → HashOutput) :
    seed (mkTable seeds labels) = seeds := rfl

@[simp] theorem lab_mkTable (seeds : Fin N → Seed) (labels : L.Node N → HashOutput)
    (b : L.Node N) : lab (mkTable seeds labels) b = labels b :=
  glue_halves (labels b)

theorem mkTable_seed_lab (T : L.Table N) : mkTable (seed T) (lab T) = T := by
  funext c
  rcases c with u | ⟨b, h⟩
  · rfl
  · exact halfAt_lab T b h

variable (L N)

/-- A table is its seeds and its labels. -/
def tableEquiv : L.Table N ≃ (Fin N → Seed) × (L.Node N → HashOutput) where
  toFun T := (seed T, lab T)
  invFun sl := mkTable sl.1 sl.2
  left_inv := mkTable_seed_lab
  right_inv sl := Prod.ext rfl (funext fun b => lab_mkTable sl.1 sl.2 b)

/-- The rank of a node: the two derivations from the seed come first. -/
def nodeRank : L.Node N → ℕ
  | (_, .inl _) => 0
  | (_, .inr (.inl i)) => L.rank i + 1
  | (_, .inr (.inr _)) => 1

/-- The hash structure of `N` keys with fixed seeds: the input of a node is made of labels of
smaller rank. -/
def labelling (seeds : Fin N → Seed) : Labelling (L.Node N) Bytes HashOutput where
  input labels b := L.build N (mkTable seeds labels) b
  rank := L.nodeRank N
  input_congr labels labels' b h := by
    refine build_congr _ _ b fun c hc => ?_
    obtain ⟨u, (d | i | m)⟩ := b
    · simp only [ins, List.mem_singleton] at hc
      subst hc
      rfl
    · simp only [ins, List.mem_cons, List.mem_append, List.mem_map] at hc
      rcases hc with (rfl | ⟨jh, hjh, rfl⟩) | hc
      · exact congrArg (halfAt 0) (h (paramNode u) (Nat.succ_pos _))
      · exact congrArg (halfAt jh.2) (h (twNode u jh.1)
          (Nat.succ_lt_succ (L.rank_reads _ i jh hjh)))
      · split at hc
        · simp only [List.mem_singleton] at hc
          subst hc
          rfl
        · simp at hc
    · simp only [ins, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact congrArg (halfAt 0) (h (paramNode u) Nat.one_pos)
      · exact congrArg (halfAt 0) (h (prfNode u) Nat.one_pos)
      · exact congrArg (halfAt 1) (h (prfNode u) Nat.one_pos)

end Layout

variable {L : Layout} {N : ℕ} {α : Type}

/-- The random oracle with the nodes answered by labels is the oracle that follows the table. -/
theorem simulateQ_impl_wrap (seeds : Fin N → Seed) (labels : L.Node N → HashOutput)
    (Y : OracleComp OracleWorld α) :
    simulateQ (impl Bytes HashOutput) (simulateQ ((L.labelling N seeds).wrap labels) Y) =
      simulateQ (labelledImpl L N (Layout.mkTable seeds labels)) Y := by
  rw [simulateQ_comp]
  refine congrArg (fun h => simulateQ h Y) (funext fun t => ?_)
  rcases t with n | x
  · exact simulateQ_spec_query _ _
  · change simulateQ _ ((L.labelling N seeds).wrapHash labels x) =
      @dite _ (∃ b, L.build N (Layout.mkTable seeds labels) b = x) (Classical.propDecidable _)
        (fun h => pure (Layout.lab (Layout.mkTable seeds labels) h.choose))
        fun _ => Eager.hashStep x
    unfold Labelling.wrapHash
    by_cases h : ∃ b, L.build N (Layout.mkTable seeds labels) b = x
    · have h' : ∃ b, (L.labelling N seeds).input labels b = x := h
      rw [dif_pos h', dif_pos h, simulateQ_pure, Layout.lab_mkTable]
      rfl
    · have h' : ¬∃ b, (L.labelling N seeds).input labels b = x := h
      rw [dif_neg h', dif_neg h]
      exact simulateQ_spec_query _ _

/-- **Uniform labels in place of hashes.** A value of a game from uniform seeds under the random
oracle is at most its value under a uniform table and the oracle that follows it, the tables
that are not good counting as `1`. -/
theorem average_seeds_le (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1)
    (Y : (Fin N → Seed) → OracleComp OracleWorld α) :
    average (fun seeds : Fin N → Seed =>
        expectedValue ((simulateQ (impl Bytes HashOutput) (Y seeds)).run ∅) fun z => f z.1) ≤
      average fun T : L.Table N =>
        if L.Good N T then
          expectedValue ((simulateQ (labelledImpl L N T) (Y (Layout.seed T))).run ∅)
            fun z => f z.1
        else 1 := by
  classical
  have hstep : ∀ seeds : Fin N → Seed,
      expectedValue ((simulateQ (impl Bytes HashOutput) (Y seeds)).run ∅) (fun z => f z.1) ≤
        average fun labels : L.Node N → HashOutput =>
          if L.Good N (Layout.mkTable seeds labels) then
            expectedValue ((simulateQ (labelledImpl L N (Layout.mkTable seeds labels))
              (Y seeds)).run ∅) fun z => f z.1
          else 1 := by
    intro seeds
    refine ((L.labelling N seeds).expectedValue_run_le_average_wrap f hf (Y seeds)).trans
      (average_mono fun labels => ?_)
    by_cases hgood : L.Good N (Layout.mkTable seeds labels)
    · have hinj : (L.labelling N seeds).Good labels := Layout.injective_build hgood
      rw [if_pos hinj, if_pos hgood, simulateQ_impl_wrap]
    · rw [if_neg hgood]
      split
      · exact expectedValue_le_of_le _ fun z => hf z.1
      · exact le_rfl
  refine (average_mono hstep).trans (le_of_eq ?_)
  let G : (Fin N → Seed) → (L.Node N → HashOutput) → ℝ≥0∞ := fun seeds labels =>
    if L.Good N (Layout.mkTable seeds labels) then
      expectedValue ((simulateQ (labelledImpl L N (Layout.mkTable seeds labels))
        (Y seeds)).run ∅) fun z => f z.1
    else 1
  have h1 : average (fun seeds => average fun labels => G seeds labels) =
      average (fun sl : (Fin N → Seed) × (L.Node N → HashOutput) => G sl.1 sl.2) :=
    (average_prod fun sl : (Fin N → Seed) × (L.Node N → HashOutput) => G sl.1 sl.2).symm
  have h2 : average (fun T : L.Table N => G (Layout.seed T) (Layout.lab T)) =
      average (fun sl : (Fin N → Seed) × (L.Node N → HashOutput) => G sl.1 sl.2) :=
    average_equiv (L.tableEquiv N) fun sl : (Fin N → Seed) × (L.Node N → HashOutput) =>
      G sl.1 sl.2
  refine (h1.trans h2.symm).trans (congrArg average (funext fun T => ?_))
  change (if L.Good N (Layout.mkTable (Layout.seed T) (Layout.lab T)) then
    expectedValue ((simulateQ (labelledImpl L N (Layout.mkTable (Layout.seed T)
      (Layout.lab T))) (Y (Layout.seed T))).run ∅) fun z => f z.1 else 1) = _
  rw [Layout.mkTable_seed_lab]

/-! ## The game of `N` keys -/

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime}

/-- The game with the keys of the table returned an outcome that is won. -/
def TableWon (out : Option ((Fin N → PublicKey) × Outcome p F N)) : Prop :=
  ∃ o, out = some o ∧ Won o.2

instance (out : Option ((Fin N → PublicKey) × Outcome p F N)) : Decidable (TableWon out) :=
  match out with
  | none => isFalse fun ⟨_, h, _⟩ => by simp at h
  | some o => decidable_of_iff (Won o.2) ⟨fun h => ⟨o, rfl, h⟩, fun ⟨_, h, hw⟩ => by
      rw [Option.some.inj h]
      exact hw⟩

/-- **The game of `N` keys, by the simulator.** From uniform seeds and under the random oracle,
the game is won at most as often as: a uniform table is not good or lacks `Extra`; or the game
with revealed keys, under the lazy table, ends in `P` or pays for its guesses. Here `P` is any
event that a won game implies, under every good table with `Extra`, unless a guess at a hidden
value was right. -/
theorem average_seededGame_le (hA : F.Agrees) (hF : S.Describes F) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (Extra : (hypertree hp S).Table N → Prop) [DecidablePred Extra]
    (P : (Option ((Fin N → PublicKey) × Outcome p F N) × State Bytes HashOutput) ×
      HState ((hypertree hp S).Coord N) ((hypertree hp S).Val N) Bytes HashOutput → Prop)
    [DecidablePred P]
    (hWP : ∀ T, (hypertree hp S).Good N T → Extra T →
      ∀ w ∈ support ((simulateQ (tableSim ((hypertree hp S).builder N).graph T)
        (tableGame hF qH r adversary)).run (State.init, Hidden.State.init ∅)),
      TableWon w.1 → w.2.2.hit = true ∨ P ((w.1, w.2.1), w.2.2)) :
    average (fun seeds : Fin N → Seed =>
        Pr[fun z => Won z.1 | (simulateQ (impl Bytes HashOutput)
          (seededGame hp qH r adversary seeds)).run ∅]) ≤
      average (fun T : (hypertree hp S).Table N =>
          if (hypertree hp S).Good N T ∧ Extra T then (0 : ℝ≥0∞) else 1) +
        expectedValue ((simulateQ (lazySim ((hypertree hp S).builder N).graph)
            (tableGame hF qH r adversary)).run (State.init, Hidden.State.init ∅))
          (fun w => (if P ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) := by
  classical
  have hle := average_seeds_le (L := hypertree hp S) (N := N)
    (fun o : Outcome p F N => if Won o then (1 : ℝ≥0∞) else 0) (fun o => by split <;> simp)
    (seededGame hp qH r adversary)
  simp only [expectedValue_ite_one] at hle
  refine hle.trans ((average_mono fun T => ?_).trans
    (average_refImpl_le ((hypertree hp S).builder N).graph
      (fun T => (hypertree hp S).Good N T ∧ Extra T)
      (fun T hT => Layout.injective_build hT.1) (tableGame hF qH r adversary)
      (fun w => TableWon w.1) P fun T hT => hWP T hT.1 hT.2))
  by_cases hT : (hypertree hp S).Good N T
  swap
  · rw [if_neg hT, if_neg (show ¬((hypertree hp S).Good N T ∧ Extra T) from fun h => hT h.1)]
  by_cases hE : Extra T
  swap
  · rw [if_pos hT, if_neg (show ¬((hypertree hp S).Good N T ∧ Extra T) from fun h => hE h.2)]
    exact probEvent_le_one
  · rw [if_pos hT, if_pos (show (hypertree hp S).Good N T ∧ Extra T from ⟨hT, hE⟩),
      simulateQ_tableGame hA hF hT]
    refine le_of_eq ?_
    rw [show (((fun o => some (fun u => tablePublicKey T u, o)) <$>
        simulateQ (labelledImpl (hypertree hp S) N T)
          (seededGame hp qH r adversary (Layout.seed T)) :
          StateT (Eager.Cache Bytes HashOutput) ProbComp
            (Option ((Fin N → PublicKey) × Outcome p F N))).run ∅) =
        (fun z : Outcome p F N × Eager.Cache Bytes HashOutput =>
          (some (fun u => tablePublicKey T u, z.1), z.2)) <$>
          (simulateQ (labelledImpl (hypertree hp S) N T)
            (seededGame hp qH r adversary (Layout.seed T))).run ∅ from StateT.run_map _ _ _,
      probEvent_map]
    have hpred : ((fun w : Option ((Fin N → PublicKey) × Outcome p F N) ×
        Eager.Cache Bytes HashOutput => TableWon w.1) ∘
          fun z : Outcome p F N × Eager.Cache Bytes HashOutput =>
            (some (fun u => tablePublicKey T u, z.1), z.2)) = fun z => Won z.1 :=
      funext fun z => propext ⟨fun ⟨o, ho, hw⟩ => by
        rw [← Option.some.inj ho] at hw
        exact hw, fun h => ⟨_, rfl, h⟩⟩
    rw [hpred]

end Sphincs.LeanSphincs
