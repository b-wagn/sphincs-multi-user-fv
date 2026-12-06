import Sphincs.Proof.Reduction.Translate
import Sphincs.Proof.Simulator.Bound

/-!
# The game of a table

`seededGame` is the game of `N` keys from their seeds: generate the keys, play with the secret
keys. `tableGame` is the game with the keys of the table: reveal the public keys, play with the
reveals. It stops at once when two users have the same public key.

Under a good table, in which the nodes of different users hash different inputs
(`Layout.Good`), the two are the same game: the game of the table under the labelled oracle
(`Sim.refImpl`) is the game from the seeds of the table under the oracle that answers the nodes
by their labels (`labelledImpl`).
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden
open Sphincs.MultiUser

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

/-- What a game returns: the forgery, whether it verifies, and what the game kept. -/
abbrev Outcome (p : Params) (F : FewTime) (N : ℕ) :=
  (Forgery Message (Signature p F) N × Bool) × GameState p F N

/-- The game of `N` keys from their seeds. -/
def seededGame (hp : p.Valid) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N)
    (seeds : Fin N → Seed) : OracleComp OracleWorld (Outcome p F N) := do
  let keys ← sequenceFin N fun u => keygenFromSeed p (seeds u)
  simulateQ (realImpl fun u => (keys u).2) (play hp qH r adversary fun u => (keys u).1)

/-- The game with the keys of the table, with the public keys: `none` when two users have the
same public key. -/
noncomputable def tableGame (hF : S.Describes F) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N) :
    KeyProg hp S N (Option ((Fin N → PublicKey) × Outcome p F N)) := do
  let pk ← sequenceFin N fun u => revealPublicKey u
  if Function.Injective pk then
    (fun o => some (pk, o)) <$> simulateQ (keysImpl hF) (play hp qH r adversary pk)
  else pure none

/-- The random-oracle world when the input of every node is answered by its label in the
table. -/
noncomputable def labelledImpl (L : Layout) (N : ℕ) (T : L.Table N) :
    QueryImpl OracleWorld (StateT (Eager.Cache Bytes HashOutput) ProbComp)
  | .inl n => Eager.sampleStep n
  | .inr x => @dite _ (∃ b, L.build N T b = x) (Classical.propDecidable _)
    (fun h => pure (Layout.lab T h.choose)) fun _ => Eager.hashStep x

theorem labelledImpl_build {L : Layout} {T : L.Table N} (hT : L.Good N T) (b : L.Node N) :
    labelledImpl L N T (.inr (L.build N T b)) = pure (Layout.lab T b) := by
  have h : ∃ b', L.build N T b' = L.build N T b := ⟨b, rfl⟩
  change @dite _ (∃ b', L.build N T b' = L.build N T b) (Classical.propDecidable _)
    (fun h => pure (Layout.lab T h.choose)) (fun _ => Eager.hashStep (L.build N T b)) = _
  rw [dif_pos h, Layout.injective_build hT h.choose_spec]

variable {T : (hypertree hp S).Table N}

/-- The labelled oracle answers the reveals by the table. -/
theorem refImpl_reveal (c : (hypertree hp S).Coord N) :
    refImpl ((hypertree hp S).builder N).graph T (.inr (.inl c)) = pure (T c) := rfl

/-- **The queries of the game, by reveals and with secret keys.** Under a good table
the labelled oracle answers the queries with the
keys of the table as the oracle that follows the table answers them with its secret keys. -/
theorem simulateQ_keysImpl (hA : F.Agrees) (hF : S.Describes F) (hT : (hypertree hp S).Good N T)
    {α : Type} (X : OracleComp (GameSpec p F N) α) :
    simulateQ (refImpl ((hypertree hp S).builder N).graph T) (simulateQ (keysImpl hF) X) =
      simulateQ (labelledImpl (hypertree hp S) N T)
        (simulateQ (realImpl fun u => tableSecretKey T u) X) := by
  rw [simulateQ_comp, simulateQ_comp]
  refine congrArg (fun h => simulateQ h X) (funext fun t => ?_)
  rcases t with (n | x) | ⟨u, message⟩ | ⟨u, index, selected⟩
  · exact (simulateQ_spec_query _ _).trans
      (simulateQ_spec_query (labelledImpl (hypertree hp S) N T) (.inl n)).symm
  · exact (simulateQ_spec_query _ _).trans
      (simulateQ_spec_query (labelledImpl (hypertree hp S) N T) (.inr x)).symm
  · exact (simulateQ_revealWalk _ refImpl_reveal u message).trans
      (simulateQ_randomizerWalk _ hT (labelledImpl_build hT) u message).symm
  · exact (simulateQ_revealTail _ refImpl_reveal hF u index selected).trans
      (simulateQ_signTail _ hA hF hT (labelledImpl_build hT) u index selected).symm

/-- **The game of a table is the game from its seeds.** -/
theorem simulateQ_tableGame (hA : F.Agrees) (hF : S.Describes F)
    (hT : (hypertree hp S).Good N T) (qH r : ℕ)
    (adversary : Adversary OracleWorld PublicKey Message (Signature p F) N) :
    simulateQ (refImpl ((hypertree hp S).builder N).graph T) (tableGame hF qH r adversary) =
      (fun o => some (fun u => tablePublicKey T u, o)) <$>
        simulateQ (labelledImpl (hypertree hp S) N T)
          (seededGame hp qH r adversary (Layout.seed T)) := by
  have hinj : Function.Injective fun u => tablePublicKey T u := injective_tablePublicKey hT
  unfold tableGame seededGame
  rw [simulateQ_bind, simulateQ_sequenceFin]
  simp only [simulateQ_revealPublicKey _ refImpl_reveal]
  rw [sequenceFin_pure, pure_bind, if_pos hinj, simulateQ_map, simulateQ_keysImpl hA hF hT,
    simulateQ_bind, simulateQ_sequenceFin]
  simp only [simulateQ_keygenFromSeed _ hT (labelledImpl_build hT)]
  rw [sequenceFin_pure, pure_bind]

end Sphincs.LeanSphincs
