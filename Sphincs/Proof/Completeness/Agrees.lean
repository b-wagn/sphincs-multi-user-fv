import Sphincs.Proof.Correctness.Scheme

/-!
# From the random-oracle world to one hash function

The algorithms of the scheme call the hash oracle and nothing else, in every monad that has one.
`Agrees x y` says that the computation `x` of the random-oracle world and its counterpart `y`
under one hash function are the same program: one computation with hash calls only, read in both
monads. The proofs follow the structure of the program, and `agrees` does that.

So when the hash oracle answers the inputs that `y` hashes by a function `H`, the computation `x`
returns the value of `y` under `H` (`Agrees.simulateQ_eq_pure`).
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

/-- The random-oracle world when the hash oracle answers by `H`: uniform sampling stays. -/
noncomputable def funImpl (H : HashFun) : QueryImpl OracleWorld ProbComp :=
  OracleComp.unifFwdAnswerImpl (fun input => (H input : Id HashOutput))

/-- The hash call of a monad, as an answer to the queries of the hash oracle. -/
def hashImpl (m : Type → Type) [Monad m] [HasQuery HashSpec m] : QueryImpl HashSpec m :=
  fun input => Hashing.hash input

/-- The computation `x` of the random-oracle world and the computation `y` under one hash
function are one program with hash calls only. -/
def Agrees {α : Type} (x : OracleComp OracleWorld α) (y : Det α) : Prop :=
  ∃ program : OracleComp HashSpec α,
    x = simulateQ (hashImpl (OracleComp OracleWorld)) program ∧
      y = simulateQ (hashImpl Det) program

variable {α β : Type}

theorem Agrees.pure (a : α) : Agrees (Pure.pure a) (Pure.pure a) :=
  ⟨Pure.pure a, by simp, by simp⟩

theorem Agrees.bind {x : OracleComp OracleWorld α} {y : Det α}
    {f : α → OracleComp OracleWorld β} {g : α → Det β}
    (hx : Agrees x y) (hf : ∀ a, Agrees (f a) (g a)) : Agrees (x >>= f) (y >>= g) := by
  obtain ⟨program, rfl, rfl⟩ := hx
  choose rest hf hg using hf
  refine ⟨program >>= rest, ?_, ?_⟩
  · rw [simulateQ_bind]
    exact bind_congr fun a => hf a
  · rw [simulateQ_bind]
    exact bind_congr fun a => hg a

theorem Agrees.ite (c : Prop) [Decidable c] {x x' : OracleComp OracleWorld α} {y y' : Det α}
    (hx : Agrees x y) (hx' : Agrees x' y') :
    Agrees (if c then x else x') (if c then y else y') := by
  split <;> assumption

theorem Agrees.hash (input : Bytes) : Agrees (Hashing.hash input) (Hashing.hash input) :=
  ⟨liftM (HashSpec.query input), by rw [simulateQ_spec_query]; rfl,
    by rw [simulateQ_spec_query]; rfl⟩

theorem Agrees.sequenceFin (size : ℕ) {f : Fin size → OracleComp OracleWorld α}
    {g : Fin size → Det α} (h : ∀ i, Agrees (f i) (g i)) :
    Agrees (sequenceFin size f) (sequenceFin size g) := by
  induction size with
  | zero => exact Agrees.pure _
  | succ size ih =>
    unfold LeanSphincs.sequenceFin
    exact Agrees.bind (h 0) fun first =>
      Agrees.bind (ih fun i => h i.succ) fun rest => Agrees.pure _

theorem Agrees.foldlM {γ : Type} {f : α → γ → OracleComp OracleWorld α} {g : α → γ → Det α}
    (h : ∀ value x, Agrees (f value x) (g value x)) (init : α) (l : List γ) :
    Agrees (l.foldlM f init) (l.foldlM g init) := by
  induction l generalizing init with
  | nil => exact Agrees.pure _
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact Agrees.bind (h init x) fun value => ih value

theorem Agrees.sequenceOption {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → OracleComp OracleWorld (Option (α i))}
    {g : (i : Fin size) → Det (Option (α i))} (h : ∀ i, Agrees (f i) (g i)) :
    Agrees (sequenceOption f) (sequenceOption g) := by
  induction size with
  | zero => exact Agrees.pure _
  | succ size ih =>
    unfold LeanSphincs.sequenceOption
    refine Agrees.bind (h 0) fun first => ?_
    cases first with
    | none => exact Agrees.pure _
    | some first =>
      refine Agrees.bind (ih fun i => h i.succ) fun rest => ?_
      cases rest with
      | none => exact Agrees.pure _
      | some rest => exact Agrees.pure _

/-- A hash call of the random-oracle world is a query to its hash oracle. -/
theorem simulateQ_hash {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl OracleWorld m) (input : Bytes) :
    simulateQ impl (Hashing.hash input : OracleComp OracleWorld HashOutput) =
      impl (.inr input) := by
  unfold Hashing.hash
  exact simulateQ_spec_query impl (.inr input)

/-- **One program, any oracle.** When the hash oracle answers the inputs that `y` hashes under
`H` by `H`, the computation `x` returns the value of `y` under `H`. -/
theorem Agrees.simulateQ_eq_pure {x : OracleComp OracleWorld α} {y : Det α} (h : Agrees x y)
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl OracleWorld m) (H : HashFun)
    (himpl : ∀ input ∈ log H y, impl (.inr input) = Pure.pure (H input)) :
    simulateQ impl x = Pure.pure (eval H y) := by
  obtain ⟨program, rfl, rfl⟩ := h
  induction program using OracleComp.inductionOn with
  | pure a => simp
  | query_bind input rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at himpl ⊢
    have hstep : hashImpl Det input = (Hashing.hash input : Det HashOutput) := rfl
    rw [hstep, log_bind, log_hash, eval_hash] at himpl
    have hhash : hashImpl (OracleComp OracleWorld) input =
        (Hashing.hash input : OracleComp OracleWorld HashOutput) := rfl
    rw [hhash, simulateQ_hash, himpl input (by simp), pure_bind, hstep, eval_bind, eval_hash]
    exact ih (H input) fun input' hmem => himpl input' (by simp [hmem])

/-- When the hash oracle answers by `H`, the computation returns its value under `H`. -/
theorem Agrees.simulateQ_funImpl {x : OracleComp OracleWorld α} {y : Det α} (h : Agrees x y)
    (H : HashFun) : simulateQ (funImpl H) x = Pure.pure (eval H y) :=
  h.simulateQ_eq_pure (funImpl H) H fun input _ => by
    unfold funImpl OracleComp.unifFwdAnswerImpl
    rfl

/-- Close a goal about a program that one of `rules` describes. -/
syntax "agrees_rules" "[" term,* "]" : tactic

macro_rules
  | `(tactic| agrees_rules []) => `(tactic| fail "no rule applies")
  | `(tactic| agrees_rules [$r]) => `(tactic| with_reducible apply $r)
  | `(tactic| agrees_rules [$r, $rs,*]) =>
    `(tactic| first | with_reducible apply $r | agrees_rules [$rs,*])

/-- One step of a proof that follows the structure of a program. -/
macro "agrees_step" "[" rules:term,* "]" : tactic =>
  `(tactic| first
    | intro _
    | with_reducible exact Agrees.pure _
    | with_reducible exact Agrees.hash _
    | agrees_rules [$rules,*]
    | with_reducible apply Agrees.sequenceFin
    | with_reducible apply Agrees.sequenceOption
    | with_reducible apply Agrees.foldlM
    | with_reducible apply Agrees.ite
    | with_reducible apply Agrees.bind
    | split)

/-- Follow the structure of a program, with `rules` for the programs it calls. -/
macro "agrees" "[" rules:term,* "]" : tactic =>
  `(tactic| repeat' agrees_step [$rules,*])

end Sphincs.LeanSphincs
