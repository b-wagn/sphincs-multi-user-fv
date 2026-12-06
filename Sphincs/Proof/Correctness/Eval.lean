import Sphincs.Scheme.LeanSphincs.Scheme
import Mathlib.Tactic.IrreducibleDef

/-!
# The scheme under one hash function

Key generation from a seed, signing and verification call the hash oracle and nothing else. Under
a fixed hash function `H` they are functions: `eval H x` is the value of the computation `x`, and
`log H x` the inputs it hashes, in order. The correctness of the scheme is a fact about these
values, for every `H`.
-/

namespace Sphincs.LeanSphincs

/-- A hash function. -/
abbrev HashFun := Bytes → HashOutput

/-- A computation under one hash function: its value and the inputs it hashes, in order. -/
def Det (α : Type) : Type := HashFun → α × List Bytes

/-- Run `x`, then `f` on its value. Sealed: the kernel never runs a computation, so a long search
of the signer stays folded. -/
irreducible_def Det.bind {α β : Type} (x : Det α) (f : α → Det β) : Det β :=
  fun H => ((f (x H).1 H).1, (x H).2 ++ (f (x H).1 H).2)

instance : Monad Det where
  pure a := fun _ => (a, [])
  bind := Det.bind

instance : LawfulMonad Det := LawfulMonad.mk' Det
  (id_map := fun x => by
    change Det.bind x (pure ∘ id) = x
    funext H
    rw [Det.bind_def]
    exact Prod.ext rfl (List.append_nil _))
  (pure_bind := fun a f => by
    change Det.bind (pure a) f = f a
    funext H
    rw [Det.bind_def]
    rfl)
  (bind_assoc := fun x f g => by
    change Det.bind (Det.bind x f) g = Det.bind x fun a => Det.bind (f a) g
    funext H
    simp only [Det.bind_def, List.append_assoc])

instance : HasQuery HashSpec Det where
  query input := fun H => (H input, [input])

/-- The value of a computation under the hash function `H`. The definition is sealed: the kernel
never unfolds it, and every step of a proof below is one of the lemmas that follow. -/
irreducible_def eval (H : HashFun) {α : Type} (x : Det α) : α := (x H).1

/-- The inputs that a computation hashes under the hash function `H`, in order. Sealed like
`eval`. -/
irreducible_def log (H : HashFun) {α : Type} (x : Det α) : List Bytes := (x H).2

variable (H : HashFun) {α β : Type}

/-! ## Values -/

@[simp] theorem eval_pure (a : α) : eval H (pure a : Det α) = a := by
  rw [eval_def]; rfl

@[simp] theorem eval_bind (x : Det α) (f : α → Det β) :
    eval H (x >>= f) = eval H (f (eval H x)) := by
  change eval H (Det.bind x f) = _
  simp only [eval_def, Det.bind_def]

@[simp] theorem eval_map (f : α → β) (x : Det α) : eval H (f <$> x) = f (eval H x) := by
  change eval H (Det.bind x (pure ∘ f)) = _
  simp only [eval_def, Det.bind_def]
  rfl

theorem eval_ite (c : Prop) [Decidable c] (x y : Det α) :
    eval H (if c then x else y) = if c then eval H x else eval H y := by
  split <;> rfl

@[simp] theorem eval_hash (input : Bytes) : eval H (Hashing.hash input) = H input := by
  rw [eval_def]; rfl

@[simp] theorem eval_tweakable (parameter : Digest) (address : Address) (payload : Bytes) :
    eval H (Hashing.tweakable parameter address payload) =
      firstHalf (H (Hashing.tweakableInput parameter address payload)) := by
  rw [Hashing.tweakable, eval_bind, eval_pure, eval_hash]

@[simp] theorem eval_derive (parameter : Digest) (seed : Seed) (address : Address) :
    eval H (Hashing.derive parameter seed address) =
      H (Hashing.tweakableInput parameter address (bytes 32 seed)) := by
  rw [Hashing.derive, eval_hash]

/-! ## Hashed inputs -/

@[simp] theorem log_pure (a : α) : log H (pure a : Det α) = [] := by
  rw [log_def]; rfl

@[simp] theorem log_bind (x : Det α) (f : α → Det β) :
    log H (x >>= f) = log H x ++ log H (f (eval H x)) := by
  change log H (Det.bind x f) = _
  simp only [log_def, eval_def, Det.bind_def]

@[simp] theorem log_map (f : α → β) (x : Det α) : log H (f <$> x) = log H x := by
  change log H (Det.bind x (pure ∘ f)) = _
  simp only [log_def, Det.bind_def]
  exact List.append_nil _

theorem log_ite (c : Prop) [Decidable c] (x y : Det α) :
    log H (if c then x else y) = if c then log H x else log H y := by
  split <;> rfl

@[simp] theorem log_hash (input : Bytes) : log H (Hashing.hash input) = [input] := by
  rw [log_def]; rfl

@[simp] theorem log_tweakable (parameter : Digest) (address : Address) (payload : Bytes) :
    log H (Hashing.tweakable parameter address payload) =
      [Hashing.tweakableInput parameter address payload] := by
  rw [Hashing.tweakable, log_bind, log_pure, log_hash, List.append_nil]

@[simp] theorem log_derive (parameter : Digest) (seed : Seed) (address : Address) :
    log H (Hashing.derive parameter seed address) =
      [Hashing.tweakableInput parameter address (bytes 32 seed)] := by
  rw [Hashing.derive, log_hash]

/-- `sequenceFin` hashes what its computations hash. -/
theorem mem_log_sequenceFin (size : ℕ) (f : Fin size → Det α) (input : Bytes) :
    input ∈ log H (sequenceFin size f) ↔ ∃ i, input ∈ log H (f i) := by
  induction size with
  | zero =>
    rw [sequenceFin, log_pure]
    exact ⟨fun h => absurd h (by simp), fun ⟨i, _⟩ => i.elim0⟩
  | succ size ih =>
    rw [sequenceFin, log_bind, log_bind, log_pure, List.append_nil, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, h⟩
      refine Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) i h

/-! ## Sequences and folds -/

/-- The computations of `sequenceFin` are evaluated one by one. -/
@[simp] theorem eval_sequenceFin (size : ℕ) (f : Fin size → Det α) :
    eval H (sequenceFin size f) = fun i => eval H (f i) := by
  induction size with
  | zero => exact funext fun i => i.elim0
  | succ size ih =>
    rw [sequenceFin, eval_bind, eval_bind, eval_pure, ih]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- A monadic fold is the fold of the values. -/
@[simp] theorem eval_foldlM {γ : Type} (f : α → γ → Det α) (init : α) (l : List γ) :
    eval H (l.foldlM f init) = l.foldl (fun value x => eval H (f value x)) init := by
  induction l generalizing init with
  | nil => rw [List.foldlM_nil, eval_pure, List.foldl_nil]
  | cons x l ih => rw [List.foldlM_cons, eval_bind, ih, List.foldl_cons]

/-- `sequenceOption` succeeds when every computation does. -/
theorem eval_sequenceOption_eq_some {size : ℕ} {α : Fin size → Type}
    (f : (i : Fin size) → Det (Option (α i))) (values : (i : Fin size) → α i)
    (h : ∀ i, eval H (f i) = some (values i)) :
    eval H (sequenceOption f) = some values := by
  induction size with
  | zero =>
    rw [sequenceOption, eval_pure]
    exact congrArg some (funext fun i => i.elim0)
  | succ size ih =>
    rw [sequenceOption, eval_bind, h 0]
    simp only [eval_bind]
    rw [ih (fun i => f i.succ) (fun i => values i.succ) fun i => h i.succ]
    simp only [eval_pure]
    refine congrArg some (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- What `sequenceOption` returns is what every computation returns. -/
theorem eval_sequenceOption_some {size : ℕ} {α : Fin size → Type}
    (f : (i : Fin size) → Det (Option (α i))) (values : (i : Fin size) → α i)
    (h : eval H (sequenceOption f) = some values) (i : Fin size) :
    eval H (f i) = some (values i) := by
  induction size with
  | zero => exact i.elim0
  | succ size ih =>
    rw [sequenceOption, eval_bind] at h
    cases h0 : eval H (f 0) with
    | none => simp [h0] at h
    | some first =>
      simp only [h0, eval_bind] at h
      cases hrest : eval H (sequenceOption fun i => f i.succ) with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, eval_pure, Option.some.injEq] at h
        subst h
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h0
        · simpa using ih (fun i => f i.succ) rest hrest i

end Sphincs.LeanSphincs
