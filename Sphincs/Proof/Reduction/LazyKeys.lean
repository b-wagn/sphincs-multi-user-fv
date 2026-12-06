import Sphincs.Proof.Reduction.LazyGame
import Sphincs.Proof.Reduction.LazyHash

/-!
# The reveals of the keys, with the lazy table

The programs that answer the queries to the keys only reveal. With the lazy table they return
and reveal what they do with any table that has the values revealed at the end: the walk of the
randomizers of a message, the tail of a signature, the public keys.
-/

open OracleComp OracleSpec ENNReal OracleComp.EvalDist

namespace Sphincs.Proof.Sim

open Sphincs.LeanSphincs Sphincs.Proof Sphincs.RandomOracleModel Sphincs.Proof.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng : Type} [DecidableEq κ] [∀ c, DecidableEq (R c)]
  [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng]
  [∀ c, Inhabited (R c)] {G : Graph κ R ι D Rng}

theorem LazyAsTable.sequenceFin {α : Type} : ∀ (size : ℕ) {f : Fin size → Prog D Rng κ R α},
    (∀ i, LazyAsTable G (f i)) → LazyAsTable G (sequenceFin size f)
  | 0, f, _ => by
    rw [LeanSphincs.sequenceFin]
    exact LazyAsTable.pure _
  | size + 1, f, h => by
    rw [LeanSphincs.sequenceFin]
    exact (h 0).bind fun first =>
      (LazyAsTable.sequenceFin size fun i => h i.succ).bind fun rest => LazyAsTable.pure _

theorem LazyAsTable.sequenceOption : ∀ {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → Prog D Rng κ R (Option (α i))},
    (∀ i, LazyAsTable G (f i)) → LazyAsTable G (sequenceOption f)
  | 0, α, f, _ => by
    rw [LeanSphincs.sequenceOption]
    exact LazyAsTable.pure _
  | size + 1, α, f, h => by
    rw [LeanSphincs.sequenceOption]
    refine (h 0).bind fun first => ?_
    cases first with
    | none => exact LazyAsTable.pure _
    | some first =>
      dsimp only
      refine (LazyAsTable.sequenceOption fun i => h i.succ).bind fun rest => ?_
      cases rest <;> exact LazyAsTable.pure _

end Sphincs.Proof.Sim

namespace Sphincs.LeanSphincs

open Sphincs.Proof Sphincs.Proof.Sim Sphincs.RandomOracleModel Sphincs.Proof.Hidden

variable {p : Params} {hp : p.Valid} {S : Shape (2 ^ p.treeBits 0) (2 ^ p.layerHeight 0)}
  {F : FewTime} {N : ℕ}

/-! ## The programs only reveal -/

theorem lazyAsTable_revealAtom (u : Fin N) (atom : Atom (Ix p S)) :
    LazyAsTable (keyGraph hp S N) (revealAtom u atom) := by
  cases atom with
  | half i h => exact LazyAsTable.reveal _
  | seed => exact LazyAsTable.pure _
  | const value => exact LazyAsTable.pure _

theorem lazyAsTable_revealPublicKey (u : Fin N) :
    LazyAsTable (keyGraph hp S N) (revealPublicKey u) :=
  (LazyAsTable.reveal _).bind fun _ => (lazyAsTable_revealAtom u _).bind fun _ =>
    LazyAsTable.pure _

theorem lazyAsTable_revealWalk (u : Fin N) (message : Message) :
    LazyAsTable (keyGraph hp S N) (revealWalk u message) :=
  (LazyAsTable.reveal _).bind fun _ => (LazyAsTable.reveal _).bind fun _ => LazyAsTable.pure _

theorem lazyAsTable_revealSearch (u : Fin N) (key : KeyAt p) : ∀ attempts counter : ℕ,
    LazyAsTable (keyGraph hp S N) (revealSearch u key attempts counter)
  | 0, _ => LazyAsTable.pure _
  | attempts + 1, counter => by
    rw [revealSearch]
    refine (LazyAsTable.reveal _).bind fun encoding => ?_
    cases validDigits p encoding with
    | some digit => exact LazyAsTable.pure _
    | none => exact lazyAsTable_revealSearch u key attempts (counter + 1)

theorem lazyAsTable_revealLayer (u : Fin N) (index : Fin (2 ^ p.totalHeight)) (j : Fin p.layers)
    (found : Counter × (Fin p.chains → ℕ)) :
    LazyAsTable (keyGraph hp S N) (revealLayer u index j found) :=
  (LazyAsTable.sequenceFin _ fun _ => lazyAsTable_revealAtom u _).bind fun _ =>
    (LazyAsTable.sequenceFin _ fun _ => lazyAsTable_revealAtom u _).bind fun _ =>
      LazyAsTable.pure _

theorem lazyAsTable_revealOpening (hF : S.Describes F) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    LazyAsTable (keyGraph hp S N) (revealOpening hF u index selected) :=
  (LazyAsTable.readAll _ _).bind fun _ => LazyAsTable.pure _

theorem lazyAsTable_revealTail (hF : S.Describes F) (u : Fin N)
    (index : Fin (2 ^ p.totalHeight)) (selected : F.Selection) :
    LazyAsTable (keyGraph hp S N) (revealTail hF u index selected) := by
  unfold revealTail
  refine (LazyAsTable.sequenceFin _ fun j => lazyAsTable_revealSearch u _ _ _).bind fun found => ?_
  cases allSome found with
  | none => exact LazyAsTable.pure _
  | some found =>
    refine (lazyAsTable_revealOpening hF u index selected).bind fun opening => ?_
    refine (LazyAsTable.sequenceOption fun j =>
      (lazyAsTable_revealLayer u index j (found j)).map some).bind fun layers => ?_
    exact LazyAsTable.pure _

/-! ## What they return and reveal -/

variable {z : SimState hp S N}

/-- **The walk of the randomizers of a message, with the lazy table.** -/
theorem of_mem_lazy_revealWalk {u : Fin N} {message : Message}
    {w : (Digest × Digest) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N)) (revealWalk u message)).run z))
    {T : (hypertree hp S).Table N} (hT : KnownT T w.2.2.known) :
    w = (tableWalk T u message, z.1, revealAllT T (walkCoords u message) z.2) :=
  (lazyAsTable_revealWalk u message).eq_of_revealsT hw hT (revealsT_revealWalk u message)

/-- **The tail of a signature, with the lazy table.** -/
theorem of_mem_lazy_revealTail {hF : S.Describes F} {u : Fin N}
    {index : Fin (2 ^ p.totalHeight)} {selected : F.Selection}
    {w : Tail p F × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (revealTail hF u index selected)).run z))
    {T : (hypertree hp S).Table N} (hT : KnownT T w.2.2.known) :
    w = (tableTail hF T u index selected, z.1,
      revealAllT T (tailCoords hF T u index selected) z.2) :=
  (lazyAsTable_revealTail hF u index selected).eq_of_revealsT hw hT
    (revealsT_revealTail hF u index selected)

/-- **The public keys, with the lazy table.** -/
theorem of_mem_lazy_publicKeys
    {w : (Fin N → PublicKey) × SimState hp S N}
    (hw : w ∈ support ((simulateQ (lazySim (keyGraph hp S N))
      (sequenceFin N fun u => revealPublicKey u)).run z))
    {T : (hypertree hp S).Table N} (hT : KnownT T w.2.2.known) :
    w = (fun u => tablePublicKey T u, z.1,
      revealAllT T (List.ofFn fun u => pkCoords T u).flatten z.2) :=
  (LazyAsTable.sequenceFin N fun u => lazyAsTable_revealPublicKey u).eq_of_revealsT hw hT
    (RevealsT.sequenceFin N fun u => revealsT_revealPublicKey u)

end Sphincs.LeanSphincs
