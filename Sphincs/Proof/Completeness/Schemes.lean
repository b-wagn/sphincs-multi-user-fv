import Sphincs.Proof.Completeness.Numbers
import Sphincs.Proof.Reduction.ForestGuards

/-!
# The completeness error of FORS and of the forest

`hasCompletenessError` bounds the failures of the signer for every few-time signature whose key
has a known length. The key of FORS has 16 bytes and the key of the forest of `T` trees `32 T`:
for every valid shape `p` of the key, with any sizes of the few-time signature, the scheme has
the completeness error `completenessError p 16` and `completenessError p (32 T)`
(`Completeness/Error.lean`).
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

variable {p : Params}

/-- **leanSphincs with FORS has completeness error `completenessError p 16`.** -/
theorem fors_complete (hp : p.Valid) (k a : ℕ) :
    Completeness.HasCompletenessError (scheme p (fors k a))
      fun _ _ _ => completenessError p 16 :=
  hasCompletenessError hp (fors_correct k a) (fors_agrees k a)
    fun H parameter seed tree leaf => by
      change (eval H (Fors.publicKey k a parameter seed tree leaf >>=
        fun x => pure (bytes 16 x))).length = 16
      rw [eval_bind, eval_pure, length_bytes]

/-- **leanSphincs with the forest of `T` trees has completeness error
`completenessError p (32 T)`.** -/
theorem forest_complete (hp : p.Valid) (T : ℕ) :
    Completeness.HasCompletenessError (scheme p (forest T))
      fun _ _ _ => completenessError p (32 * T) :=
  hasCompletenessError hp (forest_correct T) (forest_agrees T)
    fun H parameter seed tree leaf => by
      change (eval H (Forest.publicKey T parameter seed tree leaf >>=
        fun x => pure (Forest.keyBytes T x))).length = 32 * T
      rw [eval_bind, eval_pure, Forest.length_keyBytes]

end Sphincs.LeanSphincs
