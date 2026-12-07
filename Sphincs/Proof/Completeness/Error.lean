import Sphincs.Proof.Cover.Covered
import Sphincs.Scheme.LeanSphincs.Scheme

/-!
# The bound on failures of the signer

The signer returns `⊥` when one of its two searches runs out of attempts: the walk of the
randomizers, which looks for an index in the kept subtree, or the counters of a WOTS+C key, which
look for digits that sum to `T`. `completenessError` bounds the probability, over the random
oracle, that there is a key and a message at all for which a search fails. It does not depend on
the number of users or on what an adversary asks.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

/-- The probability that a counter of WOTS+C encodes: the fraction of the 16-byte hashes whose
digits sum to `T`. -/
noncomputable def encodeProb (p : Params) : ℝ≥0∞ :=
  Cover.average fun digest : Digest =>
    if ∑ i, WotsC.digits p digest i = p.targetSum then 1 else 0

/-- The bound on the probability that some signing request fails, for a few-time signature whose
keys have `keyBytes` bytes:

* `2^768 · (1 - 2^b / 2^h) ^ attemptLimit`: there are a key, a message, a start and an odd step
  whose walk of `attemptLimit` randomizers finds no index in the kept subtree. A candidate lands
  with probability `2^b / 2^h`, and there are at most `2^768` walks;
* `(256^64 + 256^(48 + keyBytes)) · (1 - encodeProb) ^ counterLimit`: there are a parameter, an
  address and a message, a node of 16 bytes or the key of an instance, none of whose
  `counterLimit` counters encodes. -/
noncomputable def completenessError (p : Params) (keyBytes : ℕ) : ℝ≥0∞ :=
  2 ^ 768 * (1 - 2 ^ p.keptHeight / 2 ^ p.totalHeight) ^ attemptLimit +
    (256 ^ 64 + 256 ^ (48 + keyBytes)) * (1 - encodeProb p) ^ WotsC.counterLimit

end Sphincs.LeanSphincs
