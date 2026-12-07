import Sphincs.Proof.Cover.Covered

/-!
# The bound on forgeries among `N` users

`forgeryBound N qH hashes cover` bounds the advantage in the game of
`Model/MultiUserUnforgeability.lean` among `N` users whose keys have at most `hashes` hashes,
against an adversary whose own hash calls and the verification of whose forgery take at most
`qH` hash calls. The few-time signature and the number of signatures enter through `cover` only:
a bound on `coverMax` (`Cover/Covered.lean`), the expected largest fraction of digests that the
signatures of one of the `N` keys cover.
-/

open scoped ENNReal

namespace Sphincs.LeanSphincs

/-- The bound on the advantage among `N` users with `qH` hash calls, for keys with at most
`hashes` hashes:

* `qH · cover`: a hash call finds a digest that the signatures of a key cover;
* `qH · 2 / 2^128`: a randomizer of a signature meets a digest that the adversary asked for
  before;
* `qH · 4 / 2^128`: a hash call meets a hash of a key or the encoding of a signed message, or
  guesses a hidden value;
* `qH · 2 N / 2^256`: a hash call guesses the seed of one of the `N` keys;
* `N (N - 1) / 2 · 4 qH / 2^256`: two users have the same 128-bit parameter, and a hash call
  does one of the three above for the second of them;
* `N (N - 1) / 2 · (2 hashes + 2) / 2^256`: two users have the same seed, or the same parameter
  and the same value in one half of one of the hashes of their keys. Most hashes of a key are
  the `2^32` encodings of every WOTS+C key (`Params.hashes`, `Reduction/Count.lean`). -/
noncomputable def forgeryBound (N qH hashes : ℕ) (cover : ℝ≥0∞) : ℝ≥0∞ :=
  qH * (cover + 6 / 2 ^ 128 + 2 * N / 2 ^ 256) +
    (N * (N - 1) / 2 : ℕ) * ((2 * hashes + 2 + 4 * qH) / 2 ^ 256)

end Sphincs.LeanSphincs
