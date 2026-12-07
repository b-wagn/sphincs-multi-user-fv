import Sphincs.Proof.Cover.ForsMoments
import Mathlib.Tactic.Eval

/-!
# FORS with 24 trees of height 10: the table of moments

`table_24_10` holds the moments 1 to 8 of the fraction of the selections that `ℓ ≤ 170`
signatures cover at one instance, rounded up to 49 bits. The compiler evaluates it; the kernel
checks that it lies above the moments (`table_24_10_above`).

A certificate with the last level `L` reads the rows up to `L` and counts an instance with more
signatures as covered entirely. So the rows have to reach well above the signatures per kept
instance, `r / 2^b`: the certificates of `Height24Fors.lean` read 140 rows at 17 and 20
signatures per instance and 170 rows at 25 to 32.

FORS of another size takes the same two declarations with its `k` and `a`.
-/

namespace Sphincs.Cover.Fors

set_option maxRecDepth 100000 in
/-- Row `ℓ` holds the moments `1, …, 8` at `ℓ` signatures, as pairs `(m, e)` for `m / 2^e`. -/
def table_24_10 : List (List (ℕ × ℕ)) := eval% roundedTable (momentTable 24 10) 170 8

set_option maxRecDepth 100000 in
theorem table_24_10_above : TableAbove (momentTable 24 10) table_24_10 := by decide +kernel

end Sphincs.Cover.Fors
