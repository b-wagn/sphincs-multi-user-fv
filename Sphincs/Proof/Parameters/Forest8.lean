import Sphincs.Proof.Cover.ForestMoments
import Mathlib.Tactic.Eval

/-!
# The forest with 8 trees: the table of moments

`table_8` holds the moments 1 to 8 of the fraction of the selections that `ℓ ≤ 170` signatures
cover at one instance, rounded up to 49 bits. The compiler evaluates it; the kernel checks that
it lies above the moments (`table_8_above`): it evaluates the packed columns of the tree once
and compares all entries.

A forest with another number of trees takes the same two declarations with its `T`. The moments
of the forest are evaluated for up to 170 signatures and up to the moment 8
(`Cover/ForestMoments.lean`), so its tables have at most these rows and columns.
-/

namespace Sphincs.Cover.Forest

set_option maxRecDepth 100000 in
/-- Row `ℓ` holds the moments `1, …, 8` at `ℓ` signatures, as pairs `(m, e)` for `m / 2^e`. -/
def table_8 : List (List (ℕ × ℕ)) := eval% roundedTable (momentTable 8) 170 8

set_option maxRecDepth 100000 in
theorem table_8_above : TableAbove (momentTable 8) table_8 := by decide +kernel

end Sphincs.Cover.Forest
