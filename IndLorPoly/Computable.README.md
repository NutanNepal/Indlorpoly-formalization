# Example 1.4

[Computable.lean](Computable.lean) enumerates supported nonnegative integer
matrices for $S=(\{1,2,3,4\},\{2,3\},\{3,4\})$ and row sums $(0,2,2,1)$.
Lean indexes the elements starting at zero.

| Quantity | Lean expression | Count |
|---|---|---:|
| Graph edges | `gammaEdges ex14` | 8 |
| Weight matrices with the given row sums | `SMatch ex14 ex14α` | 36 |
| Distinct column-sum vectors | `smatchBetas ex14 ex14α` | 17 |
| Matrices with column sums $(2,2,1)$ | Filter by `colSum w = ex14β` | 5 |

[Checks.lean](../Checks.lean) evaluates these counts with `#guard`.
The separate statistic [`CT`](Basic_verified.lean) counts matchable image
sets and is noncomputable. The empty matching is tested by a Lean proof.
