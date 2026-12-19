# Executable matching computations for §1

Source: [`Computable.lean`](Computable.lean), in namespace `IndLorPoly.Computable`.
At `bdaa2b8` this module is imported by the [library root](../IndLorPoly.lean). It imports
`Mathlib` directly and does not import `Basic_verified`; consequently its `CT` and
`AdmitsSMatching` are separate from the declarations of the same names in `IndLorPoly`.

## Definitions

* `Seq m n := Fin n → Finset (Fin m)` represents `S = (S₁, …, Sₙ)`.
* `gammaEdge` and `gammaEdges` describe the bipartite graph `Γ_S`, with an edge `(i,j)`
  exactly when `i ∈ S j`; `mem_gammaEdges` is the membership specification.
* `AdmitsSMatching S T B` uses a function `f : Fin m → Fin n` which is injective on `B`
  and, for every `i ∈ B`, satisfies `f i ∈ T` and `i ∈ S (f i)`. This is an
  injective-partial-map presentation, not syntactically the bijection presentation in
  `Basic_verified`.
* The **noncomputable** `CT S T` counts the filtered `T.card`-subsets of `Fin m`. It is
  not a computable evaluator for the abstract matching statistic.
* `matricesRowBounded α` bounds each entry in row `i` by `α i`. `SMatch S α` retains
  matrices with the required row sums and graph support; `colSum` gives their column-sum
  vectors and `smatchBetas S α` is the image of `SMatch S α` under `colSum`.

Thus the executable weight-matrix enumeration and the noncomputable `CT` counter should
not be described as one uniformly computable development.

## Proved results

The file contains no `axiom` declarations or `sorry` commands. Its proved specifications
and bookkeeping lemmas are:

* `mem_CT_iff`, `CT_le_choose`, `CT_eq_zero_iff`, and `CT_pos_iff` for the filtered count;
* `admitsSMatching_mono` and `CT_mono` for monotonicity in `S`;
* `mem_matricesRowBounded` and `mem_SMatch`, including completeness of the finite matrix
  enumeration for every matrix with the prescribed row sums and support;
* `sum_colSum`, the double-counting identity behind equality of total row and column sums.

Representative theorem audits report only `propext`, `Classical.choice`, and `Quot.sound`;
there is no additional project-specific axiom in this module.

## Example 1.4: evaluated, not theorem-certified

For `ex14`, `ex14α = ![0,2,2,1]`, and `ex14β = ![2,2,1]`, the four `#eval` commands at the
end of the source print:

```text
8
36
17
5
```

In order, these are the number of graph edges, matrices in `SMatch`, distinct column-sum
vectors in `smatchBetas`, and matrices whose column sum is exactly `ex14β`. In particular,
there are five matrices with the paper's displayed degree pair, not merely the two examples
shown in the paper.

These are Lean evaluator outputs, **not** proved equalities. No `decide` or `native_decide`
theorem certifies them, and no theorem identifies this module's injective-partial-map
`AdmitsSMatching` with the bijection-based definition in `Basic_verified`. Such equivalence
and kernel-checked example theorems remain available follow-up work, not completed results.

## Build scope

Use the repository-pinned Lean 4.36.0-rc2 and Mathlib `7881f45c` for supported builds.
The validation accompanying this documentation used direct `lean -o` with Lean 4.33.1;
it did not establish a fresh build with the pinned toolchain or `lake build`.
