# Matching and multi-affine coefficient calculus (§1)

Sources: [`Matching_verified.lean`](Matching_verified.lean) and
[`Multiaffine_verified.lean`](Multiaffine_verified.lean). These are the actual integrated
module names; there is no current `Matching.lean` or `Multiaffine.lean` drop-in file.
Both modules are imported by the [library root](../IndLorPoly.lean) at `bdaa2b8`.

`Matching_verified` imports `Basic_verified`. `Multiaffine_verified` imports
`Basic_verified`, `OperatorCommon`, and `Matching_verified`; `OperatorCommon` supplies the
shared top-level `vecFact` and `matchingBetas` definitions.

## `Matching_verified`: the square-free matching bridge

This file defines the function-valued indicator `ind B : Fin m → ℕ` and proves
`ind_of_mem`, `ind_of_not_mem`, `ind_le_one`, `ind_eq_one_iff`, `ind_eq_zero_iff`,
`sum_ind`, and `ind_inj`.

The central results are:

* `smatching_ind_of_admits`: a bijection witnessing `AdmitsSMatching S T B` yields an
  edge-weight matrix witnessing `SMatching S (ind B) (ind T)`;
* `admits_of_smatching_ind`: conversely, a `0`-`1` row/column-sum weighting yields such a
  bijection, using row bounds for injectivity and `SMatching_sum_eq` for cardinality;
* **`smatching_ind_iff`**: the equivalence of those two formulations on square-free vectors.

This is a separate proof from `Basic_verified.smatching_indicator_iff`, which uses the
`Finsupp`-valued `indFinsupp` encoding.

## `Multiaffine_verified`: coefficient computations

The module defines `toF`, `IS_monomial_sum`, and `elemSymm`, and proves:

| Declaration | Actual content |
|---|---|
| `toF_apply`, `toF_injective`, `toF_support` | Function/`Finsupp` multidegree conversions. |
| `prod_X_pow_eq_monomial` | A finite product of variable powers is one monomial, over any commutative semiring. |
| `matchingBetas_mem` | Membership in the shared finite fibre is exactly `SMatching`. |
| `vecFact_ind` | The factorial normalisation of an indicator vector is `1`. |
| `coeff_prod_X_pow`, `coeff_IS_monomial_ind` | Monomial coefficient calculus; the latter has the exact right-hand side `if SMatching S (ind B) (ind T) then 1 else 0`. |
| `CT_eq_card_filter` | `CT` is the cardinality of the corresponding filtered `powersetCard`. |
| **`coeff_elemSymm_IS`** | For `T.card = r`, the coefficient of `y^T` in the displayed finite sum of `IS_monomial_sum S (ind B)` is `CT S T`. |
| `CT_eq_zero_of_lt` | `CT S T = 0` when `m < T.card`. |
| `prod_X_eq_prod_pow_ind`, `coeff_finset_prod_X` | Square-free monomial conversions and coefficients. |
| `f_S_r_coeff` | The square-free coefficient formula for the existing `Basic_verified.fSR`. |

Both source files are free of `sorry` commands and declare no project-specific axioms.
Axiom audits of `smatching_ind_iff`, `coeff_elemSymm_IS`, and `f_S_r_coeff` report only
`propext`, `Classical.choice`, and `Quot.sound`.

## What these results do **not** establish

`IS_monomial_sum` is a polynomial-valued finite sum, not by itself a linear operator.
Accordingly, `coeff_elemSymm_IS` is a coefficient identity for an explicit sum; this file
does not by itself prove the literal polynomial identity
`fSR S r = maf m (IS S (elementary m r))` or any Lorentzian/volume-preservation theorem.

The separate, opt-in [`OperatorCompatibility.lean`](OperatorCompatibility.lean) proves
`ISm_eq_IS_monomial_sum`, `IS_elementary_eq_sum`, and `coeff_IS_elementary` to connect this
calculus with `MainTheorem_verified.IS`. The separate
[`MainTheorem_verified.lean`](MainTheorem_verified.lean) proves the algebraic identity
`maf_IS_elementary`. Neither `MainTheorem_verified` nor `OperatorCompatibility` is imported
by the root, and importing the compatibility layer also imports the main module's six
external axioms.

Even there, `Theorem_1_1` is only a conditional interface built from those axioms, not a
formal proof of the paper's main chain. Its statement quantifies over every `r : ℕ` and
omits the paper's `r ≤ m` hypothesis; this remains an unresolved statement-fidelity issue,
not something repaired by `CT_eq_zero_of_lt`. Its opaque Lorentzian and volume predicates
are real-only, not field-parametric mathematical definitions.

## Build scope

Use the repository-pinned Lean 4.36.0-rc2 and Mathlib `7881f45c` for supported builds.
The validation accompanying this documentation used direct `lean -o` with Lean 4.33.1;
it did not establish a fresh build with the pinned toolchain or `lake build`.
