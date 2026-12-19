# §2 symbol of the inducing operator

Primary source: [`Symbol_verified.lean`](Symbol_verified.lean), namespace
`IndLorPoly.Symbol`. The current file imports `Mathlib` and `Basic_verified`, and is
imported by the [library root](../IndLorPoly.lean) at `bdaa2b8`. There is no current
`IndLorPoly/Symbol.lean`; build commands or links using that name are stale.

## Proved algebra and combinatorics

| Paper object or step | Current Lean declarations |
|---|---|
| Box `0 ≤ α ≤ κ` and support in that box | `boxFinset`, `mem_boxFinset`, `InBox`, `InBox.zero` |
| Factorials, divided powers, multinomial coefficients | `vecFact`, `vecFact_pos`, `vecFact_ne_zero`, `xBr`, `xBr_zero`, `vecMultinom`, `vecMultinom_eq_div` |
| Function/`Finsupp` exponent conversion | `vecToFinsupp`, `finsuppToVec`, `vecToFinsupp_apply`, `finsuppToVec_vecToFinsupp` |
| Monomial normalisation | `prod_X_pow_eq_monomial`, `xBr_eq` |
| Expansion of `(x+u)^κ` | `prod_add_pow_eq_sum` |
| Finite matching fibres | `matchingBetas`, `mem_matchingBetas` |
| Inducing operator on the monomial basis | `inducingOperator`, `inducingOperator_monomial`, `inducingOperator_xBr` |
| Expansion-form definition of a symbol | `symbol`, `yBrInl`, `uBrInr`, `symbolIS`, **`symbolIS_eq`** |
| Matching lattice points and fibre-wise EGF form | `symLattice`, `mem_symLattice`, `symLatticeFam`, `EGF`, `sub_sub_self_vec`, **`symbolIS_eq_latticeEGF`** |

All of these proof bodies are free of `sorry` commands. Axiom audits of
`prod_add_pow_eq_sum`, `inducingOperator_xBr`, `symbolIS_eq`, and
`symbolIS_eq_latticeEGF` report only `propext`, `Classical.choice`, and `Quot.sound`.

Two other root modules complete the single-set EGF and support formulations:

* [`SymbolEGF_verified.lean`](SymbolEGF_verified.lean) proves
  `symbolIS_eq_scaled_latticeEGF` and `symbolIS_eq_smul_latticeEGF`, namely
  `symbolIS S κ = vecFact κ • EGF (symLattice S κ)` in scalar notation;
* [`SymbolSupport_verified.lean`](SymbolSupport_verified.lean) proves the monomial formula
  `symbolIS_eq_sum_monomial`, the coefficient formula `coeff_symbolIS_pairExponent`, and
  **`support_symbolIS`**, which identifies polynomial support with
  `(symLattice S κ).image pairExponent`.

The fibre-wise `symbolIS_eq_latticeEGF` in the primary file should not be confused with
these later single-set identities.

## One cited axiom, with an unresolved statement mismatch

`IsLorentzianPoly` and `IsVolumePoly` are **opaque predicates over real-coefficient
polynomials**. Their arbitrary finite variable-index types do not make their coefficient
field arbitrary, and neither predicate supplies a formal mathematical definition.

This module declares exactly one project-specific axiom:

* **`Prop_2_1_volume`**, a boxed volume-preservation assertion for positive `κ`.

There is no current `Prop_2_1_lorentzian` declaration. The Lorentzian half of Proposition
2.1 is therefore not supplied here.

**Statement-fidelity defect:** the paper's Proposition 2.1 includes a hypothesis that `T`
preserves homogeneous polynomials; `Prop_2_1_volume` has no such hypothesis. The axiom is
therefore stronger than the cited source statement and needs repair before it can support a
source-faithful proof. Recording a citation does not resolve this mismatch.

`Theorem_1_3_of_symbol_volume` is only a direct application of that axiom: its axiom audit
contains `Prop_2_1_volume`. For a fixed positive `κ`, an input `f` satisfying `InBox κ f`,
and a hypothesis supplying volume realizability of the symbols on all positive boxes, it
returns volume realizability of `inducingOperator S f`. It neither proves that symbol
hypothesis nor establishes a box-independent Theorem 1.3, and it says nothing about the
Lorentzian half.

## Missing theory and integration limits

* `symbol` is defined directly by its divided-power expansion. The file proves the
  multinomial expansion `prod_add_pow_eq_sum`, but does **not** prove equality with the
  paper's product-action definition `T((x+u)^κ)`; that requires an appropriate extension
  of the operator to the additional `u`-variables.
* The opt-in [`SymbolOperatorCompatibility.lean`](SymbolOperatorCompatibility.lean) proves
  `IS_eq_symbol_inducingOperator`, linking this namespace-local operator with the operator
  in `MainTheorem_verified`. That compatibility module and `MainTheorem_verified` are not
  imported by the root; importing them opts into the main module's six external axioms.
* [`Theorem22Core_verified.lean`](Theorem22Core_verified.lean) proves the left-covered
  direct-sum/double-weighting core under `LeftCover`, not Theorem 2.2 in full. Empty left
  fibres need separate treatment. The non-root
  [`Theorem22Counterexample_verified.lean`](Theorem22Counterexample_verified.lean) refutes
  an unrestricted graph/base-polytope identification, not Theorem 2.2 itself.
* [`Theorem22SymbolLink_verified.lean`](Theorem22SymbolLink_verified.lean) proves only the
  forward inclusion `inBase_induced_of_mem_symLattice` under `LeftCover`.
* General linear realizability, realizability of the constructed polymatroid, the EGF-volume
  bridge, and deduction of the full main preservation chain are not proved here. No claim
  of source-faithful Theorem 2.2 or Theorem 1.3 follows from the symbol computation alone.

## Build scope

Use the repository-pinned Lean 4.36.0-rc2 and Mathlib `7881f45c` for supported builds.
The validation accompanying this documentation used direct `lean -o` with Lean 4.33.1;
it did not establish a fresh build with the pinned toolchain or `lake build`.
