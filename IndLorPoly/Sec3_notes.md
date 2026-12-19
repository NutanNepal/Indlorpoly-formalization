# §3 change-of-variables operators and support

Source: [`Sec3_functorial.lean`](Sec3_functorial.lean), namespace `IndLorPoly`.
There is no current `Sec3.lean` or `Sec3Examples.lean`. At `bdaa2b8` the actual module is
imported by the [library root](../IndLorPoly.lean), contains no `sorry` command, and
declares no project-specific axiom.

## Proved coefficient calculus

For linear forms over `ℚ`, the module proves:

* `coeff_linForm`, `coeff_linForm_ne`, `coeff_linForm_nonneg`, and
  `coeff_linForm_single_pos`;
* `prod_linForm`, expansion of a product of linear forms as a sum over all choice functions;
* `coeff_prod_linForm`, the resulting coefficient formula;
* `coeff_prod_linForm_ne_zero_iff`, a nonvanishing criterion for products of nonnegative
  linear forms: some choice of a nonzero term from every factor has the prescribed degree.

These results use direct products and choice-function expansions. The obsolete note about
an unresolved `HasAntidiagonal`/`coeff_mul` blocker is not the current proof or status.

## Matrix substitution and functoriality

The source defines `ASmat`, `lin`, and `Tmat`. `Tmat M` is an algebra homomorphism
`MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ`, substituting the rows of `M` for the
`x`-variables.

* `Tmat_X` and `Tmat_C` compute its action on variables and constants.
* `lin_mul` computes substitution into row linear forms.
* **`Tmat_mul`** proves
  `Tmat (M₁ * M₂) = (Tmat M₂).comp (Tmat M₁)`.
* `AS S := Tmat (ASmat S)` specialises this construction to the `0`-`1` incidence matrix.
* `AS_sqfree_monomial` computes its action on `∏ i ∈ A, X i`.

## The support theorem is proved

`exists_choice_iff_exists_weighting` translates choice functions on a finite set `A` into
natural-valued incidence matrices. **`AS_support_eq_smatching`** then proves that the
coefficient of `y^β` in `AS S (∏ i ∈ A, X i)` is nonzero exactly when there is a matrix
`W : Matrix (Fin m) (Fin n) ℕ` such that:

1. positive entries in rows belonging to `A` lie on graph edges;
2. every row in `A` has sum `1`;
3. every row outside `A` is zero; and
4. the column sums are `β`.

This closes the former gap completely; it is not a remaining `sorry` or a proof sketch.
Axiom audits of `Tmat_mul` and `AS_support_eq_smatching` report only `propext`,
`Classical.choice`, and `Quot.sound`.

The theorem is a **square-free-monomial coefficient-nonvanishing equivalence**. It does not
itself declare an equality with the `MvPolynomial.support` of an `I_S` image, nor a formula
for general non-square-free input degrees. Any stronger support-integration statement needs
a separate bridge to a chosen inducing-operator implementation.

## Not formalized here

There are no current declarations `coeffPow`, `symCoeffPow`, `prop32_zero`, `prop32_one`,
or `bh20_powCoeff`. Thus Proposition 3.2, including coefficient powering, endpoint
identities, and preservation along the deformation, is not implemented in this source.
Examples 3.4 and 3.6 are likewise absent. A summary claiming those results are proved is
stale, even if an old source header mentioned them.

## Build scope

Use the repository-pinned Lean 4.36.0-rc2 and Mathlib `7881f45c` for supported builds.
The validation accompanying this documentation used direct `lean -o` with Lean 4.33.1;
it did not establish a fresh build with the pinned toolchain or `lake build`.
