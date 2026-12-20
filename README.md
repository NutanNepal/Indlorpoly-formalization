# Induced Lorentzian and volume polynomials

A Lean 4 formalization of results from [Eur, Nepal and Qin](https://arxiv.org/abs/2605.05319v2)
([local PDF](enq-ilavp.pdf)).

**Lean proves the Lorentzian parts of Theorems 1.3 and 1.1.** For every
set system $S$, the inducing operator $I_S$ takes degree-$d$ Lorentzian
polynomials to degree-$d$ Lorentzian polynomials. In particular, the matching
polynomial $f_{S,r}$ is Lorentzian. The [volume assertions](FORMALIZATION_PLAN.md)
of both theorems remain to be formalized.

## What Lean proves

| Paper | Result in Lean | Where to start |
|---|---|---|
| Theorem 1.3 | $f$ Lorentzian of degree $d$ implies $I_S(f)$ Lorentzian of degree $d$. | [`Theorem_1_3_lorentzian`](IndLorPoly/Lorentzian.lean) |
| Theorem 1.1 | $f_{S,r}$ is Lorentzian of degree $r$, including the zero case. | [`Theorem_1_1_lorentzian`](IndLorPoly/Lorentzian.lean) |
| §1 | The multi-affine part of $I_S(e_r)$ is exactly $f_{S,r}$. | [`maf_IS_elementary`](IndLorPoly/MainTheorem_verified.lean) |
| §2 | The operator preserves degree. Its symbol has an explicit matching expansion. | [`inducingOperator_isHomogeneous` and `symbolIS_eq`](IndLorPoly/Symbol_verified.lean) |
| Theorem 2.2 | For every $S$ and $\kappa$, the symbol is $\kappa!$ times the divided-power generating function of the integer bases of a polymatroid realizable over any field. | [`Symbol.theorem_2_2`](IndLorPoly/SymbolBase.lean) |
| Remark 2.6 | The matroid polynomial is multi-affine and agrees with $f_{S,r}$ for the uniform matroid. | [`fMatroid_eq_ctPoly`](IndLorPoly/MatroidBasis.lean) |
| §3 | Matrix substitutions compose, and square-free input monomials have the predicted matching support. | [`Tmat_mul` and `AS_support_eq_smatching`](IndLorPoly/Sec3_functorial.lean) |

## How the symbol proof works

Give input $i$ a block of $\kappa_i$ labelled coordinates. The variable $y_j$
can use blocks indexed by $S_j$. The auxiliary variable $u_i$ can use just
block $i$. The rank of a set of variables counts the coordinates they can use
collectively. The corresponding coordinate subspaces work over every field.

For example, if $S_1=\{1\}$ and $\kappa=(2,1)$, input 2 is isolated.
Its one coordinate must go to $u_2$. The other two can be split between
$y_1$ and $u_1$, giving $(y_1+u_1)^2u_2$. The extra variable is why the
construction still works for isolated inputs.

[BlockMatching](IndLorPoly/BlockMatching.lean) applies Mathlib's Hall theorem
to one request per unit of demand. [SymbolBase](IndLorPoly/SymbolBase.lean)
turns the assignment into a matching and proves the converse. See the
[symbol notes](IndLorPoly/Symbol_verified.README.md) for conventions.

## From the symbol to Lorentzianity

[Integer basis exchange](IndLorPoly/BaseExchange.lean) makes the symbol's
support $B$ M-convex. The [generating polynomial](IndLorPoly/LorentzianEGF.lean)

$$
\operatorname{sym}_{I_S,\kappa}(z)
= \kappa!\sum_{a\in B}\frac{z^a}{a!}
$$

is therefore Lorentzian of degree $\sum_i\kappa_i$. For any input $f$,
choose $\kappa$ bounding its exponents. The [bounded symbol theorem](IndLorPoly/Vendor/LorentzianSymbol.lean)
then gives Theorem 1.3. Apply it to $e_r$ and discard monomials with an
exponent greater than one. This truncation preserves Lorentzianity and
gives $f_{S,r}$ by the matching formula.

The [Lean definition](IndLorPoly/Vendor/LorentzianSupport.lean) requires
homogeneity, nonnegative coefficients, M-convex support and at most one
positive eigenvalue for the Hessian of each quadratic partial derivative
of order $d-2$ when $d\ge 2$. The [vendored proofs](IndLorPoly/Vendor/README.md)
come from PaperLib and TauCeti.

## Checking the statements

`#check` shows the hypotheses. For Theorem 1.3 the sole mathematical
hypothesis is Lorentzianity of $f$. Theorem 1.1 takes only $S$ and $r$.
`#print axioms` reports only Lean's standard `propext`, `Classical.choice`
and `Quot.sound` for both proofs.

```lean
import IndLorPoly
#check IndLorPoly.Theorem_1_3_lorentzian
#check IndLorPoly.Theorem_1_1_lorentzian
#print axioms IndLorPoly.Theorem_1_3_lorentzian
#print axioms IndLorPoly.Theorem_1_1_lorentzian
```

## Setup and build

Use [elan](https://github.com/leanprover/elan) with the checked-in
[Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json).

```bash
lake exe cache get
lake build
lake build IndLorPoly.HallRado_counterexample IndLorPoly.Theorem22Counterexample_verified
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) checks Example 1.4, the empty matching, an isolated
input and theorem dependencies. See the [module guide](docs/README.md) and
[external Lean results](docs/related-work.md).
