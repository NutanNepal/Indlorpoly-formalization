# Induced Lorentzian and volume polynomials

A Lean 4 formalization of results from [Eur, Nepal and Qin](https://arxiv.org/abs/2605.05319v2)
([local PDF](enq-ilavp.pdf)).

**Lean proves the matching formula and a realizable base-polytope description
of the symbol.** The Lorentzian and volume conclusions of Theorems 1.1 and 1.3
are still open in this repository.

## What Lean proves

| Paper | Result in Lean | Where to start |
|---|---|---|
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

## Why the main theorems are conditional

[`Theorem_1_1_of_symbol`](IndLorPoly/SymbolOperatorCompatibility.lean) takes
two predicates `L` and `V` and five mathematical hypotheses. Its conclusion is
`L (Fin n) (fSR S r) ∧ V (Fin n) (fSR S r)`. Lean verifies that implication.
We still need to define the intended properties and provide proofs of the
hypotheses. [The proof plan](FORMALIZATION_PLAN.md) lists each one.

There are no project `axiom` or `opaque` declarations or proof holes.
`#print axioms` lists dependencies of a proof. To see what the caller must
supply, inspect the theorem type as well.

```lean
import IndLorPoly
#check IndLorPoly.Symbol.theorem_2_2
#check IndLorPoly.Theorem_1_1_of_symbol
#print axioms IndLorPoly.Theorem_1_1_of_symbol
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
