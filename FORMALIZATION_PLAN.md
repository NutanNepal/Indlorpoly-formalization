# Volume assertions of Theorems 1.3 and 1.1

The [Lorentzian proofs](IndLorPoly/Lorentzian.lean) are complete and independent
of volume realizability. The remaining goal for these two theorems is to define
realizable volume polynomials over a fixed field $K$ and prove the corresponding
statements for $I_S$ and $f_{S,r}$.

## Theorem 1.3

[`Theorem_1_3_of_symbol`](IndLorPoly/SymbolOperatorCompatibility.lean) is a
general implication for a polynomial property $P$. To use it for volume
polynomials, instantiate $P$ with realizability over $K$ and prove two inputs.

1. Prove the volume symbol criterion of Proposition 2.1 for a bounded input.
2. Prove that every symbol of $I_S$ is a realizable volume polynomial.
   [Theorem 2.2](IndLorPoly/SymbolBase.lean) gives the exact generating
   function and a linear realization of the underlying polymatroid. The
   Eur–Larson implication and the factor $\kappa!$ still need to be handled.

## Theorem 1.1

Apply volume preservation to the elementary symmetric polynomial $e_r$ and
use [`maf_IS_elementary`](IndLorPoly/MainTheorem_verified.lean). This requires
a realization of $e_r$ for $r\le m$ (including finite fields) and the result
that taking the multi-affine part preserves volume realizability.

The older combined theorem `Theorem_1_1_of_symbol` also takes an implication
from volume realizability to Lorentzianity. That implication would be useful
as a general theorem. Both Lorentzian results already follow directly from
the M-convex support and the bounded symbol theorem.

## Conventions and further work

- [Linear realizability](IndLorPoly/Cited.lean) uses the dimension of sums of
  subspaces. Formalize the duality with the paper's projection definition.
- The symbol is defined by its divided-power expansion. Relate this to the
  action on the product in the auxiliary variables.
- [BlockMatching](IndLorPoly/BlockMatching.lean) proves the direct-sum case
  of the lifting implication. General covered polymatroids in Proposition 2.3
  remain open. The symbol proof no longer depends on that generalization.
- Extend Remark 2.6 beyond the uniform case and formalize Proposition 3.2.
