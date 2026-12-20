# Guide to the Lean sources

[Project overview](../README.md) · [Open proof obligations](../FORMALIZATION_PLAN.md) · [Related Lean projects](related-work.md)

| Question | Start here |
|---|---|
| Where are Theorems 1.3 and 1.1 proved for Lorentzian polynomials? | [Operator preservation and the matching polynomial](../IndLorPoly/Lorentzian.lean) |
| Why is the symbol Lorentzian? | [Exchange for integer bases](../IndLorPoly/BaseExchange.lean) and [exponential generating polynomials](../IndLorPoly/LorentzianEGF.lean) |
| What does a matching count? | [Definitions](../IndLorPoly/Basic_verified.lean) and [Example 1.4](../IndLorPoly/Computable.README.md) |
| Why does the coefficient equal the number of matchable sets? | [Square-free matching and the multi-affine identity](../IndLorPoly/Matching_multiaffine.README.md) |
| How is the symbol computed? | [Symbol and base polytope](../IndLorPoly/Symbol_verified.README.md) |
| Where is Hall's theorem used? | [Block matching](../IndLorPoly/BlockMatching.lean) |
| What changes for matroids? | [Basis counts](../IndLorPoly/MatroidBasis.README.md) |
| How do substitutions compose? | [Section 3](../IndLorPoly/Sec3_notes.md) |

## Two constructions in Section 2

[SymbolBase](../IndLorPoly/SymbolBase.lean) works for all set systems.
[Theorem22Core](../IndLorPoly/Theorem22Core_verified.lean) follows the paper's
edge construction more closely. Its [lattice equivalence](../IndLorPoly/Theorem22SymbolLink_verified.lean)
needs every input to have a neighbor.

The [isolated-input example](../IndLorPoly/Theorem22Counterexample_verified.lean)
explains the edge construction's restriction. The [uncovered-family example](../IndLorPoly/HallRado_counterexample.lean)
explains a different restriction in the general lifting statement. Both examples
are checked separately from the library root.
