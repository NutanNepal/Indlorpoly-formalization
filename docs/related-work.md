# Lean results relevant to induced Lorentzian polynomials

Source review on 20 December 2026. The links pin the revisions inspected.
Both upstream projects target Lean 4.36.0. This repository uses 4.36.0-rc2.
The [selected sources](../IndLorPoly/Vendor/README.md) from PaperLib and
TauCeti build locally as part of IndLorPoly. The table also lists related
results that are available upstream.

## Google DeepMind PaperLib

| Declaration with a proof body | How it relates to this repository |
|---|---|
| [`MvPolynomial.isLorentzian_expGenPoly`](../IndLorPoly/Vendor/LorentzianLogConcave.lean) | Used for the integer bases of the symbol and for the squarefree degree-$r$ exponents of the elementary symmetric polynomial. |
| [`MvPolynomial.IsLorentzian.map_of_boundedSymbol`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/MatroidHodge/LorentzianSymbol.lean) | The Lorentzian part of Proposition 2.1 for our degree-preserving case. Requires a Lorentzian symbol of degree $\sum_i \kappa_i$ and a bounded Lorentzian input of degree $d$. The output has degree $d$. |
| [`MvPolynomial.IsLorentzian.upperTrunc`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/MatroidHodge/LorentzianTruncation.lean) | Used with every bound set to one to prove `isLorentzian_maf`. |
| [`Matroid.isLorentzian_basisGenPoly`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/MatroidHodge/LorentzianSupport.lean) | An alternative route for the elementary symmetric polynomial. The general matroid theorem may be useful for Remark 2.6. |
| [`Finset.all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hall/Multiplicity.lean) | Hall with multiple requests at each index. [Our proof](../IndLorPoly/BlockMatching.lean) uses Mathlib's ordinary Hall theorem on labelled requests directly. |
| [`ofSubspaces` and dual subspace results](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Polymatroid/SubspaceRealization.lean) | Compare their rank conventions with `LinearlyRealizable` before importing any results. |

[Checks.lean](../Checks.lean) reports only `propext`, `Classical.choice` and
`Quot.sound` for the three results used above and for the two main Lorentzian
theorems. This audit concerns the copied sources at the pinned revisions.

## Axiom Math

[LogNarayana's symbol module](https://github.com/AxiomMath/LogNarayana/blob/1fe271f9c93ae4f14dff388e46bc66218cdd1ece/LogNarayana/Lorentzian/Symbol/Basic.lean)
records the Brändén–Huh symbol theorem and the normalized M-convex support
result as hypotheses. The [symbol definitions](https://github.com/AxiomMath/LogNarayana/blob/1fe271f9c93ae4f14dff388e46bc66218cdd1ece/LogNarayana/Lorentzian/Symbol/Defs.lean)
and [Hessian definitions](https://github.com/AxiomMath/LogNarayana/blob/1fe271f9c93ae4f14dff388e46bc66218cdd1ece/LogNarayana/Lorentzian/Hessian/Defs.lean) are useful for
comparing conventions. The cited propositions still require proofs.

## Volume polynomials

The search did not locate reusable Lean proofs of the field-dependent volume
symbol criterion, the Eur–Larson generating-function implication or the
realizable-volume-to-Lorentzian implication. Results on mixed volumes of
polygons concern a different realization problem.
