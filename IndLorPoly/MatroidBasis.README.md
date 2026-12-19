# Matroid-basis matching polynomials

Source: [`MatroidBasis.lean`](MatroidBasis.lean), namespace `IndLorPoly.MatroidBasis`.
The module is already integrated into the [library root](../IndLorPoly.lean) at `bdaa2b8`;
it is not a file awaiting a drop-in installation. It imports selected Mathlib matroid and
multivariate-polynomial modules and no other `IndLorPoly` source file.

## Proved combinatorics and polynomial bookkeeping

The file introduces its own finite-set and matching API, independent of `Basic_verified`:

| Declarations | Content |
|---|---|
| `basesFinset`, `mem_basesFinset`, `basesFinset_nonempty` | Finite enumeration of matroid bases. |
| `baseCard`, `card_eq_baseCard`, `baseCard_le` | Common basis cardinality and its bound by the ground-set size. |
| `AdmitsSMatching`, `AdmitsSMatching.card_eq` | A bijection `T ≃ B` respecting `S`, and its cardinality consequence. |
| `ct`, `ctMatroid`, `ctMatroid_le_ct` | Counts over arbitrary finite sets and over matroid bases. |
| `card_eq_baseCard_of_ctMatroid_ne_zero`, `ctMatroid_eq_zero_of_card_ne_baseCard` | Vanishing away from the matroid rank. |
| `squarefreeMon`, `ctPoly`, `fMatroid` | Square-free monomials and the two coefficient-assembled polynomials. |
| `fMatroid_eq_zero_of_ne_baseCard`, `fMatroid_eq_zero_of_lt` | Wrong-degree vanishing, including `m < r`. |
| `ctMatroid_eq_ct`, `fMatroid_eq_ctPoly` | Equality with the unrestricted count in the explicitly assumed uniform-basis case. |
| `IsMultiaffine`, `degreeOf_squarefreeMon_le_one`, `coeff_squarefreeMon_eq_zero`, `isMultiaffine_ctPoly`, `isMultiaffine_fMatroid` | Multi-affinity of both polynomials. |
| `ct_eq_zero_of_lt`, `ctPoly_eq_zero_of_lt` | Vanishing above the ground-set size. |
| `fMatroid_eq_sum_univ` | Removal of the redundant cardinality filter at `r = baseCard M`. |
| `ctMatroid_le_ct_real`, `ctMatroid_mono` | Count domination and monotonicity under inclusion of basis families. |
| `basesFinset_loopyOn`, `baseCard_loopyOn`, `ctMatroid_loopyOn_empty`, `ctMatroid_loopyOn_ne_empty`, `fMatroid_loopyOn_zero` | The rank-zero `loopyOn` computation. |

These proof bodies contain no `sorry` commands. Audits of representative results such as
`isMultiaffine_fMatroid`, `fMatroid_eq_sum_univ`, and `fMatroid_loopyOn_zero` report only
`propext`, `Classical.choice`, and `Quot.sound`.

## Exactly two cited axioms—and no general Remark 2.6 proof

The module declares two opaque, real-coefficient predicates:

* `IsLorentzian`;
* `IsRealizableVolumePolynomial`.

It then declares **exactly two** project-specific axioms:

1. `theorem_1_1_lorentzian`, for `ctPoly S r`, with hypothesis `hr : r ≤ m`;
2. `theorem_1_1_realizable`, for the same polynomial and hypothesis.

There are no declarations named `remark_2_6_lorentzian` or `remark_2_6_realizable`.
The earlier four-axiom description is therefore false for the current source.

`uniform_case_of_theorem_1_1` combines `fMatroid_eq_ctPoly` with the two cited Theorem 1.1
axioms. Its axiom audit contains exactly those two additional axioms in addition to the
standard three. It is a **uniform-matroid consequence of axioms**, not a proof of general
Remark 2.6 and not independent evidence for Theorem 1.1.

No general theorem says that `fMatroid M S (baseCard M)` is Lorentzian or a realizable
volume polynomial. The opaque predicates are not mathematical definitions and are
specialised to `ℝ`, not parameterised by the fields occurring in the paper. General matroid
Lorentzianity, characteristic-sensitive realizability, and the `r`-restricted variant all
remain unfinished.

## Namespace and bridge limitations

`AdmitsSMatching`, `ct`, and `ctPoly` in this namespace are distinct from the matching and
counting API in `Basic_verified`; in particular, `ct` is not `IndLorPoly.CT` and `ctPoly` is
not `IndLorPoly.fSR`. The file proves no bridge between those implementations. Its local
`fMatroid_eq_ctPoly` should therefore not be quoted as an unconditional equality with
`Basic_verified.fSR` or as a formalisation of all of Remark 2.6.

## Build scope

Use the repository-pinned Lean 4.36.0-rc2 and Mathlib `7881f45c` for supported builds.
The validation accompanying this documentation used direct `lean -o` with Lean 4.33.1;
it did not establish a fresh build with the pinned toolchain or `lake build`.
