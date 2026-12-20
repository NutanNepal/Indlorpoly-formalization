# Matroid-basis matching polynomials

Source: [`MatroidBasis.lean`](MatroidBasis.lean), namespace `IndLorPoly.MatroidBasis`.
The module uses the matching relation and `CT` from `Basic_verified`.
`ctPoly` abbreviates `fSR`. The uniform case transports any supplied pair
of polynomial properties across `fMatroid_eq_ctPoly`. The general matroid
version of Remark 2.6 remains open.

| Declarations | Content |
|---|---|
| `basesFinset`, `mem_basesFinset`, `basesFinset_nonempty` | Finite enumeration of matroid bases. |
| `baseCard`, `card_eq_baseCard`, `baseCard_le` | Common basis cardinality and its bound by the ground-set size. |
| `AdmitsSMatching`, `AdmitsSMatching.card_eq` | A bijection `T ≃ B` respecting `S`, and its cardinality consequence. |
| `CT`, `ctMatroid`, `ctMatroid_le_ct` | Counts over arbitrary finite sets and over matroid bases. |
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
