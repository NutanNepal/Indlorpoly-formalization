# From the symbol formula to Theorems 1.3 and 1.1

[Theorem 2.2](IndLorPoly/SymbolBase.lean) supplies a concrete rank, its linear
realization and the exact generating function. The next step is to show that
this generating function has the polynomial property required by the symbol criterion.

## The five inputs to `Theorem_1_1_of_symbol`

The [combined theorem](IndLorPoly/SymbolOperatorCompatibility.lean) takes
`r ≤ m`. The intended meanings of `V` and `L` are realizable volume over a
fixed field and Lorentzianity. Both still need concrete Lean definitions here.

| Argument | Mathematical obligation | Current position |
|---|---|---|
| `criterion` | A volume symbol implies preservation on the corresponding degree box. | Need the volume half of Proposition 2.1, citing GHM+25. |
| `hsym` | Every symbol of the inducing operator has property `V`. | Apply the Eur–Larson result to the rank in Theorem 2.2 and handle the factorial scalar. |
| `elementary_realizable` | The elementary symmetric polynomial has property `V`. | Need a realization, including the field-extension argument for finite fields. |
| `maf_realizable` | Taking the multi-affine part preserves `V`. | Need the volume result of GHM+25. |
| `lorentzian_of_realizable` | Every polynomial with property `V` has property `L`. | Need the Brändén–Huh implication. |

The first two give preservation of `V` via `Theorem_1_3_of_symbol`. The last
three and `maf_IS_elementary` give Theorem 1.1. Proving preservation of `L`
for arbitrary Lorentzian input in Theorem 1.3 requires its own symbol criterion.

## A separate route to the Lorentzian conclusions

1. Test the [PaperLib declarations](docs/related-work.md) in a compatible
   checkout. Audit their transitive dependencies with `#print axioms`.
2. Use a degree-indexed predicate. Identify `InBox` with `HasDegBound`,
   `symbol` with `boundedSymbol`, and `maf` with upper truncation at one.
3. Prove Lorentzianity of the normalized generating function of our bases.
   This is the remaining symbol input even with the operator theorem available.
4. Apply the bounded symbol theorem. Use the uniform matroid basis polynomial
   for the elementary symmetric input and truncate the output.

## Conventions and further work

- [Linear realizability](IndLorPoly/Cited.lean) uses the dimension of sums of
  subspaces. Formalize the duality with the paper's projection definition.
- The symbol is defined by its divided-power expansion. Relate this to the
  action on the product in the auxiliary variables.
- [BlockMatching](IndLorPoly/BlockMatching.lean) proves the direct-sum case
  of the lifting implication. General covered polymatroids in Proposition 2.3
  remain open. The symbol proof no longer depends on that generalization.
- Extend Remark 2.6 beyond the uniform case and formalize Proposition 3.2.
