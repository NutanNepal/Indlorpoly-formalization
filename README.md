# Induced Lorentzian Polynomials — Lean 4 Formalization

A **partial** Lean 4 formalization of *Induced Lorentzian and Volume Polynomials* by
Christopher Eur, Nutan Nepal, and Daniel Qin —
[arXiv:2605.05319v2](https://arxiv.org/abs/2605.05319), with a local copy at
[`enq-ilavp.pdf`](enq-ilavp.pdf).

This document describes source commit `bdaa2b8335a78b5f511724acd85d7fc4865a822c`.
It is a documentation and source-validation status report, not a claim that the paper
has been fully or source-faithfully formalized.

> **Status at `bdaa2b8`.** The 23 modules under `IndLorPoly/` and the root
> `IndLorPoly.lean` contain no `sorry` or `admit` commands. They still contain **10 explicit
> project axioms and 7 opaque predicates**. The direct-sum/double-weighting core and
> several symbol/support identities are proved, but linear realizability, the full
> Theorem 2.2 statement, and the axiom-free main chain remain unfinished. Several
> statements also need a fidelity repair; see [Known statement issues](#known-statement-issues).

“Sorry-free” therefore means only that no proof placeholder command remains. It does
not mean axiom-free, source-faithful, or that importing `IndLorPoly` proves the paper's
main results.

## Scope and main objects

For `S : Fin n → Finset (Fin m)`, the basic development defines:

| Paper object | Lean declarations | Location |
|---|---|---|
| Matchable subsets and `C_T(S)` | `AdmitsSMatching`, `CT`, `smatching_indicator_iff` | [`Basic_verified.lean`](IndLorPoly/Basic_verified.lean) |
| Nonnegative supported weight matrices, `α ↔_S β` | `SMatching`, `SMatching_sum_eq` | [`Basic_verified.lean`](IndLorPoly/Basic_verified.lean) |
| `f_{S,r}` | `fSR` | [`Basic_verified.lean`](IndLorPoly/Basic_verified.lean) |
| Inducing-operator coefficient calculus | `OperatorCommon.vecFact`, `OperatorCommon.matchingBetas`, `IS_monomial_sum`, `coeff_elemSymm_IS` | [`OperatorCommon.lean`](IndLorPoly/OperatorCommon.lean), [`Multiaffine_verified.lean`](IndLorPoly/Multiaffine_verified.lean) |
| Symbol and its matching formula | `Symbol.symbol`, `Symbol.symbolIS`, `Symbol.symbolIS_eq` | [`Symbol_verified.lean`](IndLorPoly/Symbol_verified.lean) |
| Matching lattice points and EGF identities | `Symbol.symLattice`, `Symbol.symbolIS_eq_latticeEGF`, `Symbol.symbolIS_eq_smul_latticeEGF` | [`Symbol_verified.lean`](IndLorPoly/Symbol_verified.lean), [`SymbolEGF_verified.lean`](IndLorPoly/SymbolEGF_verified.lean) |
| Polymatroid ranks and base polytopes | `IsPolymatroid`, `BasePolytope`, `InBase`, `mem_inBase_sumRank` | [`Polymatroid_verified.lean`](IndLorPoly/Polymatroid_verified.lean), [`DirectSum_verified.lean`](IndLorPoly/DirectSum_verified.lean) |
| The left-covered graph/double-weighting core | `Theorem22Core.LeftCover`, `Theorem22Core.smatching_iff_exists_graph_base_ematching` | [`Theorem22Core_verified.lean`](IndLorPoly/Theorem22Core_verified.lean) |
| Change of variables and functoriality | `ASmat`, `Tmat`, `Tmat_mul`, `AS_support_eq_smatching` | [`Sec3_functorial.lean`](IndLorPoly/Sec3_functorial.lean) |

The notation `OperatorCommon.foo` above identifies the defining file, not a Lean
namespace: `vecFact` and `matchingBetas` are in the `IndLorPoly` namespace. Likewise,
the actual fully qualified symbol declarations use `IndLorPoly.Symbol`.

## Setup and build

The checkout pins
[`leanprover/lean4:v4.36.0-rc2`](lean-toolchain) and Mathlib
[`7881f45c7801795a613687790ea0556e6d86f8ea`](lake-manifest.json).
Use [elan](https://github.com/leanprover/elan) so that the repository toolchain is
selected automatically.

```bash
git clone https://github.com/NutanNepal/Indlorpoly-formalization.git
cd Indlorpoly-formalization

# Standard dependency setup for the pinned checkout
lake exe cache get

# Canonical project targets
lake build IndLorPoly
lake build IndLorPoly.Basic_verified
lake build IndLorPoly.Symbol_verified
```

**Build-verification limitation.** These are the standard commands for the pinned
configuration, but a successful pinned `lake build` / `lake env lean` run was **not**
reproduced during the `bdaa2b8` documentation audit. The available verification VM had
Lean 4.33.1 and a different preinstalled Mathlib; repository cached oleans were not a
valid substitute for the pinned toolchain.

For that audit only, all 23 modules and the expanded root compiled independently with
direct `lean -o`, a custom `LEAN_PATH`, and a new output directory. The following
rebuilds the 18 root-reachable modules from the current worktree; the full audit also
compiled the three opt-in MainTheorem/compatibility modules and both counterexamples.

```bash
# Documentation-audit fallback, not verification of the pinned Lake configuration.
out=.scratch/docs-direct-build
rm -rf "$out"
mkdir -p "$out/IndLorPoly"
export LEAN_PATH="$PWD/$out${LEAN_PATH:+:$LEAN_PATH}"
modules=(
  Basic_verified Computable HallRado_feasibility HallRado_deltaRank
  Polymatroid_verified DirectSum_verified Theorem22Step_verified Cited
  Matching_verified OperatorCommon Multiaffine_verified MatroidBasis
  Symbol_verified SymbolEGF_verified SymbolSupport_verified
  Theorem22Core_verified Theorem22SymbolLink_verified Sec3_functorial
)
for module in "${modules[@]}"; do
  lean -o "$out/IndLorPoly/$module.olean" "IndLorPoly/$module.lean"
done
lean -o "$out/IndLorPoly.olean" IndLorPoly.lean
```

This fallback check emitted no errors and no `declaration uses 'sorry'` diagnostics.
It must not be reported as a successful Lean 4.36.0-rc2/Mathlib `7881f45c` build.

## Executable Example 1.4

[`Computable.lean`](IndLorPoly/Computable.lean) contains finite enumerators for the
supported weight matrices in Example 1.4:

```lean
import IndLorPoly.Computable

open IndLorPoly.Computable

#eval (gammaEdges ex14).card
#eval (SMatch ex14 ex14α).card
#eval (smatchBetas ex14 ex14α).card
#eval (SMatch ex14 ex14α).filter (fun w => colSum w = ex14β) |>.card
```

The direct-Lean check printed, in order, `8`, `36`, `17`, and `5`.
The paper displays **two distinct** matchings; it does not claim that there are only
two. The exhaustive count `5` is therefore not a counterexample to Example 1.4.
`Computable.CT` itself is noncomputable; the displayed evaluations concern the finite
matrix enumerators.

## Module map

The root [`IndLorPoly.lean`](IndLorPoly.lean) has **17 direct imports**. Its transitive
closure has 18 project modules because `Multiaffine_verified` imports `OperatorCommon`.
Five modules are deliberately outside that closure. The root still reaches three files
containing four project axiom declarations; it is not an axiom-free target.

| Module | Root status | Current content and trust boundary |
|---|---|---|
| [`Basic_verified`](IndLorPoly/Basic_verified.lean) | direct | Matching definitions, `CT`, `fSR`, and the indicator/matrix bridge; no project axiom is declared here. |
| [`Matching_verified`](IndLorPoly/Matching_verified.lean) | direct | Indicators and matching-finset infrastructure. |
| [`OperatorCommon`](IndLorPoly/OperatorCommon.lean) | transitive | Shared `vecFact` and `matchingBetas`; imported by `Multiaffine_verified` and the opt-in main development. |
| [`Multiaffine_verified`](IndLorPoly/Multiaffine_verified.lean) | direct | `IS_monomial_sum`, `coeff_IS_monomial_ind`, `coeff_elemSymm_IS`, and coefficient/vanishing results. |
| [`MainTheorem_verified`](IndLorPoly/MainTheorem_verified.lean) | **opt-in, not imported** | Proved `maf_IS_elementary`, but `Theorem_1_1` uses six project axioms and opaque predicates. |
| [`OperatorCompatibility`](IndLorPoly/OperatorCompatibility.lean) | **opt-in, not imported** | Identifies the MainTheorem/Multiaffine exponent encodings and operators; imports `MainTheorem_verified`. |
| [`SymbolOperatorCompatibility`](IndLorPoly/SymbolOperatorCompatibility.lean) | **opt-in, not imported** | `IS_eq_symbol_inducingOperator` joins the MainTheorem and Symbol APIs; transitively imports the six-axiom main module. |
| [`Polymatroid_verified`](IndLorPoly/Polymatroid_verified.lean) | direct | Rank functions, induced ranks, base polytopes, and uniform polymatroids. |
| [`DirectSum_verified`](IndLorPoly/DirectSum_verified.lean) | direct | Direct sums and `mem_inBase_sumRank`. |
| [`Theorem22Step_verified`](IndLorPoly/Theorem22Step_verified.lean) | direct | Earlier uniform/direct-sum counting infrastructure; not a full Theorem 2.2 proof. |
| [`HallRado_feasibility`](IndLorPoly/HallRado_feasibility.lean) | direct | Matching feasibility, the proved easy implication, and the cited `mcdiarmid` axiom with its necessary `hcover` hypothesis. |
| [`HallRado_deltaRank`](IndLorPoly/HallRado_deltaRank.lean) | direct | Proved uniform-polymatroid special case `mcdiarmid_deltaRank`; does not prove the general axiom. |
| [`Cited`](IndLorPoly/Cited.lean) | direct | Only the opaque `LinearlyRealizable` placeholder; it declares neither closure theorems nor axioms. |
| [`Symbol_verified`](IndLorPoly/Symbol_verified.lean) | direct | Divided powers, the inducing symbol, matching lattice points, and an EGF identity; also contains the `Prop_2_1_volume` axiom. |
| [`SymbolEGF_verified`](IndLorPoly/SymbolEGF_verified.lean) | direct | Disjoint-fibre and scaled-EGF identities. |
| [`SymbolSupport_verified`](IndLorPoly/SymbolSupport_verified.lean) | direct | Exponent encoding, nonzero-coefficient formula, and `support_symbolIS`. |
| [`Theorem22Core_verified`](IndLorPoly/Theorem22Core_verified.lean) | direct | Direct sums over graph fibres and the double-weighting equivalence under `LeftCover`; not all of Theorem 2.2. |
| [`Theorem22SymbolLink_verified`](IndLorPoly/Theorem22SymbolLink_verified.lean) | direct | Forward inclusion `inBase_induced_of_mem_symLattice`, again under `LeftCover`. |
| [`MatroidBasis`](IndLorPoly/MatroidBasis.lean) | direct | Matroid basis-counting polynomials and a uniform-case consequence of two axiomatized Theorem 1.1 halves. |
| [`Computable`](IndLorPoly/Computable.lean) | direct | Finite graph/weight-matrix enumerators and Example 1.4 evaluations. |
| [`Sec3_functorial`](IndLorPoly/Sec3_functorial.lean) | direct | `ℚ`-matrix change of variables, `Tmat_mul`, and the completed `AS_support_eq_smatching`; not all of §3. |
| [`HallRado_counterexample`](IndLorPoly/HallRado_counterexample.lean) | **standalone, not imported** | Refutes the uncovered McDiarmid implication without using `mcdiarmid`. |
| [`Theorem22Counterexample_verified`](IndLorPoly/Theorem22Counterexample_verified.lean) | **standalone, not imported** | Exhibits the empty-left-fibre failure of the unrestricted graph identification. |

The compatibility layers are excluded intentionally: importing either one would bring
`MainTheorem_verified` and its six unresolved inputs into the root. This is a dependency
boundary, not a claim that those imported axioms have been eliminated.

## What is proved, and with which assumptions

### Proof components audited with only the standard Lean axioms

At `bdaa2b8`, representative `#print axioms` checks for the following declarations
reported only `propext`, `Classical.choice`, and `Quot.sound`:

- `IndLorPoly.smatching_indicator_iff` and `IndLorPoly.coeff_elemSymm_IS`;
- `IndLorPoly.mem_inBase_sumRank`;
- `IndLorPoly.Symbol.symbolIS_eq`,
  `IndLorPoly.Symbol.symbolIS_eq_latticeEGF`,
  `IndLorPoly.Symbol.symbolIS_eq_smul_latticeEGF`, and
  `IndLorPoly.Symbol.support_symbolIS`;
- `IndLorPoly.Theorem22Core.smatching_iff_exists_graph_base_ematching` and
  `IndLorPoly.Theorem22Core.inBase_induced_of_mem_symLattice`;
- `IndLorPoly.HallRado.mcdiarmid_deltaRank`;
- the newly completed `IndLorPoly.maf_IS_elementary` and
  `IndLorPoly.AS_support_eq_smatching`;
- the compatibility results `IndLorPoly.coeff_IS_elementary` and
  `IndLorPoly.IS_eq_symbol_inducingOperator`;
- both standalone counterexample theorems.

This is theorem-specific information. Importing a file that also declares an axiom does
not make every theorem in that file depend on it; conversely, the absence of `sorry`
does not remove an inherited project axiom.

### Exact project-axiom inventory

There are exactly **10 `axiom` declarations** in the 23 modules at this commit:

| File | Fully qualified declaration | Role / consequence |
|---|---|---|
| [`HallRado_feasibility.lean`](IndLorPoly/HallRado_feasibility.lean) | `IndLorPoly.HallRado.mcdiarmid` | Cited Hall–Rado/McDiarmid converse, with `hcover`; `inBase_induced_iff` inherits it. |
| [`Symbol_verified.lean`](IndLorPoly/Symbol_verified.lean) | `IndLorPoly.Symbol.Prop_2_1_volume` | Cited volume-symbol input; its statement is not source-faithful as noted below. |
| [`MatroidBasis.lean`](IndLorPoly/MatroidBasis.lean) | `IndLorPoly.MatroidBasis.theorem_1_1_lorentzian` | Axiomatized Lorentzian half, with `r ≤ m`. |
| [`MatroidBasis.lean`](IndLorPoly/MatroidBasis.lean) | `IndLorPoly.MatroidBasis.theorem_1_1_realizable` | Axiomatized realizable-volume half, with `r ≤ m`. |
| [`MainTheorem_verified.lean`](IndLorPoly/MainTheorem_verified.lean) | `IndLorPoly.maf_lorentzian` | Cited preservation under the multi-affine part. |
| [`MainTheorem_verified.lean`](IndLorPoly/MainTheorem_verified.lean) | `IndLorPoly.maf_realizable` | Cited preservation under the multi-affine part. |
| [`MainTheorem_verified.lean`](IndLorPoly/MainTheorem_verified.lean) | `IndLorPoly.elementary_realizable` | Cited realizability of an elementary symmetric polynomial. |
| [`MainTheorem_verified.lean`](IndLorPoly/MainTheorem_verified.lean) | `IndLorPoly.lorentzian_of_realizable` | Cited realizable-volume-to-Lorentzian implication. |
| [`MainTheorem_verified.lean`](IndLorPoly/MainTheorem_verified.lean) | `IndLorPoly.IS_preserves_lorentzian` | An unresolved Theorem 1.3 input. |
| [`MainTheorem_verified.lean`](IndLorPoly/MainTheorem_verified.lean) | `IndLorPoly.IS_preserves_realizable` | An unresolved Theorem 1.3 input. |

`#print axioms IndLorPoly.Theorem_1_1` reports all six MainTheorem inputs in addition to
standard Lean axioms. `#print axioms IndLorPoly.HallRado.inBase_induced_iff` reports
`mcdiarmid`, and `#print axioms IndLorPoly.MatroidBasis.uniform_case_of_theorem_1_1`
reports the two MatroidBasis inputs.

The seven `opaque` declarations are `IndLorPoly.LinearlyRealizable`,
`IndLorPoly.IsLorentzian`, `IndLorPoly.IsRealizableVolumePolynomial`,
`IndLorPoly.MatroidBasis.IsLorentzian`,
`IndLorPoly.MatroidBasis.IsRealizableVolumePolynomial`,
`IndLorPoly.Symbol.IsLorentzianPoly`, and `IndLorPoly.Symbol.IsVolumePoly`.
They do not formalize the mathematical definitions named in their comments.

## Theorem 2.2: precise current boundary

The proved endpoint in `Theorem22Core_verified` is

```lean
IndLorPoly.Theorem22Core.smatching_iff_exists_graph_base_ematching
```

under the explicit `LeftCover S` hypothesis and `∀ i, α i ≤ κ i`.
`Theorem22SymbolLink_verified` adds a **forward** support-to-base-polytope implication,
`inBase_induced_of_mem_symLattice`.

These results do **not** establish the full Theorem 2.2 package:

1. the general, correctly guarded lattice-point equivalence;
2. treatment or avoidance of empty left fibres;
3. identification of the symbol with the EGF for that completed polymatroid model;
4. a defined notion of linear realizability and a proof over every field; or
5. the passage through EL24 and Proposition 2.1 to a proved Theorem 1.3.

`Theorem22Counterexample_verified.uncovered_left_vertex_counterexample` refutes the
unrestricted **graph identification** used in the construction. It does not refute
Theorem 2.2 itself: another construction may handle empty fibres. The `hcover`
argument in `HallRado.mcdiarmid` is likewise necessary, and
`HallRado_counterexample.uncovered_mcdiarmid_statement_false` refutes only the
uncovered implication.

## Known statement issues

These are unresolved source issues, not merely documentation omissions:

- **Theorem 1.1 hypothesis.** `IndLorPoly.Theorem_1_1` quantifies over every `r : ℕ`
  but has no `r ≤ m` argument. The paper and both MatroidBasis axioms include that
  hypothesis. Whether the degenerate cases can be used for a faithful reformulation
  still requires an explicit statement audit.
- **Proposition 2.1 is not faithfully recorded.**
  `IndLorPoly.Symbol.Prop_2_1_volume` accepts an arbitrary linear map without the
  paper's hypothesis that the operator preserves homogeneous polynomials. As an axiom
  about arbitrary linear maps it is stronger than the cited statement. It also assumes
  `∀ i, 0 < κ i`, while the paper's setup allows nonnegative `κ`.
  There is no `Prop_2_1_lorentzian` declaration, despite historical comments claiming
  that both halves are recorded.
- **Fields and semantics are missing.** The MainTheorem, MatroidBasis, and Symbol
  Lorentzian/volume predicates are opaque and use polynomials over `ℝ`; the paper's
  volume statements range over fields. `IndLorPoly.LinearlyRealizable` is also opaque
  and has no field parameter. These declarations cannot support a claim that the
  paper's any-field statements have been formalized.
- **Parallel Theorem 1.1 APIs remain separate.** MainTheorem uses `fSR` and its own
  opaque predicates; MatroidBasis separately defines its matching count, `ctPoly`, and
  opaque predicates. Compatibility currently identifies the operator APIs, not these
  predicates or all statement formulations.
- **Matroid generalization is not proved.** `uniform_case_of_theorem_1_1` derives only
  the uniform-matroid case from two axiomatized Theorem 1.1 halves. It is not the full
  realizable-matroid statement of Remark 2.6.

Historical source comments should not override the declarations. In particular,
`Cited.lean` provides no linear-realizability closure facts and
`Sec3_functorial.lean` does not currently declare a coefficient-powering
construction or `bh20_powCoeff`. The source headers have been updated to state the
same limitations; the declarations, not old milestone descriptions, remain the source
of truth.

## Remaining work and contribution checks

Priorities are now statement repair and removal of trust boundaries, not filling
`sorry` commands:

1. Reconcile the statements above with the paper before proving around them; in
   particular, do not “repair” `Prop_2_1_volume` by relabelling an overstrong axiom.
2. Define the Lorentzian, realizable-volume, and field-parametrized linear-realizability
   notions, then formalize the cited closure/EGF results needed by the main argument.
3. Complete Theorem 2.2, including empty-fibre analysis and the full symbol/EGF link.
4. Derive Theorem 1.3 and Theorem 1.1 through one compatible API, eliminating rather
   than re-exporting the six MainTheorem axioms; extend this to the intended matroid
   generalization.
5. Complete the missing §3 theory (including Proposition 3.2) before describing §3 as
   formalized in full.

For every change, build with the **pinned** toolchain and audit the specific endpoint:

```lean
#print axioms IndLorPoly.Theorem_1_1
#print axioms IndLorPoly.Theorem22Core.smatching_iff_exists_graph_base_ematching
```

Also check source axioms, proof placeholders, root imports, and documentation links.
A source-level `grep` for `sorry` is insufficient on its own because the word occurs in
comments; compiler diagnostics and `#print axioms` answer different questions.
See [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md) for the current dependency roadmap
and the per-module notes for declaration-level detail. When an older citation or count
elsewhere disagrees with these documents, recheck it against the declarations above.

## References

- Eur–Nepal–Qin, *Induced Lorentzian and Volume Polynomials*, arXiv:2605.05319v2
  ([local PDF](enq-ilavp.pdf)).
- Brändén–Huh [BH20], *Lorentzian polynomials*, especially the symbol,
  multi-affine-part, and realizable-volume implications cited in the source.
- Grund–Huh–Michałek–Süss–Wang [GHM+25], *Linear Operators Preserving Volume
  Polynomials*, [arXiv:2506.22415](https://arxiv.org/abs/2506.22415), as cited by the
  paper for Proposition 2.1 and preservation of realizable volume polynomials.
- Eur–Larson [EL24], *Intersection theory of polymatroids*, Corollary 1.4 and
  Remark 3.21, as cited by the paper for the EGF/volume-polynomial implication.
- McDiarmid [McD75], *Rado's theorem for polymatroids*, Theorem 2.
- Huh [Huh26], Example 3.5, as cited by the paper for elementary symmetric polynomials.
