# Formalization status and remaining plan

Source: C. Eur, N. Nepal, D. Qin, *Induced Lorentzian and Volume Polynomials*,
[`enq-ilavp.pdf`](enq-ilavp.pdf), v2, 24 August 2026.

Code baseline: commit `bdaa2b8`. Lean `v4.36.0-rc2`; Mathlib `7881f45c`.
This document supersedes the earlier scaffold/milestone plan. It distinguishes what
Lean actually proves from imported axioms and from statements that still do not match
the paper.

## 1. Current proof map

| Paper component | Current declarations/modules | Status and exact remaining gap |
|---|---|---|
| Matching statistic, graph and `SMatching` (§1, Def. 1.2) | `AdmitsSMatching`, `CT`, `SMatching`, `fSR`, `smatching_indicator_iff` in `Basic_verified`; `smatching_ind_iff` in `Matching_verified` | Proved infrastructure, including both directions of the squarefree bridge. `Computable` is a separate executable development whose direct equivalence with the abstract definitions is not bridged. |
| Inducing operator and multi-affine reduction | `IS`, `ISm`, `maf`, `elementary`, `maf_IS_elementary` in `MainTheorem_verified`; `coeff_elemSymm_IS` in `Multiaffine_verified`; bridges in `OperatorCompatibility` and `SymbolOperatorCompatibility` | The polynomial identity `maf (IS S (elementary m r)) = fSR S r` is proved without cited axioms. The later preservation implications are still axiomatized. |
| Polymatroids and base polytopes (§1) | `Polymatroid_verified`, `DirectSum_verified`, `Theorem22Step_verified` | Basic induced-rank, uniform-rank and two-summand lattice/counting results are proved. Arbitrary finite direct sums of uniforms are separately handled by `Theorem22Core_verified`. |
| Symbol computation (§2) | `symbol`, `symbolIS_eq`, `symbolIS_eq_latticeEGF` in `Symbol_verified`; `symbolIS_eq_scaled_latticeEGF` and `support_symbolIS` in `SymbolEGF_verified`/`SymbolSupport_verified` | Expanded-symbol and single-set EGF/support identities are proved. This is not yet the polymatroid realization demanded by Theorem 2.2. |
| Hall–Rado (Prop. 2.3) | `inBase_induced_of_admits` and corrected `mcdiarmid` in `HallRado_feasibility`; `mcdiarmid_deltaRank` in `HallRado_deltaRank` | Easy direction proved and uniform case proved. General converse remains a cited axiom with `hcover`. `HallRado_counterexample` proves the former unguarded statement false. |
| Theorem 2.2 graph construction | `Theorem22Core_verified`, `Theorem22SymbolLink_verified`, `Theorem22Counterexample_verified` | Arbitrary finite direct sum, incidence cover, both double-weighting directions and forward symbol/base inclusion proved under `LeftCover S`. Full lattice equivalence, uncovered fibres and linear realizability remain open. |
| Proposition 2.1 | `Prop_2_1_volume` in `Symbol_verified` | Cited axiom only. Its statement omits the paper's homogeneous-preservation hypothesis; it is stronger than its citation. The Lorentzian-side axiom is absent. |
| Theorem 1.3 | `IS_preserves_lorentzian`, `IS_preserves_realizable`; conditional `Theorem_1_3_of_symbol_volume` | The two global preservation statements are axioms. The latter is a conditional volume-side wrapper on a positive `κ`-box, not a proof of Theorem 1.3. |
| Theorem 1.1 | `Theorem_1_1` in `MainTheorem_verified`; separate `uniform_case_of_theorem_1_1` in `MatroidBasis` | Conditional assembly from six axioms in the first case and two axioms in the second. The paper theorem is not formally proved. `MainTheorem_verified.Theorem_1_1` also omits `r ≤ m`. |
| Example 3.1 and matrix composition | `Tmat_mul`, `AS_support_eq_smatching`, `coeff_prod_linForm_ne_zero_iff` in `Sec3_functorial` | Change-of-variables functoriality and the stated squarefree support theorem proved. General-monomial/property `(∗)` assembly is not supplied. |
| Proposition 3.2, Remark 2.4, Examples 2.5/3.4/3.6 | — | Not formalized. |
| Remark 2.6 | `MatroidBasis` counting definitions and uniform-matroid comparison | Combinatorial infrastructure exists; general Lorentzian/volume assertions are not proved. Field-dependent realizability is not represented. |

No actual `sorry` or `admit` commands remain. This is separate from the ten remaining
`axiom` declarations and the opaque predicates.

## 2. Actual module organization

### Root and import boundary

`IndLorPoly.lean` has 17 direct imports and 18 project modules in its transitive closure.
It includes all principal combinatorial, algebraic, symbol/EGF and left-covered
Theorem 2.2 components. It deliberately excludes:

- `MainTheorem_verified`, `OperatorCompatibility`, and
  `SymbolOperatorCompatibility`, whose shared environment also contains the six
  MainTheorem axioms;
- `HallRado_counterexample` and `Theorem22Counterexample_verified`, standalone
  regression/counterexample modules.

Of the ten explicit axioms in the source tree, four occur in the root's import closure:
`mcdiarmid`, `Prop_2_1_volume`, `theorem_1_1_lorentzian`, and
`theorem_1_1_realizable`. The six MainTheorem axioms are opt-in, not silently imported
by `IndLorPoly`.

### Main dependency branches

```text
Basic_verified ─→ Matching_verified ─→ Multiaffine_verified
OperatorCommon ─→ Multiaffine_verified / MainTheorem_verified
Basic_verified + OperatorCommon ─→ MainTheorem_verified

Multiaffine_verified + MainTheorem_verified ─→ OperatorCompatibility
Symbol_verified + OperatorCompatibility ─→ SymbolOperatorCompatibility
Symbol_verified ─→ SymbolEGF_verified ─→ SymbolSupport_verified

Basic_verified + HallRado_feasibility ─→ Theorem22Core_verified
Theorem22Core_verified + Symbol_verified ─→ Theorem22SymbolLink_verified
Theorem22Core_verified ─→ Theorem22Counterexample_verified

Polymatroid_verified ─→ DirectSum_verified ─→ Theorem22Step_verified
Polymatroid_verified + DirectSum_verified ─→ Cited

HallRado_feasibility ─→ HallRado_deltaRank
HallRado_feasibility ─→ HallRado_counterexample
```

`OperatorCommon` unifies the duplicate `vecFact` and `matchingBetas` needed by
Multiaffine and MainTheorem. The previous Multiaffine raw-sum `IS_monomial` was renamed
`IS_monomial_sum` to avoid collision with MainTheorem's theorem `IS_monomial`.
Compatibility theorems identify the three developments instead of assuming their
identities.

## 3. Trust and source-fidelity obligations

1. **General Hall–Rado needs `hcover`.** Without a cover the literal old axiom was false.
   The paper's intended graph application does supply the incident-edge cover.
2. **The printed Theorem 2.2 graph identification has an uncovered-left-vertex issue.**
   `LeftCover S` is a sufficient explicit condition used by the formal core. The
   counterexample limits that particular identification; it does not refute Theorem 2.2.
3. **The MainTheorem `Theorem_1_1` statement omits `r ≤ m`.** It must not silently be
   quoted as exactly the printed Theorem 1.1.
4. **Proposition 2.1's volume axiom omits the homogeneous-preservation assumption.**
   Repair the statement before using it in a source-faithful main chain.
5. **Field generality is not encoded.** Opaque Lorentzian/volume/realizability predicates
   are real-only or lack a field parameter, whereas the paper makes claims over fields.
6. **Opaque predicates are not definitions or unifications.** MainTheorem, Symbol,
   MatroidBasis and Cited have separate opaque interfaces. `LinearlyRealizable` in
   `Cited.lean` has no associated closure theorems or axioms.
7. **The product-form symbol interface is incomplete.** The expansion is proved, but the
   full operator extension acting trivially on `u` and the corresponding product-form
   equality are not supplied.

A successful build proves elaboration/kernel checking only. A named theorem can still
be stronger than the mathematical source or depend on cited axioms.

## 4. Remaining work, in dependency order

### R1. Correct the public statements first

- Add the `r ≤ m` hypothesis to the MainTheorem assembly and propagate it to consumers.
- Restore a precise homogeneous-preservation hypothesis for Proposition 2.1 and prove
  that the inducing operator satisfies it.
- Decide whether to implement volume/realizability over an explicit field parameter or
  narrow the public documentation and claims. Do not widen opaque axioms to arbitrary
  fields merely to agree superficially with the paper.
- Reconcile or explicitly bridge the duplicate opaque predicates.
- Preserve `hcover` in the general Hall–Rado statement.

After this pass, re-run a declaration-by-declaration comparison with the PDF, including
quantifier order, positivity/box assumptions and coefficient normalization.

### R2. Complete the Theorem 2.2 lattice-point equivalence

Under `LeftCover S`, the needed ingredients now exist:

1. `smatching_iff_exists_graph_base_ematching` gives the double-weighting equivalence.
2. `incident_cover` supplies the cover required by corrected Hall–Rado.
3. `inBase_induced_iff` supplies the missing reverse implication, but remains dependent
   on the cited general `mcdiarmid` axiom.
4. `inBase_induced_of_mem_symLattice` already proves the forward inclusion for symbol
   lattice points.

Assemble these into the reverse inclusion and the full `symLattice`/induced-base
identification under explicit hypotheses. Separately handle empty left fibres: either
prove the needed degenerate cases directly or modify the construction with a source-
faithful justification, not just an added assumption to the final theorem.

Then combine the identification with `symbolIS_eq_scaled_latticeEGF` and
`support_symbolIS`, respecting the `Sum.elim`/`pairExponent` variable packaging and the
`vecFact κ` scalar.

### R3. Formalize linear realizability and the EGF consequence

The present `LinearlyRealizable` opaque predicate is only a placeholder. Required work:

- define linear realizability over a field by subspaces and projection images, including
  finite-dimensional/rank bookkeeping and degenerate fibres;
- prove uniform polymatroids and their direct sums realizable by diagonal embeddings;
- prove preservation under the induced incident construction;
- connect the lattice EGF to realizable volume polynomials via [EL24, Cor. 1.4 &
  Remark 3.21], either as an explicitly trusted input or a formal development.

This is not complete until the resulting statement includes the field and scaling
conventions actually used by the symbol interface.

### R4. Replace the main-theorem axioms

- Derive symbol realizability/Lorentzianity from R2–R3.
- Use corrected Proposition 2.1 inputs to replace both `IS_preserves_*` axioms.
- Only then reassemble the source-faithful Theorem 1.1 from `maf_IS_elementary`,
  elementary-symmetric realizability and multi-affine preservation.
- Decide which genuinely external Schubert/intersection-theory results remain cited
  axioms and keep them distinct from proved combinatorial cores.
- Either prove the general Hall–Rado converse or leave it as an explicitly cited input;
  do not describe its corollaries as axiom-free.

### R5. Extend secondary results and examples

- Generalize the squarefree `AS` support computation as needed for the full property
  `(∗)` claim.
- Formalize Proposition 3.2's coefficient-powering construction with a precise
  [BH20, Proposition 3.25] interface.
- Add the restricted matching variant, general Remark 2.6, and the remaining examples.
- Bridge the executable `Computable` layer to the abstract definitions; optionally
  strengthen Example 1.4 evaluations to kernel `decide` proofs.

## 5. Verification gates

For each landed result:

1. Compile the changed module and all downstream consumers.
2. Rebuild the root after import changes. In an environment with the pinned toolchain,
   run `lake build`; record the toolchain used.
3. Do not rely on a historical green root build as evidence for new changes.
4. Check `#print axioms` for each claimed main declaration. Distinguish standard logical
   axioms from the ten project axioms and any later additions.
5. Check that no `sorry` or `admit` commands were introduced:

   ```bash
   rg -n '^\s*(sorry|admit)\b' IndLorPoly.lean IndLorPoly -g '*.lean'
   rg -n '^axiom ' IndLorPoly.lean IndLorPoly -g '*.lean'
   ```

6. Recheck statement fidelity independently from compilation.
7. Test uncovered/empty fibres and other degenerate cases, not only positive examples.
8. Check documentation links and names against the declarations that actually exist.

The latest full verification used direct Lean 4.33.1 commands against `/opt/mathlib`
because the pinned 4.36.0-rc2 executable was unavailable in the VM. All 23 submodules,
the root and the axiom audits passed. This is not a claim that the pinned `lake build`
was run for those changes.

## 6. Design decisions to re-evaluate deliberately

The current implementation uses `Fin m`/`Fin n`, `Finset` for incidence, a subtype of
graph edges, `MvPolynomial`, and divided-power normalization. Those choices are working
and need not be changed incidentally. The following remain substantive maintainer
choices, not completed decisions implied by compilation:

- genuine Lorentzian/volume definitions versus a documented external-library interface;
- arbitrary-field support versus an explicitly real-only development;
- proving general Hall–Rado versus retaining a corrected cited axiom;
- unifying all duplicated polymatroid/statistic definitions versus maintaining explicit
  compatibility bridges;
- the source-faithful treatment of empty left fibres in Theorem 2.2;
- whether/when to change the pinned build environment (separate from proof work).
