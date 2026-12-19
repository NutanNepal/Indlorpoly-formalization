# Documentation index

## Start here

- **[Project overview and trust boundaries](../README.md):** current proved components,
  exact axiom locations, root-import boundary, build instructions and remaining work.
- **[Formalization status and remaining plan](../FORMALIZATION_PLAN.md):** paper-to-module
  map, dependency graph, source-fidelity obligations and ordered unfinished milestones.
- **[Paper source](../enq-ilavp.pdf):** v2, 8 pages, 24 August 2026.

The sources contain no `sorry` or `admit` commands. They still contain ten explicit axiom
declarations and opaque Lorentzian/volume/realizability predicates. Neither a successful
build nor “verified” in a filename makes the paper's complete main-theorem chain proved.

## Module notes

- **[Executable §1 matching layer](../IndLorPoly/Computable.README.md):** `Computable`
  definitions, proved enumeration properties and Example 1.4's `#eval` values.
- **[Matching and multi-affine coefficient calculus](../IndLorPoly/Matching_multiaffine.README.md):**
  `Matching_verified`, `Multiaffine_verified`, the shared operator API and current
  compatibility lemmas.
- **[Matroid basis version](../IndLorPoly/MatroidBasis.README.md):** Remark 2.6 counting
  infrastructure, the two remaining axioms and limitations of the uniform-matroid result.
- **[Symbol and EGF development](../IndLorPoly/Symbol_verified.README.md):**
  `Symbol_verified`, `SymbolEGF_verified`, `SymbolSupport_verified`, and the remaining
  realizability/source-fidelity gaps.
- **[Change-of-variables operators (§3)](../IndLorPoly/Sec3_notes.md):** `Tmat_mul` and
  the completed `AS_support_eq_smatching` proof.

Other modules have detailed headers in their Lean source:

| Module(s) | Current scope |
|---|---|
| `Basic_verified` | Abstract matching statistic, `SMatching`, `fSR`, squarefree matching bridge. |
| `MainTheorem_verified` | Genuine `IS`, `maf`, `elementary`, proved `maf_IS_elementary`; six conditional-preservation axioms and the unfinished source-fidelity work. |
| `OperatorCommon`, `OperatorCompatibility`, `SymbolOperatorCompatibility` | Shared factorial/matching fibres and proved bridges between standalone developments. |
| `Polymatroid_verified`, `DirectSum_verified`, `Theorem22Step_verified` | Base-polytope and two-summand polymatroid infrastructure. |
| `HallRado_feasibility`, `HallRado_deltaRank` | Easy Hall–Rado direction, corrected general cited converse and the proved uniform case. |
| `HallRado_counterexample` | Regression proof that omitting `hcover` makes the old Hall–Rado statement false. |
| `Theorem22Core_verified`, `Theorem22SymbolLink_verified` | Arbitrary finite uniform direct sums, left-covered double-weighting equivalence and forward symbol/base link. |
| `Theorem22Counterexample_verified` | Empty-left-fibre obstruction to the unrestricted graph identification; not a disproof of Theorem 2.2. |
| `Sec3_functorial` | Linear forms, matrix composition and squarefree `AS` support. |
| `Cited` | Only the opaque `LinearlyRealizable` placeholder—no closure theorems and no axioms. |

## Reading the status tables

- **Proved:** kernel-checked with no `sorry`/`admit`; inspect `#print axioms` to see any
  remaining project assumptions.
- **Conditional:** deduced from explicitly named axioms, not a proof of the corresponding
  paper theorem.
- **Overstrong/source mismatch:** the current statement omits or changes a source
  hypothesis and must be repaired before use in a faithful proof chain.
- **Missing:** no corresponding formal development exists. Do not infer it from a module
  title or an obsolete planning document.

## Build and validation

Use the normal pinned-toolchain commands and the separately documented direct-Lean
fallback in [`README.md`](../README.md#project-setup). The current VM has Lean 4.33.1,
not the repository's pinned Lean 4.36.0-rc2. The full direct-Lean source build and axiom
checks passed; the pinned `lake build` for these changes was not run in that VM.

Basic static audits:

```bash
rg -n '^\s*(sorry|admit)\b' IndLorPoly.lean IndLorPoly -g '*.lean'
rg -n '^axiom ' IndLorPoly.lean IndLorPoly -g '*.lean'
```

For a mathematical trust check, inspect each theorem's `#print axioms` and compare its
statement with the paper. Do not use comment text, old module counts, or a green build as
a substitute for that audit.
