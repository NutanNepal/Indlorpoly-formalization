# Sources for the Lorentzian proofs

This directory contains selected Lean proofs under the [Apache 2.0 license](LICENSE).
The files build locally with the repository's pinned Lean 4.36.0-rc2 and Mathlib.
Neither full upstream project is required to build IndLorPoly.

## Google DeepMind PaperLib

The seven files named `Lorentzian*.lean` adapt the corresponding files in
[formal-papers, revision 6fbdced1](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/MatroidHodge).
They supply the definitions of M-convexity and Lorentzianity, the exponential
generating polynomial theorem, upper truncation, products, polarization and
the bounded symbol theorem.

[Continuity.lean](Continuity.lean) collects the signature and reverse
Cauchy–Schwarz arguments from `KahlerTensor.lean` and `KahlerPackage.lean`
in that directory, together with the directional derivative lemmas from
[Discriminant.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/MvPolynomial/FischerInner/Discriminant.lean).
Here the directional derivative is defined directly as a sum of partials.

Local edits narrow the imports and sections to the proofs used here, adapt
name resolution and simplification to the pinned Mathlib, and omit unrelated
results such as coefficientwise closedness. In particular, the local
`LorentzianLogConcave.lean` contains the exponential generating polynomial
argument. It does not import the full theory of log-concavity.

## Tau Ceti

The nine files in [TauCeti/LinearAlgebra](TauCeti/LinearAlgebra) come from
[TauCetiProject/TauCeti, revision d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra).
They provide quadratic form and matrix signature results. Local imports
point to the copies in this directory. The original copyright and author
headers are retained.

## Verification

Run the [build and checks](../../README.md#setup-and-build) after changing
these sources. [Checks.lean](../../Checks.lean) prints the axiom dependencies
of the generating polynomial, upper truncation and bounded symbol results,
as well as both main Lorentzian theorems.
