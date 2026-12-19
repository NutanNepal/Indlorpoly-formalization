/-
Copyright: formalization of §1–2 of Eur–Nepal–Qin, "Induced Lorentzian and
Volume Polynomials" (arXiv 2605.05319v2).

# Cited external facts about linear realizability

Paper p. 4: a polymatroid `P` on `[m]` is *linearly realizable* over a field `k`
if there are `k`-vector spaces `V_1, …, V_m` and a subspace
`L ⊆ V_{[m]} = ⨁_{i∈[m]} V_i` such that

  `rk_P(A) = dim(image of L under the projection π_A : V_{[m]} → V_A)`
  for all `A ⊆ [m]`, where `V_A := ⨁_{j∈A} V_j`.

The repository currently records only this mathematical interface as an opaque
predicate.  It does **not** define linear realizability by vector spaces, parameterize
it by a field, or prove the uniform, induced and direct-sum closure facts used in the
paper's proof of Theorem 2.2.  Earlier unused axioms for those facts were removed;
they are not silently restored here.  Consequently this module is a placeholder for
the realizability layer, not a formalization of it.
-/
import IndLorPoly.Polymatroid_verified
import IndLorPoly.DirectSum_verified

open Finset
open scoped BigOperators

namespace IndLorPoly

/-- Linearly realizability of a polymatroid over a field `k` (paper p. 4).
Declared `opaque`: we never unfold it, only use the cited facts below. -/
opaque LinearlyRealizable : ∀ {E : Type*} [Fintype E] [DecidableEq E], (Finset E → ℕ) → Prop

end IndLorPoly
