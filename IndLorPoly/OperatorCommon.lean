module

/-
Shared elementary operator API for the standalone verified modules.

Only the two definitions which were previously declared independently in
`MainTheorem_verified` and `Multiaffine_verified` live here. No operator or
polynomial statement is changed by this module.
-/
public import IndLorPoly.Basic_verified

@[expose] public section

open MvPolynomial Finsupp

namespace IndLorPoly

variable {m n : ℕ}

/-- `α! = ∏ i, (α i)!` for a multidegree `α` (§1, Notation). -/
noncomputable def vecFact {k : ℕ} (α : Fin k → ℕ) : ℝ :=
  ∏ i, (Nat.factorial (α i) : ℝ)

/-- All `β` with `α ↔_S β`. Finiteness follows from `SMatching_sum_eq`. -/
noncomputable def matchingBetas (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) :
    Finset (Fin n → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin n => Finset.Iic (∑ i, α i)).filter
    (fun β => SMatching S α β)

end IndLorPoly
