/-
Compatibility between the main theorem's inducing operator and the operator used
in the standalone symbol development.
-/
import IndLorPoly.OperatorCompatibility
import IndLorPoly.Symbol_verified

open MvPolynomial Finsupp

namespace IndLorPoly

variable {m n : ℕ}

/-- The symbol module's factorial has the same value as the shared factorial. -/
theorem Symbol_vecFact_eq {k : ℕ} (α : Fin k → ℕ) :
    Symbol.vecFact α = vecFact α := rfl

/-- The symbol module's finite matching fibre is the shared matching fibre. -/
theorem Symbol_matchingBetas_eq (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) :
    Symbol.matchingBetas S α = matchingBetas S α := by
  ext β
  rw [Symbol.mem_matchingBetas, mem_matchingBetas]

/-- The two independently defined linear maps are the same inducing operator. -/
theorem IS_eq_symbol_inducingOperator (S : Fin n → Finset (Fin m)) :
    IS S = Symbol.inducingOperator S := by
  apply (MvPolynomial.basisMonomials (Fin m) ℝ).ext
  intro s
  change IS S (monomial s 1) = Symbol.inducingOperator S (monomial s 1)
  rw [IS_monomial, Symbol.inducingOperator_monomial, ISm_eq_IS_monomial_sum]
  unfold IS_monomial_sum
  rw [Symbol_matchingBetas_eq]
  simp only [Symbol_vecFact_eq]
  rfl

end IndLorPoly
