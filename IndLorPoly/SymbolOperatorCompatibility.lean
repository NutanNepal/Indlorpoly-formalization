module

/-
Compatibility between the main theorem's inducing operator and the operator used
in the standalone symbol development.
-/
public import IndLorPoly.OperatorCompatibility
public import IndLorPoly.Symbol_verified

@[expose] public section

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

/-- The degree-preserving case of the symbol criterion in Proposition 2.1.
Instantiate P with the Lorentzian or fixed-field volume property. -/
def SymbolCriterion (P : PolynomialProperty) (m n : ℕ) : Prop :=
  ∀ T : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ,
    (∀ f d, f.IsHomogeneous d → (T f).IsHomogeneous d) →
    ∀ κ : Fin m → ℕ, P (Fin n ⊕ Fin m) (Symbol.symbol T κ) →
    ∀ f, P (Fin m) f → Symbol.InBox κ f → P (Fin n) (T f)

/-- Conditional Theorem 1.3 on all polynomials. The box is chosen from the support. -/
theorem Theorem_1_3_of_symbol (S : Fin n → Finset (Fin m)) {P : PolynomialProperty}
    (criterion : SymbolCriterion P m n)
    (hsym : ∀ κ, P (Fin n ⊕ Fin m) (Symbol.symbolIS S κ))
    (f : MvPolynomial (Fin m) ℝ) (hf : P (Fin m) f) : P (Fin n) (IS S f) := by
  obtain ⟨κ, hκ⟩ := Symbol.exists_inBox f
  rw [IS_eq_symbol_inducingOperator]
  exact criterion _ (fun _ _ => Symbol.inducingOperator_isHomogeneous S) κ (hsym κ) f hf hκ

/-- Combine the symbol criterion and the multi-affine identity. The properties
and all external implications are parameters of the theorem. -/
theorem Theorem_1_1_of_symbol (S : Fin n → Finset (Fin m)) (r : ℕ) (hr : r ≤ m)
    {L V : PolynomialProperty}
    (criterion : SymbolCriterion V m n)
    (hsym : ∀ κ, V (Fin n ⊕ Fin m) (Symbol.symbolIS S κ))
    (elementary_realizable : r ≤ m → V (Fin m) (elementary m r))
    (maf_realizable : ∀ f, V (Fin n) f → V (Fin n) (maf n f))
    (lorentzian_of_realizable : ∀ f, V (Fin n) f → L (Fin n) f) :
    L (Fin n) (fSR S r) ∧ V (Fin n) (fSR S r) :=
  Theorem_1_1 S r hr elementary_realizable (Theorem_1_3_of_symbol S criterion hsym)
    maf_realizable lorentzian_of_realizable

end IndLorPoly
