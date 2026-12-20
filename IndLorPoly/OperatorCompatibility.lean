module

/-
Joint-import compatibility layer for the two previously standalone developments.

Besides checking that both modules can be imported together, this file identifies
their (definitionally equal) exponent encodings and proves that their two forms of
the inducing operator agree. The final coefficient theorem is the exact interface
needed to reuse `coeff_elemSymm_IS` through `MainTheorem_verified.IS`.
-/
public import IndLorPoly.MainTheorem_verified
public import IndLorPoly.Multiaffine_verified

@[expose] public section

open MvPolynomial Finsupp

namespace IndLorPoly

variable {m n : ℕ}

/-- The two finite-support encodings used by the standalone files coincide. -/
theorem toF_eq_vecToFinsupp {k : ℕ} (α : Fin k → ℕ) :
    toF α = vecToFinsupp α := rfl

/-- The two indicator-vector encodings used by the standalone files coincide. -/
theorem indFinsupp_eq_vecToFinsupp_ind {k : ℕ} (B : Finset (Fin k)) :
    indFinsupp B = vecToFinsupp (ind B) := by
  ext i
  simp [ind]

/-- The monomial-sum and product-sum presentations of the inducing operator on a
multidegree are equal. -/
theorem ISm_eq_IS_monomial_sum (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) :
    ISm S α = IS_monomial_sum S α := by
  classical
  unfold ISm IS_monomial_sum
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [prod_X_pow_eq_monomial β ℝ, toF_eq_vecToFinsupp,
    MvPolynomial.C_mul_monomial, mul_one]

/-- The two elementary-symmetric-polynomial presentations are equal. -/
theorem elementary_eq_elemSymm (m r : ℕ) :
    elementary m r = elemSymm (m := m) r := by
  rw [elementary_eq]
  unfold elemSymm
  have hfin :
      Finset.univ.filter (fun B : Finset (Fin m) => B.card = r) =
        Finset.univ.powersetCard r := by
    ext B
    simp
  rw [hfin]

/-- Expanding `MainTheorem_verified.IS` on the elementary symmetric polynomial
gives precisely the sum to which `coeff_elemSymm_IS` applies. -/
theorem IS_elementary_eq_sum (S : Fin n → Finset (Fin m)) (r : ℕ) :
    IS S (elementary m r) =
      ∑ B ∈ Finset.univ.powersetCard r, IS_monomial_sum S (ind B) := by
  classical
  rw [elementary_eq_elemSymm]
  unfold elemSymm
  rw [map_sum]
  refine Finset.sum_congr rfl (fun B hB => ?_)
  rw [prod_X_eq_monomial_indFinsupp, indFinsupp_eq_vecToFinsupp_ind,
    IS_monomial, ISm_eq_IS_monomial_sum]
  simp only [vecToFinsupp_apply]

/-- The established `coeff_elemSymm_IS` theorem, transported to the genuine
linear map `IS` and polynomial `elementary` from `MainTheorem_verified`. -/
theorem coeff_IS_elementary (S : Fin n → Finset (Fin m)) (r : ℕ)
    {T : Finset (Fin n)} (hT : T.card = r) :
    (IS S (elementary m r)).coeff (vecToFinsupp (ind T)) = (CT S T : ℝ) := by
  rw [IS_elementary_eq_sum]
  simpa only [toF_eq_vecToFinsupp] using
    (coeff_elemSymm_IS (S := S) r hT)

end IndLorPoly
