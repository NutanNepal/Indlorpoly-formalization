module

public import IndLorPoly.LorentzianEGF
public import IndLorPoly.SymbolOperatorCompatibility
public import IndLorPoly.Vendor.LorentzianSymbol

/-! # The Lorentzian assertions of Theorems 1.3 and 1.1

For each input choose a finite box containing its support. The symbol in
that box has degree |κ|, so the bounded symbol theorem preserves degree.
Taking the squarefree part of the image of the elementary symmetric
polynomial gives the matching polynomial.
-/

@[expose] public section

open MvPolynomial Finset

namespace IndLorPoly

variable {m n : ℕ}

namespace Symbol

/-- Reindex the paper's divided powers by finitely supported exponents.
The scalar κ! / (α! (κ - α)!) is the product of binomial coefficients. -/
theorem symbol_eq_boundedSymbol (T : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (κ : Fin m → ℕ) : symbol T κ = boundedSymbol κ T := by
  rw [symbol, boundedSymbol_def]
  refine Finset.sum_bij (fun α _ => vecToFinsupp α) ?_ ?_ ?_ ?_
  · intro α hα
    exact mem_finsuppIic.mpr fun i => by rw [vecToFinsupp_apply]; exact mem_boxFinset.mp hα i
  · intro α _ β _ h
    funext i
    simpa only [vecToFinsupp_apply] using DFunLike.congr_fun h i
  · intro a ha
    refine ⟨fun i => a i, mem_boxFinset.mpr (mem_finsuppIic.mp ha), ?_⟩
    ext i
    rw [vecToFinsupp_apply]
  · intro α hα
    have hsub : finsuppOfFun κ - vecToFinsupp α = vecToFinsupp (κ - α) := by
      ext i
      simp only [Finsupp.tsub_apply, finsuppOfFun_apply, vecToFinsupp_apply, Pi.sub_apply]
    simp only [vecToFinsupp_apply, hsub, xBr_eq, ← MvPolynomial.smul_eq_C_mul, map_smul]
    rw [show (∏ i, ((κ i).choose (α i) : ℝ)) = vecMultinom κ α from rfl,
      vecMultinom_eq_div (mem_boxFinset.mp hα), div_eq_mul_inv, mul_inv]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul]
    ring

end Symbol

/-- Theorem 1.3, Lorentzian part. No covering condition on S is needed. -/
theorem Theorem_1_3_lorentzian (S : Fin n → Finset (Fin m)) {d : ℕ}
    {f : MvPolynomial (Fin m) ℝ} (hf : f.IsLorentzian d) :
    (IS S f).IsLorentzian d := by
  obtain ⟨κ, hκ⟩ := Symbol.exists_inBox f
  have hsym := Symbol.isLorentzian_symbolIS S κ
  rw [Symbol.symbolIS, Symbol.symbol_eq_boundedSymbol] at hsym
  rw [IS_eq_symbol_inducingOperator]
  exact hsym.map_of_boundedSymbol hf hκ

/-- Theorem 1.1, Lorentzian part. This also covers the zero polynomial for r > m. -/
theorem Theorem_1_1_lorentzian (S : Fin n → Finset (Fin m)) (r : ℕ) :
    (fSR S r).IsLorentzian r := by
  rw [← maf_IS_elementary S r]
  exact isLorentzian_maf (Theorem_1_3_lorentzian S (isLorentzian_elementary m r))

end IndLorPoly
