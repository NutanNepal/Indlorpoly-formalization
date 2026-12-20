module

/-
Coefficient and support form of the EGF identity for `symbolIS`.

Together with `SymbolEGF_verified.lean`, this proves the precise sense in which
`symbolIS` is the (`κ!`-scaled) exponential generating function of its support.
-/
public import IndLorPoly.SymbolEGF_verified

@[expose] public section

open MvPolynomial Finset
open Classical

namespace IndLorPoly.Symbol

variable {m n : ℕ}

/-- The exponent of `y^β u^δ` as one finitely supported function on the sum of
the two variable sets. -/
noncomputable def pairExponent (p : (Fin n → ℕ) × (Fin m → ℕ)) :
    (Fin n ⊕ Fin m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim p.1 p.2)

@[simp]
lemma pairExponent_inl (p : (Fin n → ℕ) × (Fin m → ℕ)) (j : Fin n) :
    pairExponent p (Sum.inl j) = p.1 j := by
  simp [pairExponent, Finsupp.equivFunOnFinite]

@[simp]
lemma pairExponent_inr (p : (Fin n → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    pairExponent p (Sum.inr i) = p.2 i := by
  simp [pairExponent, Finsupp.equivFunOnFinite]

lemma pairExponent_injective :
    Function.Injective (@pairExponent m n) := by
  intro p q h
  apply Prod.ext
  · funext j
    have hj := congrArg (fun s : (Fin n ⊕ Fin m) →₀ ℕ => s (Sum.inl j)) h
    simpa using hj
  · funext i
    have hi := congrArg (fun s : (Fin n ⊕ Fin m) →₀ ℕ => s (Sum.inr i)) h
    simpa using hi

/-- The product of the ordinary `y`- and `u`-monomials is the monomial indexed
by `pairExponent`. -/
lemma prod_y_u_eq_monomial (p : (Fin n → ℕ) × (Fin m → ℕ)) :
    (∏ j, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.1 j) *
        (∏ i, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.2 i) =
      MvPolynomial.monomial (pairExponent p) (1 : ℝ) := by
  have hprod :
      (∏ j, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.1 j) *
          (∏ i, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.2 i) =
        ∏ x : Fin n ⊕ Fin m,
          (MvPolynomial.X x : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ Sum.elim p.1 p.2 x := by
    rw [Fintype.prod_sum_type]
    rfl
  rw [hprod]
  have he :
      (Finsupp.indicator Finset.univ
        (fun i (_ : i ∈ Finset.univ) => Sum.elim p.1 p.2 i) : (Fin n ⊕ Fin m) →₀ ℕ) =
        pairExponent p := by
    ext x
    cases x <;> simp [pairExponent, Finsupp.indicator_apply, Finsupp.equivFunOnFinite]
  rw [MvPolynomial.prod_X_pow (Sum.elim p.1 p.2) Finset.univ, he]

/-- The nonzero EGF coefficient attached to a lattice point. -/
noncomputable def symbolEGFCoeff (κ : Fin m → ℕ)
    (p : (Fin n → ℕ) × (Fin m → ℕ)) : ℝ :=
  vecFact κ * (vecFact p.1 * vecFact p.2)⁻¹

lemma symbolEGFCoeff_ne_zero (κ : Fin m → ℕ)
    (p : (Fin n → ℕ) × (Fin m → ℕ)) : symbolEGFCoeff κ p ≠ 0 := by
  exact mul_ne_zero (vecFact_ne_zero κ)
    (inv_ne_zero (mul_ne_zero (vecFact_ne_zero p.1) (vecFact_ne_zero p.2)))

/-- Monomial-by-monomial exact EGF formula for the symbol. -/
theorem symbolIS_eq_sum_monomial (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    symbolIS S κ = ∑ p ∈ symLattice S κ,
      MvPolynomial.monomial (pairExponent p) (symbolEGFCoeff κ p) := by
  rw [symbolIS_eq_scaled_latticeEGF, EGF]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  calc
    _ = MvPolynomial.C (symbolEGFCoeff κ p) *
        ((∏ j, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.1 j) *
          ∏ i, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.2 i) := by
      rw [symbolEGFCoeff, MvPolynomial.C_mul]
      ring
    _ = MvPolynomial.C (symbolEGFCoeff κ p) *
        MvPolynomial.monomial (pairExponent p) (1 : ℝ) := by rw [prod_y_u_eq_monomial]
    _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]

/-- The coefficient of `y^βu^δ` is `κ!/(β!δ!)` on `symLattice` and zero elsewhere. -/
theorem coeff_symbolIS_pairExponent (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ)
    (p : (Fin n → ℕ) × (Fin m → ℕ)) :
    (symbolIS S κ).coeff (pairExponent p) =
      if p ∈ symLattice S κ then symbolEGFCoeff κ p else 0 := by
  rw [symbolIS_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hterm (q : (Fin n → ℕ) × (Fin m → ℕ)) :
      (if pairExponent q = pairExponent p then symbolEGFCoeff κ q else 0) =
        if q = p then symbolEGFCoeff κ q else 0 := by
    by_cases h : q = p
    · subst q
      simp
    · have hne : pairExponent q ≠ pairExponent p :=
        fun heq => h (pairExponent_injective heq)
      simp [h, hne]
  simp_rw [hterm]
  exact Finset.sum_ite_eq' (symLattice S κ) p (symbolEGFCoeff κ)

/-- **Support theorem.**  After identifying `(β,δ)` with the exponent of
`y^βu^δ`, the support of `symbolIS S κ` is exactly `symLattice S κ`. -/
theorem support_symbolIS (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    (symbolIS S κ).support = (symLattice S κ).image pairExponent := by
  ext s
  constructor
  · intro hs
    rw [MvPolynomial.mem_support_iff] at hs
    by_contra hnot
    apply hs
    rw [symbolIS_eq_sum_monomial, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro p hp
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    exact hnot (Finset.mem_image.mpr ⟨p, hp, heq⟩)
  · intro hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    rw [MvPolynomial.mem_support_iff, coeff_symbolIS_pairExponent, ite_eq_left hp]
    exact symbolEGFCoeff_ne_zero κ p

end IndLorPoly.Symbol
