/-
Formalization of the deduction of Theorem 1.1 from Theorem 1.3
(Eur, Nepal, Qin, arXiv 2605.05319v2, §1 "Proof of Theorem 1.1 from Theorem 1.3").
-/
import Mathlib
import IndLorPoly.Basic_verified
import IndLorPoly.OperatorCommon

/-!
# The inducing operator, the multi-affine part, and Theorem 1.1

This file formalizes §1–2 of Eur–Nepal–Qin, arXiv 2605.05319v2:

* `vecFact`, `matchingBetas`, `ISm`, `IS`: the inducing operator `I_S` of Theorem 1.3,
  `I_S(x^{[α]}) = ∑_{β : α ↔_S β} y^{[β]}`, realized as a genuine `ℝ`-linear map on
  `MvPolynomial`;
* `maf`: the multi-affine projection (keep only squarefree monomials);
* `elementary m r`: the elementary symmetric polynomial `∑_{B ∈ binom([m],r)} x^B`;
* `maf_IS_elementary`: **the deduction step of Theorem 1.1**, namely
  `maf (I_S (∑_{|B|=r} x^B)) = f_{S,r}`, proved from the 0-1 bridge of
  `IndLorPoly.Basic_verified`;
* the external inputs (Brändén–Huh 2020, GHM+ 2025, Schubert varieties) are isolated as
  explicitly documented `axiom`s at the end of the file, and Theorem 1.1 is deduced from them
  together with `maf_IS_elementary`.

## References

* [BH20] P. Brändén, J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Theorem 3.2,
  Corollary 3.5 (multi-affine part of a Lorentzian polynomial is Lorentzian).
* [GHM+25] L. Grund, J. Huh, M. Michałek, H. Süss, B. Wang, *Linear operators preserving
  volume polynomials*, Theorem 1.12, Corollary 3.3, Proposition 2.10 (multi-affine part
  preserves realizability).
* [Huh26] J. Huh, survey, Example 3.5 (Schubert variety realization of the elementary symmetric
  polynomial).
-/

open MvPolynomial Finsupp

attribute [local instance] Classical.propDecidable

namespace IndLorPoly

variable {m n : ℕ}

/-! ### Divided powers and the operator `I_S` -/

theorem vecFact_pos {k : ℕ} (α : Fin k → ℕ) : 0 < vecFact α :=
  Finset.prod_pos fun i _ => by positivity

theorem vecFact_ne_zero {k : ℕ} (α : Fin k → ℕ) : vecFact α ≠ 0 := (vecFact_pos α).ne'

/-- The factorial of a squarefree multidegree (all entries `0` or `1`) is `1`. -/
theorem vecFact_squarefree {k : ℕ} (α : Fin k → ℕ) (h : ∀ i, α i ≤ 1) : vecFact α = 1 := by
  rw [vecFact]
  refine Finset.prod_eq_one fun i _ => ?_
  have hi := h i
  interval_cases α i <;> simp

/-- `x^α` viewed as a finitely supported exponent vector. -/
noncomputable def vecToFinsupp {k : ℕ} (α : Fin k → ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm α

@[simp]
theorem vecToFinsupp_apply {k : ℕ} (α : Fin k → ℕ) (j : Fin k) : vecToFinsupp α j = α j := by
  simp [vecToFinsupp]

theorem vecToFinsupp_injective {k : ℕ} : Function.Injective (@vecToFinsupp k) := by
  intro a b h
  funext j
  simpa using congrArg (fun s : Fin k →₀ ℕ => s j) h

@[simp]
theorem fun_vecToFinsupp {k : ℕ} (α : Fin k → ℕ) : (fun i => vecToFinsupp α i) = α :=
  funext fun i => vecToFinsupp_apply α i

theorem mem_matchingBetas (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    β ∈ matchingBetas S α ↔ SMatching S α β := by
  classical
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_, h⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Iic]
    calc β j ≤ ∑ k, β k :=
          Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = ∑ i, α i := (SMatching_sum_eq h).symm

/-- The action of `I_S` on the divided-power monomial `x^{[α]}`:
`I_S(x^{[α]}) = ∑_{β : α ↔_S β} y^{[β]}` (Theorem 1.3), written in ordinary monomials as
`∑_{β} (α!/β!) y^β` (Theorem 1.3 with `y^{[β]} = y^β/β!`). -/
noncomputable def ISm (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ β ∈ matchingBetas S α, monomial (vecToFinsupp β) (vecFact α / vecFact β)

/-- The inducing operator `I_S` as a linear map, defined on the monomial basis by `ISm`. -/
noncomputable def IS (S : Fin n → Finset (Fin m)) :
    MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.basisMonomials (Fin m) ℝ).constr ℝ fun s : Fin m →₀ ℕ => ISm S fun i => s i

/-- The monomial action of `I_S`: on the monomial `x^s` it is `ISm`. -/
theorem IS_monomial (S : Fin n → Finset (Fin m)) (s : Fin m →₀ ℕ) :
    IS S (monomial s 1) = ISm S (fun i => s i) := by
  rw [IS]
  exact (MvPolynomial.basisMonomials (Fin m) ℝ).constr_basis ℝ
    (fun s : Fin m →₀ ℕ => ISm S fun i => s i) s

/-- The coefficient of `y^β` in `I_S(x^α)` is `α!/β!` when `α ↔_S β`, and `0` otherwise.
In particular, for squarefree `α = 1_B` and `β = 1_T` the coefficient is `1` exactly when a
weighting exists. -/
theorem coeff_ISm (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    (ISm S α).coeff (vecToFinsupp β) =
      if SMatching S α β then vecFact α / vecFact β else 0 := by
  classical
  rw [ISm, MvPolynomial.coeff_sum]
  by_cases h : SMatching S α β
  · rw [if_pos h, Finset.sum_eq_single β]
    · rw [MvPolynomial.coeff_monomial]; simp
    · intro b _ hb
      rw [MvPolynomial.coeff_monomial, if_neg]
      exact fun heq => hb (vecToFinsupp_injective heq)
    · intro hmem
      exact absurd ((mem_matchingBetas S α β).mpr h) hmem
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    exact fun heq => h (vecToFinsupp_injective heq ▸ (mem_matchingBetas S α b).mp hb)

theorem coeff_IS_monomial (S : Fin n → Finset (Fin m)) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    (IS S (monomial (vecToFinsupp α) 1)).coeff (vecToFinsupp β) =
      if SMatching S α β then vecFact α / vecFact β else 0 := by
  rw [IS_monomial, fun_vecToFinsupp, coeff_ISm]

/-! ### The multi-affine part -/

/-- A degree vector is squarefree when all exponents are at most one. -/
def Squarefree {k : ℕ} (s : Fin k →₀ ℕ) : Prop := ∀ i, s i ≤ 1

/-- The multi-affine part of a polynomial: drop all monomials that are not squarefree. -/
noncomputable def maf (k : ℕ) : MvPolynomial (Fin k) ℝ →ₗ[ℝ] MvPolynomial (Fin k) ℝ :=
  (MvPolynomial.basisMonomials (Fin k) ℝ).constr ℝ
    fun s : Fin k →₀ ℕ => if Squarefree s then monomial s 1 else 0

theorem maf_monomial_one (k : ℕ) (s : Fin k →₀ ℕ) :
    maf k (monomial s 1) = if Squarefree s then monomial s 1 else 0 := by
  rw [maf]
  exact (MvPolynomial.basisMonomials (Fin k) ℝ).constr_basis ℝ
    (fun s : Fin k →₀ ℕ => if Squarefree s then monomial s 1 else 0) s

theorem maf_monomial (k : ℕ) (s : Fin k →₀ ℕ) (c : ℝ) :
    maf k (monomial s c) = if Squarefree s then monomial s c else 0 := by
  have h1 : (monomial s c : MvPolynomial (Fin k) ℝ) = c • monomial s 1 := by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, map_smul, maf_monomial_one]
  by_cases hs : Squarefree s
  · rw [if_pos hs, if_pos hs, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  · rw [if_neg hs, if_neg hs]; simp

/-- The multi-affine part keeps squarefree coefficients and kills the rest. -/
theorem coeff_maf (k : ℕ) (p : MvPolynomial (Fin k) ℝ) (s : Fin k →₀ ℕ) :
    (maf k p).coeff s = if Squarefree s then p.coeff s else 0 := by
  by_cases hssq : Squarefree s
  · rw [if_pos hssq, MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ t ∈ p.support,
        (maf k (monomial t (p.coeff t))).coeff s = if t = s then p.coeff s else 0 := by
      intro t _
      rw [maf_monomial]
      by_cases hsq : Squarefree t
      · rw [if_pos hsq, MvPolynomial.coeff_monomial]
        by_cases hts : t = s
        · subst hts
          simp
        · rw [if_neg hts]
          simp [hts]
      · rw [if_neg hsq]
        simp only [MvPolynomial.coeff_zero, Pi.zero_apply]
        by_cases hts : t = s
        · subst hts
          exact absurd hssq hsq
        · simp [hts]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : s ∈ p.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hbs
        simp [hbs]
      · intro hnot
        exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hmem]
      · intro b hb
        have hbs : b ≠ s := fun h => hmem (h ▸ hb)
        simp [hbs]
  · rw [if_neg hssq, MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_zero]
    · intro t _
      rw [maf_monomial]
      by_cases hsq : Squarefree t
      · rw [if_pos hsq, MvPolynomial.coeff_monomial]
        by_cases hts : t = s
        · subst hts
          exact absurd hsq hssq
        · simp [hts]
      · rw [if_neg hsq]
        simp
/-! ### The elementary symmetric polynomial and the deduction of Theorem 1.1 -/

/-- The elementary symmetric polynomial `∑_{B ∈ binom([m],r)} x^B`. -/
noncomputable def elementary (m r : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B.card = r),
    monomial (indFinsupp B) 1

theorem elementary_eq (m r : ℕ) :
    elementary m r = ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B.card = r),
      ∏ i ∈ B, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) := by
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [prod_X_eq_monomial_indFinsupp]

theorem squarefree_vecToFinsupp_iff {k : ℕ} (β : Fin k → ℕ) (t : Finset (Fin k)) :
    Squarefree (vecToFinsupp β) ↔ ∀ i, β i ≤ 1 := by
  simp [Squarefree]

/-- Indicator monomials are squarefree. -/
theorem squarefree_indFinsupp {k : ℕ} (T : Finset (Fin k)) :
    Squarefree (indFinsupp T) := by
  intro i
  exact indFinsupp_le_one T i

/-- A squarefree multidegree is the indicator of its support. -/
theorem eq_indFinsupp_support {k : ℕ} (s : Fin k →₀ ℕ) (hs : Squarefree s) :
    s = indFinsupp s.support := by
  ext i
  rw [indFinsupp_apply]
  by_cases hi : i ∈ s.support
  · rw [if_pos hi]
    have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle := hs i
    omega
  · rw [if_neg hi]
    exact Finsupp.notMem_support_iff.mp hi

theorem vecToFinsupp_indFinsupp {k : ℕ} (B : Finset (Fin k)) :
    vecToFinsupp (fun i => indFinsupp B i) = indFinsupp B := by
  ext i
  simp

theorem vecFact_indFinsupp {k : ℕ} (B : Finset (Fin k)) :
    vecFact (fun i => indFinsupp B i) = 1 := by
  exact vecFact_squarefree _ (indFinsupp_le_one B)

/-- An admitted `S`-matching, being a bijection, forces the two sets to have equal size. -/
theorem card_eq_of_admitsSMatching {S : Fin n → Finset (Fin m)}
    {T : Finset (Fin n)} {B : Finset (Fin m)} (h : AdmitsSMatching S T B) :
    B.card = T.card := by
  obtain ⟨μ, -⟩ := h
  have hc := Fintype.card_congr μ
  simpa only [Fintype.card_coe] using hc.symm

/-- On indicator monomials the inducing operator has coefficient `1` exactly when the
corresponding `S`-matching exists. -/
theorem coeff_IS_indFinsupp (S : Fin n → Finset (Fin m))
    (B : Finset (Fin m)) (T : Finset (Fin n)) :
    (IS S (monomial (indFinsupp B) 1)).coeff (indFinsupp T) =
      if AdmitsSMatching S T B then 1 else 0 := by
  rw [← vecToFinsupp_indFinsupp B, ← vecToFinsupp_indFinsupp T]
  rw [coeff_IS_monomial, smatching_indicator_iff]
  by_cases h : AdmitsSMatching S T B
  · rw [if_pos h, if_pos h, vecFact_indFinsupp, vecFact_indFinsupp, div_one]
  · rw [if_neg h, if_neg h]

/-- Write `f_{S,r}` entirely in the monomial basis. -/
theorem fSR_eq_sum_monomial (S : Fin n → Finset (Fin m)) (r : ℕ) :
    fSR S r = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r),
      monomial (indFinsupp T) (CT S T : ℝ) := by
  unfold fSR
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [prod_X_eq_monomial_indFinsupp, MvPolynomial.C_mul_monomial, mul_one]

/-- The coefficients of `f_{S,r}` at indicator multidegrees. -/
theorem fSR_coeff_indFinsupp (S : Fin n → Finset (Fin m)) (r : ℕ)
    (T : Finset (Fin n)) :
    (fSR S r).coeff (indFinsupp T) = if T.card = r then (CT S T : ℝ) else 0 := by
  classical
  rw [fSR_eq_sum_monomial, MvPolynomial.coeff_sum]
  by_cases hT : T.card = r
  · rw [if_pos hT]
    rw [Finset.sum_eq_single T]
    · simp
    · intro U _ hUT
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      exact hUT (indFinsupp_eq_iff.mp heq)
    · intro hnot
      exfalso
      apply hnot
      simp [hT]
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    have hUT : U = T := indFinsupp_eq_iff.mp heq
    have hUcard : U.card = r := (Finset.mem_filter.mp hU).2
    exact hT (hUT ▸ hUcard)

/-- The central identity of the deduction: `f_{S,r}` is the multi-affine part of
`I_S(∑_{B ∈ binom([m],r)} x^B)`.

Coefficient-wise: the coefficient of `y^T` in `I_S(x^B)` is `1` iff `1_B ↔_S 1_T`, which by
`smatching_indicator_iff` is iff `B` admits an `S`-matching from `T`. -/
theorem maf_IS_elementary (S : Fin n → Finset (Fin m)) (r : ℕ) :
    maf n (IS S (elementary m r)) = fSR S r := by
  classical
  ext s
  by_cases hs : Squarefree s
  · have hseq : s = indFinsupp s.support := eq_indFinsupp_support s hs
    let T : Finset (Fin n) := s.support
    have hsT : s = indFinsupp T := hseq
    rw [hsT]
    rw [coeff_maf, if_pos (squarefree_indFinsupp T)]
    have hIS :
        (IS S (elementary m r)).coeff (indFinsupp T) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B.card = r),
            if AdmitsSMatching S T B then (1 : ℝ) else 0 := by
      rw [elementary, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      exact coeff_IS_indFinsupp S B T
    rw [hIS, fSR_coeff_indFinsupp]
    by_cases hT : T.card = r
    · rw [if_pos hT, Finset.sum_boole]
      have hct : CT S T =
          ((Finset.univ.filter (fun B : Finset (Fin m) => B.card = r)).filter
            (fun B => AdmitsSMatching S T B)).card := by
        unfold CT
        congr 1
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have hc := card_eq_of_admitsSMatching h
          exact ⟨hc.trans hT, h⟩
        · rintro ⟨-, h⟩
          exact h
      rw [hct]
    · rw [if_neg hT]
      refine Finset.sum_eq_zero fun B hB => ?_
      rw [if_neg]
      intro h
      have hBcard : B.card = r := (Finset.mem_filter.mp hB).2
      have hc := card_eq_of_admitsSMatching h
      exact hT (hc.symm.trans hBcard)
  · rw [coeff_maf, if_neg hs, fSR_eq_sum_monomial, MvPolynomial.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hs
    rw [← heq]
    exact squarefree_indFinsupp T

/-! ### External inputs and Theorem 1.1

The two following predicates are the external (deep) inputs of the paper. We keep them
`opaque`, exactly as the paper cites them, so that no mathematics is smuggled in. -/

/-- `IsLorentzian f`: `f` is Lorentzian in the sense of [BH20] (homogeneous, nonnegative
coefficients, M-convex support, and the Hessian condition of degree-2 partials). Kept opaque:
the theory of Lorentzian polynomials is external to this formalization. -/
opaque IsLorentzian : MvPolynomial (Fin n) ℝ → Prop

/-- `IsRealizableVolumePolynomial f`: `f` is a realizable volume polynomial over a field in the
sense of [GHM+ 25]. Kept opaque. -/
opaque IsRealizableVolumePolynomial : MvPolynomial (Fin n) ℝ → Prop

/-- [BH20, Corollary 3.5]: the multi-affine part of a Lorentzian polynomial is Lorentzian. -/
axiom maf_lorentzian {k : ℕ} {f : MvPolynomial (Fin k) ℝ} (hf : IsLorentzian f) :
    IsLorentzian (maf k f)

/-- [GHM+ 25, Corollary 3.3]: the multi-affine part of a realizable volume polynomial is a
realizable volume polynomial. -/
axiom maf_realizable {k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : IsRealizableVolumePolynomial f) : IsRealizableVolumePolynomial (maf k f)

/-- [Huh26, Example 3.5]: the elementary symmetric polynomial `∑_{|B| = r} x^B` is a realizable
volume polynomial over any field, witnessed by the arrangement Schubert variety of a generic
`r`-dimensional subspace; and field extension does not change the set of realizable volume
polynomials [GHM+ 25, Proposition 2.10]. -/
axiom elementary_realizable (m r : ℕ) : IsRealizableVolumePolynomial (elementary m r)

/-- [BH20] + [GHM+ 25]: realizable volume polynomials are Lorentzian. -/
axiom lorentzian_of_realizable {k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : IsRealizableVolumePolynomial f) : IsLorentzian f

/-- Theorem 1.3: the inducing operator `I_S` preserves Lorentzian polynomials and realizable
volume polynomials. This is the main result of §2 (proved there from Theorem 2.2); it is taken
as an external input here, since the deduction of Theorem 1.1 is our concern. -/
axiom IS_preserves_lorentzian (S : Fin n → Finset (Fin m)) {f : MvPolynomial (Fin m) ℝ}
    (hf : IsLorentzian f) : IsLorentzian (IS S f)

axiom IS_preserves_realizable (S : Fin n → Finset (Fin m)) {f : MvPolynomial (Fin m) ℝ}
    (hf : IsRealizableVolumePolynomial f) : IsRealizableVolumePolynomial (IS S f)

/-- **Conditional Theorem 1.1 interface**, deduced from the axiomatized Theorem 1.3,
[BH20, Cor 3.5], [GHM+ 25, Cor 3.3] and the Schubert-variety realization of the
elementary symmetric polynomial, via the identity `f_{S,r} = maf (I_S (elementary m r))`
proved above.

This is not a formal proof of the paper's Theorem 1.1: the required Theorem 1.3 inputs
remain axioms.  Statement fidelity also remains open: the paper assumes `0 ≤ r ≤ m`,
whereas this interface quantifies over every `r`, and the opaque volume predicate is
real-only rather than parameterized by the fields allowed by the paper. -/
theorem Theorem_1_1 (S : Fin n → Finset (Fin m)) (r : ℕ) :
    IsLorentzian (fSR S r) ∧ IsRealizableVolumePolynomial (fSR S r) := by
  rw [← maf_IS_elementary S r]
  constructor
  · exact maf_lorentzian (IS_preserves_lorentzian S
      (lorentzian_of_realizable (elementary_realizable m r)))
  · exact maf_realizable (IS_preserves_realizable S (elementary_realizable m r))

end IndLorPoly
