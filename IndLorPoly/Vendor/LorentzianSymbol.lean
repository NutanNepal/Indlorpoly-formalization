/- Adapted from Google DeepMind, formal-papers, PaperLib/Combinatorics/MatroidHodge/LorentzianSymbol.lean.
   Apache-2.0. Imports and scope adjusted for IndLorPoly. See Vendor/README.md. -/
module

public import IndLorPoly.Vendor.LorentzianPolarize

public section

open Finset

namespace MvPolynomial

/-! ### 1. Bounded-Degree Operator-Symbol Theorem -/

section BoundedSymbol

/-- The Brändén–Huh bounded-degree operator symbol of a linear map
$T : R[x_i : i \in I] \to_R R[y_j : j \in J]$ relative to a coordinatewise degree bound
$\kappa : I \to \mathbb{N}$:
$\mathrm{Sym}_{T, \kappa}(y, z) := \sum_{\alpha \le \kappa} \bigl(\prod_{i \in I}
\binom{\kappa_i}{\alpha_i}\bigr)\, T(x^\alpha)(y)\, z^{\kappa - \alpha}
\in R[y_j : j \in J \oplus I]$. -/
@[expose]
noncomputable def boundedSymbol {I J R : Type*} [CommSemiring R] [Fintype I] (κ : I → ℕ)
    (T : MvPolynomial I R →ₗ[R] MvPolynomial J R) : MvPolynomial (J ⊕ I) R :=
  ∑ α ∈ finsuppIic κ,
    (∏ i : I, ((κ i).choose (α i) : R)) •
      (rename (Sum.inl : J → J ⊕ I) (T (monomial α 1)) *
        rename (Sum.inr : I → J ⊕ I) (monomial (finsuppOfFun κ - α) 1))

/-- Definitional unfolding of `MvPolynomial.boundedSymbol`. -/
lemma boundedSymbol_def {I J R : Type*} [CommSemiring R] [Fintype I] (κ : I → ℕ)
    (T : MvPolynomial I R →ₗ[R] MvPolynomial J R) :
    boundedSymbol κ T = ∑ α ∈ finsuppIic κ,
      (∏ i : I, ((κ i).choose (α i) : R)) •
        (rename (Sum.inl : J → J ⊕ I) (T (monomial α 1)) *
          rename (Sum.inr : I → J ⊕ I) (monomial (finsuppOfFun κ - α) 1)) := rfl

/-- The $\kappa$-symbol of the identity operator is $\prod_{i \in I} (x_i + z_i)^{\kappa_i}$. -/
theorem boundedSymbol_id {I R : Type*} [CommSemiring R] [Fintype I] (κ : I → ℕ) :
    boundedSymbol κ (LinearMap.id : MvPolynomial I R →ₗ[R] MvPolynomial I R) =
      ∏ i : I, (X (Sum.inl i) + X (Sum.inr i)) ^ κ i := by
  classical
  have hpow : ∀ i : I, (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (I ⊕ I) R) ^ κ i =
      ∑ k ∈ Finset.Iic (κ i), ((κ i).choose k : R) •
        (X (Sum.inl i) ^ k * X (Sum.inr i) ^ (κ i - k)) := fun i ↦ by
    rw [add_pow]
    refine Finset.sum_bij (fun k _ ↦ k)
      (fun k hk ↦ Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (fun _ _ _ _ h ↦ h)
      (fun k hk ↦ ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hk)), rfl⟩)
      (fun k _ ↦ ?_)
    rw [smul_eq_C_mul]
    rw [show (↑((κ i).choose k) : MvPolynomial (I ⊕ I) R) = C ↑((κ i).choose k) from
      (map_natCast (C : R →+* MvPolynomial (I ⊕ I) R) ((κ i).choose k)).symm]
    exact mul_comm _ _
  have hpow' : (∏ i : I, (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (I ⊕ I) R) ^ κ i) =
      ∏ i : I, ∑ k ∈ Finset.Iic (κ i), ((κ i).choose k : R) •
        (X (Sum.inl i) ^ k * X (Sum.inr i) ^ (κ i - k)) :=
    Finset.prod_congr rfl fun i _ ↦ hpow i
  rw [hpow', Finset.prod_sum, boundedSymbol_def]
  have hprod_mon : ∀ (s : Finset I) (c : I → I ⊕ I) (e : I → ℕ),
      (∏ i ∈ s, (X (c i) : MvPolynomial (I ⊕ I) R) ^ e i) =
        monomial (∑ i ∈ s, Finsupp.single (c i) (e i)) (1 : R) := by
    intro s c e
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
  refine (Finset.sum_bij (M := MvPolynomial (I ⊕ I) R)
    (s := finsuppIic κ) (t := Finset.univ.pi fun i : I ↦ Finset.Iic (κ i))
    (fun (α : I →₀ ℕ) _ i _ ↦ α i)
    (fun α hα ↦ Finset.mem_pi.mpr fun i _ ↦ Finset.mem_Iic.mpr (mem_finsuppIic.mp hα i))
    (fun α₁ _ α₂ _ h ↦ Finsupp.ext fun i ↦ congr_fun (congr_fun h i) (Finset.mem_univ i))
    (fun g hg ↦ ⟨finsuppOfFun fun i ↦ g i (Finset.mem_univ i), mem_finsuppIic.mpr fun i ↦ by
      rw [finsuppOfFun_apply]
      exact Finset.mem_Iic.mp (Finset.mem_pi.mp hg i (Finset.mem_univ i)),
      _root_.funext fun i ↦ _root_.funext fun _ ↦ finsuppOfFun_apply _ i⟩)
    (fun α _ ↦ ?_))
  simp only [LinearMap.id_apply, rename_monomial, smul_eq_C_mul]
  have hprod_smul : (∏ i ∈ (Finset.univ : Finset I).attach,
      C ((κ i.1).choose (α i.1) : R) *
        (X (Sum.inl i.1) ^ α i.1 * X (Sum.inr i.1) ^ (κ i.1 - α i.1))) =
      C (∏ i : I, ((κ i).choose (α i) : R)) *
        ((∏ i : I, X (Sum.inl i) ^ α i) * ∏ i : I, X (Sum.inr i) ^ (κ i - α i)) := by
    rw [Finset.prod_attach (Finset.univ : Finset I)
      (fun i ↦ C ((κ i).choose (α i) : R) *
        (X (Sum.inl i) ^ α i * X (Sum.inr i) ^ (κ i - α i))),
      Finset.prod_mul_distrib, map_prod, Finset.prod_mul_distrib]
  rw [hprod_smul]
  symm
  congr 1; congr 1
  · rw [hprod_mon Finset.univ Sum.inl (fun i ↦ α i)]
    refine congrArg (fun m ↦ monomial m (1 : R)) ?_
    ext s; rcases s with i | i
    · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finset.sum_apply']
      rw [Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne (by
        intro h; exact hj (Sum.inl.inj h.symm))) (fun h ↦ absurd (Finset.mem_univ i) h),
        Finsupp.single_eq_same]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finset.sum_apply']
      simp
  · rw [hprod_mon Finset.univ Sum.inr (fun i ↦ κ i - α i)]
    refine congrArg (fun m ↦ monomial m (1 : R)) ?_
    ext s; rcases s with i | i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finset.sum_apply']
      simp
    · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.tsub_apply,
        finsuppOfFun_apply, Finset.sum_apply']
      rw [Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne (by
        intro h; exact hj (Sum.inr.inj h.symm))) (fun h ↦ absurd (Finset.mem_univ i) h),
        Finsupp.single_eq_same]

/-- The $\kappa$-symbol of the identity operator over $\mathbb{R}$ is Lorentzian of degree
$\sum_{i \in I} \kappa_i$. -/
theorem isLorentzian_boundedSymbol_id {I : Type*} [Fintype I] (κ : I → ℕ) :
    (boundedSymbol κ (LinearMap.id : MvPolynomial I ℝ →ₗ[ℝ] MvPolynomial I ℝ)).IsLorentzian
      (∑ i : I, κ i) := by
  classical
  rw [boundedSymbol_id]
  refine isLorentzian_finset_prod Finset.univ
    (fun i ↦ (X (Sum.inl i) + X (Sum.inr i)) ^ κ i) κ fun i _ ↦ ?_
  have hlin : (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (I ⊕ I) ℝ).IsLorentzian 1 := by
    rw [isLorentzian_one_iff]
    refine ⟨(isHomogeneous_X ℝ (Sum.inl i)).add (isHomogeneous_X ℝ (Sum.inr i)), fun m ↦ ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_X]
    split_ifs <;> norm_num
  have hprod : (∏ _k ∈ Finset.range (κ i),
      (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (I ⊕ I) ℝ)).IsLorentzian
        (∑ _k ∈ Finset.range (κ i), 1) :=
    isLorentzian_finset_prod (Finset.range (κ i)) _ (fun _ ↦ 1) fun _ _ ↦ hlin
  simpa using hprod

private lemma isLorentzian_of_hasDegBound_one_boundedSymbol {W J : Type*} [Fintype W] [Fintype J]
    {T : MvPolynomial W ℝ →ₗ[ℝ] MvPolynomial J ℝ} {D d : ℕ}
    (hT : (boundedSymbol (fun _ : W ↦ 1) T).IsLorentzian D)
    {f : MvPolynomial W ℝ} (hf : f.IsLorentzian d) (hb : HasDegBound (fun _ : W ↦ 1) f) :
    (T f).IsLorentzian (D + d - Fintype.card W) := by
  classical
  let symT : MvPolynomial (J ⊕ W) ℝ := boundedSymbol (fun _ : W ↦ 1) T
  let fR : MvPolynomial (J ⊕ W) ℝ := rename (Sum.inr : W → J ⊕ W) f
  have hprod : (symT * fR).IsLorentzian (D + d) := hT.mul (hf.rename Sum.inr)
  let α₀ : J ⊕ W →₀ ℕ := (finsuppOfFun (fun _ : W ↦ 1)).mapDomain Sum.inr
  have hα_deg : (α₀.sum fun _ k ↦ k) = Fintype.card W := by
    have hsum : (α₀.sum fun _ k ↦ k) = α₀.degree := rfl
    rw [hsum, degree_mapDomain_any, Finsupp.degree_eq_sum]
    simp [finsuppOfFun_apply]
  have hder : (MvPolynomial.iterPDeriv α₀ (symT * fR)).IsLorentzian
      (D + d - Fintype.card W) := by
    simpa [hα_deg] using hprod.iterPDeriv α₀
  let evalZero : MvPolynomial (J ⊕ W) ℝ →ₐ[ℝ] MvPolynomial J ℝ :=
    aeval fun s ↦ match s with
      | Sum.inl j => X j
      | Sum.inr _ => 0
  have hevalZero_L : ∀ g : MvPolynomial (J ⊕ W) ℝ, {d' : ℕ} → g.IsLorentzian d' →
      (evalZero g).IsLorentzian d' := fun g {d'} hg ↦ by
    let A : J ⊕ W → J → ℝ := fun s j ↦ match s with
      | Sum.inl j' => if j' = j then 1 else 0
      | Sum.inr _ => 0
    have hA : ∀ s j, 0 ≤ A s j := fun s j ↦ by
      rcases s with j' | w <;> [dsimp only [A]; exact le_rfl]
      split_ifs <;> norm_num
    have heq : evalZero = substLinear A := by
      refine algHom_ext fun s ↦ ?_
      rw [substLinear_X]; rcases s with j' | w
      · simp only [evalZero, aeval_X, A]
        rw [Finset.sum_eq_single j' (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun h ↦ absurd (Finset.mem_univ j') h)]
        simp
      · simp [evalZero, A]
    rw [heq]
    exact hg.substLinear hA
  have hL_eval := hevalZero_L _ hder
  have hformula : evalZero (MvPolynomial.iterPDeriv α₀ (symT * fR)) = T f := by
    have hf_sum : f = ∑ β ∈ finsuppIic (fun _ : W ↦ 1), f.coeff β • monomial β (1 : ℝ) := by
      conv_lhs => rw [f.as_sum]
      refine (Finset.sum_subset (fun β hβ ↦ mem_finsuppIic.mpr (hb β hβ))
        fun β _ hβ ↦ by rw [notMem_support_iff.mp hβ, monomial_zero]).trans ?_
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hsym_sum : symT = ∑ α ∈ finsuppIic (fun _ : W ↦ 1),
        rename (Sum.inl : J → J ⊕ W) (T (monomial α 1)) *
          rename (Sum.inr : W → J ⊕ W) (monomial (finsuppOfFun (fun _ : W ↦ 1) - α) 1) := by
      simp only [symT, boundedSymbol_def]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα1 := mem_finsuppIic.mp hα
      have hprod1 : (∏ i : W, ((1 : ℕ).choose (α i) : ℝ)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          have hi := hα1 i
          interval_cases α i <;> simp
      rw [hprod1, one_smul]
    have hmul_sum : symT * fR =
        ∑ α ∈ finsuppIic (fun _ : W ↦ 1), ∑ β ∈ finsuppIic (fun _ : W ↦ 1),
          f.coeff β •
            (rename (Sum.inl : J → J ⊕ W) (T (monomial α 1)) *
              monomial ((finsuppOfFun (fun _ : W ↦ 1) - α + β).mapDomain Sum.inr) (1 : ℝ)) := by
      rw [hsym_sum]
      conv_lhs => rw [show fR = ∑ β ∈ finsuppIic (fun _ : W ↦ 1),
        f.coeff β • rename (Sum.inr : W → J ⊕ W) (monomial β (1 : ℝ)) by
          dsimp only [fR]; conv_lhs => rw [hf_sum]; rw [map_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [map_smul]]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_smul_comm]
      congr 1; rw [mul_assoc]; congr 1
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, one_mul, Finsupp.mapDomain_add]
    rw [hmul_sum, map_sum, map_sum]
    simp_rw [map_sum, LinearMap.map_smul, map_smul]
    have hterm : ∀ α ∈ finsuppIic (fun _ : W ↦ 1), ∀ β ∈ finsuppIic (fun _ : W ↦ 1),
        evalZero (MvPolynomial.iterPDeriv α₀
          (rename (Sum.inl : J → J ⊕ W) (T (monomial α 1)) *
            monomial ((finsuppOfFun (fun _ : W ↦ 1) - α + β).mapDomain Sum.inr) (1 : ℝ))) =
          if β = α then T (monomial α 1) else 0 := fun α hα β hβ ↦ by
      have hα1 := mem_finsuppIic.mp hα
      have hβ1 := mem_finsuppIic.mp hβ
      let γ : W →₀ ℕ := finsuppOfFun (fun _ : W ↦ 1) - α + β
      have hiter_in : ∀ (p : MvPolynomial J ℝ) (δ : W →₀ ℕ),
          MvPolynomial.iterPDeriv α₀
            (rename (Sum.inl : J → J ⊕ W) p * monomial (δ.mapDomain Sum.inr) (1 : ℝ)) =
          rename (Sum.inl : J → J ⊕ W) p *
            MvPolynomial.iterPDeriv α₀ (monomial (δ.mapDomain Sum.inr) (1 : ℝ)) := by
        intro p δ
        have hderiv_const : ∀ (w : W) (q : MvPolynomial (J ⊕ W) ℝ),
            MvPolynomial.pderiv (Sum.inr w) (rename (Sum.inl : J → J ⊕ W) p * q) =
              rename (Sum.inl : J → J ⊕ W) p * MvPolynomial.pderiv (Sum.inr w) q := by
          intro w q
          rw [Derivation.leibniz]
          have hp0 : MvPolynomial.pderiv (Sum.inr w) (rename (Sum.inl : J → J ⊕ W) p) = 0 := by
            induction p using MvPolynomial.induction_on with
            | C c => simp
            | add _ _ hp hq => simp [map_add, hp, hq]
            | mul_X _ j hp =>
              rw [map_mul, rename_X, Derivation.leibniz, hp, smul_zero, add_zero,
                pderiv_X_of_ne (show Sum.inr w ≠ Sum.inl j by simp).symm, smul_zero]
          rw [hp0, smul_zero, add_zero, smul_eq_mul]
        have hpow_const : ∀ (k : ℕ) (w : W) (q : MvPolynomial (J ⊕ W) ℝ),
            ((MvPolynomial.pderiv (Sum.inr w)).toLinearMap ^ k)
              (MvPolynomial.rename (Sum.inl : J → J ⊕ W) p * q) =
            MvPolynomial.rename (Sum.inl : J → J ⊕ W) p *
              ((MvPolynomial.pderiv (Sum.inr w)).toLinearMap ^ k) q := by
          intro k w q; induction k generalizing q with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp]
            change MvPolynomial.pderiv (Sum.inr w)
                (((MvPolynomial.pderiv (Sum.inr w)).toLinearMap ^ k)
                  (MvPolynomial.rename (Sum.inl : J → J ⊕ W) p * q)) = _
            rw [ih, hderiv_const w]
            rfl
        let P : W →₀ ℕ := finsuppOfFun (fun _ : W ↦ 1)
        have hα₀_eq : α₀ = P.mapDomain Sum.inr := rfl
        rw [hα₀_eq]
        induction P using Finsupp.induction with
        | zero => simp
        | single_add w k μ hw hk ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, iterPDeriv_add]
          change (iterPDeriv (Finsupp.single (Sum.inr w) k))
              ((iterPDeriv (Finsupp.mapDomain Sum.inr μ))
                (MvPolynomial.rename Sum.inl p * (monomial (Finsupp.mapDomain Sum.inr δ)) 1)) =
            MvPolynomial.rename Sum.inl p *
              ((iterPDeriv (Finsupp.single (Sum.inr w) k))
                ((iterPDeriv (Finsupp.mapDomain Sum.inr μ))
                  ((monomial (Finsupp.mapDomain Sum.inr δ)) 1)))
          rw [ih, iterPDeriv_single, hpow_const, ← iterPDeriv_single]
      have hdesc : evalZero (MvPolynomial.iterPDeriv α₀ (monomial (γ.mapDomain Sum.inr) (1 : ℝ))) =
          if β = α then (1 : MvPolynomial J ℝ) else 0 := by
        rw [iterPDeriv_monomial]
        simp only [evalZero, aeval_monomial, one_mul]
        by_cases hβα : β = α
        · subst hβα
          have hγ_eq : γ = finsuppOfFun (fun _ : W ↦ 1) := by
            ext w; have h1 : β w ≤ 1 := hβ1 w
            simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, finsuppOfFun_apply]; omega
          rw [hγ_eq, ← show α₀ = (finsuppOfFun (fun _ : W ↦ 1)).mapDomain Sum.inr from rfl,
            tsub_self, Finsupp.prod_zero_index, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hprod1 : (α₀.prod fun s k ↦ ((α₀ s).descFactorial k : ℝ)) = 1 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_one fun s hs ↦ ?_
            have hs1 : α₀ s = 1 := by
              rcases s with j | w
              · simp [α₀] at hs
              · simp [α₀, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
            rw [hs1]; norm_num
          rw [hprod1, map_one, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβα]
          have hne_coord : ∃ w : W, β w ≠ α w := by
            by_contra hall; push Not at hall; exact hβα (Finsupp.ext hall)
          obtain ⟨w₀, hw₀⟩ := hne_coord
          have hαw : α w₀ ≤ 1 := hα1 w₀
          have hβw : β w₀ ≤ 1 := hβ1 w₀
          rcases Nat.lt_or_gt_of_ne hw₀ with hlt | hgt
          · have hβ0 : β w₀ = 0 := by omega
            have hα1' : α w₀ = 1 := by omega
            have hγ0 : γ w₀ = 0 := by
              simp [γ, Finsupp.add_apply, Finsupp.tsub_apply, hβ0, hα1']
            have h0_le : (γ.mapDomain (Sum.inr : W → J ⊕ W)) (Sum.inr w₀) = 0 := by
              rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]; exact hγ0
            have hα_pos : α₀ (Sum.inr w₀) = 1 := by
              simp [α₀, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
            have hmem : Sum.inr w₀ ∈ α₀.support := Finsupp.mem_support_iff.mpr (by omega)
            have hterm0 : ((γ.mapDomain (Sum.inr : W → J ⊕ W) (Sum.inr w₀)).descFactorial
                (α₀ (Sum.inr w₀)) : ℝ) = 0 := by
              rw [h0_le, hα_pos]; norm_num
            have hprod0 : (α₀.prod fun s k ↦ ((γ.mapDomain Sum.inr s).descFactorial k : ℝ)) = 0 :=
              Finset.prod_eq_zero hmem hterm0
            rw [hprod0, map_zero, zero_mul]
          · have hβ1' : β w₀ = 1 := by omega
            have hα0 : α w₀ = 0 := by omega
            have hγ2 : γ w₀ = 2 := by
              simp [γ, Finsupp.add_apply, Finsupp.tsub_apply, hβ1', hα0]
            have hdiff : ((γ.mapDomain Sum.inr - α₀ : J ⊕ W →₀ ℕ)) (Sum.inr w₀) = 1 := by
              rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
                show α₀ (Sum.inr w₀) = 1 by
                  simp [α₀, Finsupp.mapDomain_apply_of_injective Sum.inr_injective], hγ2]
            have hmem : Sum.inr w₀ ∈ (γ.mapDomain Sum.inr - α₀).support :=
              Finsupp.mem_support_iff.mpr (by omega)
            have hterm0 : ((match (Sum.inr w₀ : J ⊕ W) with
                | Sum.inl j => (X j : MvPolynomial J ℝ)
                | Sum.inr _ => 0) ^
                  ((γ.mapDomain Sum.inr - α₀ : J ⊕ W →₀ ℕ) (Sum.inr w₀))) = 0 := by
              rw [hdiff, pow_one]
            have hprod0 :
                ((γ.mapDomain Sum.inr - α₀).prod fun s k ↦
                  (match s with | Sum.inl j => (X j : MvPolynomial J ℝ) | Sum.inr _ => 0) ^ k) =
                0 :=
              Finset.prod_eq_zero hmem hterm0
            rw [hprod0, mul_zero]
      have heval_inl : evalZero (rename (Sum.inl : J → J ⊕ W) (T (monomial α 1))) =
          T (monomial α 1) := by
        induction T (monomial α 1) using MvPolynomial.induction_on with
        | C c => simp [evalZero]
        | add _ _ hp hq => simp [map_add, hp, hq]
        | mul_X _ j hp => rw [map_mul, map_mul, hp]; simp [evalZero]
      change evalZero (MvPolynomial.iterPDeriv α₀
        (rename (Sum.inl : J → J ⊕ W) (T (monomial α 1)) * monomial (γ.mapDomain Sum.inr) 1)) = _
      rw [hiter_in, map_mul, heval_inl, hdesc]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ by
      rw [hterm α hα β hβ]]
    simp_rw [smul_ite, smul_zero, Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl fun α hα ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h]]
    conv_rhs => rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [LinearMap.map_smul]
  rw [← hformula]
  exact hL_eval

private lemma coeff_boundedSymbol_eq {A B : Type*} [Fintype A] (μ : A → ℕ)
    (S : MvPolynomial A ℝ →ₗ[ℝ] MvPolynomial B ℝ) (m : B ⊕ A →₀ ℕ) :
    (boundedSymbol μ S).coeff m =
      let β : B →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
      let δ : A →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
      if (δ : A → ℕ) ≤ μ then
        let α : A →₀ ℕ := finsuppOfFun μ - δ
        (∏ a : A, ((μ a).choose (α a) : ℝ)) * (S (monomial α 1)).coeff β
      else 0 := by
  classical
  let β : B →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
  let δ : A →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
  rw [boundedSymbol_def, coeff_sum]
  have hterm : ∀ α ∈ finsuppIic μ,
      (((∏ a : A, ((μ a).choose (α a) : ℝ)) •
          (MvPolynomial.rename (Sum.inl : B → B ⊕ A) (S (monomial α 1)) *
            MvPolynomial.rename (Sum.inr : A → B ⊕ A)
              (monomial (finsuppOfFun μ - α) 1))).coeff m) =
        if δ = finsuppOfFun μ - α then
          (∏ a : A, ((μ a).choose (α a) : ℝ)) * (S (monomial α 1)).coeff β
        else 0 := fun α _ ↦ by
    rw [coeff_smul, smul_eq_mul, rename_monomial, coeff_mul_monomial', mul_one]
    by_cases hδ : δ = finsuppOfFun μ - α
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ h]
      have hle_m : ((finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A)) ≤ m := fun s ↦ by
        rcases s with b | a
        · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]; exact Nat.zero_le _
        · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, ← hδ]; simp [δ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_m h]
      have hsub : m - (finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A) =
          β.mapDomain Sum.inl := by
        ext s; rcases s with b | a
        · simp [β, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
            Finsupp.mapDomain_of_notMem_range]
        · rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          have h1 : m (Sum.inr a) = (finsuppOfFun μ - α) a :=
            congrFun (congrArg DFunLike.coe hδ) a
          rw [h1, Nat.sub_self]
      rw [hsub, coeff_rename_mapDomain Sum.inl Sum.inl_injective]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ]
      by_cases hle_m : ((finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A)) ≤ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_m h]
        have hne_a : ∃ a : A,
            (m - (finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A)) (Sum.inr a) ≠ 0 := by
          by_contra hall; push Not at hall
          apply hδ; ext a
          have h1 : ((finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A)) (Sum.inr a) ≤
              m (Sum.inr a) := hle_m (Sum.inr a)
          have h2 : (m - (finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A)) (Sum.inr a) = 0 :=
            hall a
          rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at h2
          rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at h1
          simp only [δ, Finsupp.comapDomain_apply]
          omega
        obtain ⟨a₀, ha₀⟩ := hne_a
        have hzero_c : (MvPolynomial.rename (Sum.inl : B → B ⊕ A)
            (S (monomial α 1))).coeff
              (m - (finsuppOfFun μ - α).mapDomain (Sum.inr : A → B ⊕ A)) = 0 := by
          rw [← notMem_support_iff, support_rename_of_injective Sum.inl_injective,
            Finset.mem_image]
          rintro ⟨b, _, hb⟩
          have h0 := Finsupp.ext_iff.mp hb (Sum.inr a₀)
          rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0
          exact ha₀ h0.symm
        rw [hzero_c, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle_m, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hδμ : (δ : A → ℕ) ≤ μ
  · have hα_mem : finsuppOfFun μ - δ ∈ finsuppIic μ :=
      mem_finsuppIic.mpr fun a ↦ by simp
    have huniq : ∀ α ∈ finsuppIic μ, α ≠ finsuppOfFun μ - δ →
        δ ≠ finsuppOfFun μ - α := fun α hα hne heq ↦ by
      have hα_le := mem_finsuppIic.mp hα
      apply hne; ext a
      have ha := Finsupp.ext_iff.mp heq a
      have h1 : α a ≤ μ a := hα_le a
      have h2 : δ a ≤ μ a := hδμ a
      simp only [Finsupp.tsub_apply, finsuppOfFun_apply] at ha ⊢
      omega
    rw [Finset.sum_eq_single (finsuppOfFun μ - δ)
      (fun α hα hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (huniq α hα hne))
      (fun h ↦ absurd hα_mem h)]
    have hsub_eq : δ = finsuppOfFun μ - (finsuppOfFun μ - δ) := by
      ext a; have ha : δ a ≤ μ a := hδμ a
      simp only [Finsupp.tsub_apply, finsuppOfFun_apply]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub_eq h, ite_eq_left_iff.mpr fun h ↦ absurd hδμ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδμ]
    refine Finset.sum_eq_zero fun α _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hδμ fun a ↦ ?_)
    rw [heq, Finsupp.tsub_apply, finsuppOfFun_apply]
    exact Nat.sub_le _ _

private lemma rename_polarize_boundedSymbol_eq {I J : Type*} [Fintype I] [Fintype J]
    {κ : I → ℕ} (T : MvPolynomial I ℝ →ₗ[ℝ] MvPolynomial J ℝ) {D : ℕ}
    (hhom : (boundedSymbol κ T).IsHomogeneous D) :
    let Ttilde : MvPolynomial (PolarizeIdx κ) ℝ →ₗ[ℝ] MvPolynomial J ℝ :=
      T.comp (MvPolynomial.rename (Sigma.fst : PolarizeIdx κ → I)).toLinearMap
    let κ' : J ⊕ I → ℕ := Sum.elim (fun _ : J ↦ D) κ
    let π : PolarizeIdx κ' → J ⊕ PolarizeIdx κ := fun u ↦ match u with
      | ⟨Sum.inl j, _⟩ => Sum.inl j
      | ⟨Sum.inr i, r⟩ => Sum.inr ⟨i, r⟩
    boundedSymbol (fun _ : PolarizeIdx κ ↦ 1) Ttilde =
      MvPolynomial.rename π (MvPolynomial.polarize κ' (boundedSymbol κ T)) := by
  classical
  intro Ttilde κ' π
  have hpi_inl : ∀ (n : PolarizeIdx κ' →₀ ℕ) (j : J),
      (n.mapDomain π) (Sum.inl j) = ∑ r : Fin D, n ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩ := by
    intro n j
    let emb : Fin D ↪ PolarizeIdx κ' :=
      ⟨fun r ↦ ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩, fun r₁ r₂ h ↦ by
        have hval := congr_arg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
        change (Fin.cast (by simp [κ']) r₁ : ℕ) = (Fin.cast (by simp [κ']) r₂ : ℕ) at hval
        exact Fin.ext hval⟩
    let U : Finset (PolarizeIdx κ') := n.support ∪ Finset.univ.map emb
    have hmap_sum : n.mapDomain π = ∑ u ∈ U, Finsupp.single (π u) (n u) := by
      rw [Finsupp.mapDomain]
      exact Finsupp.sum_of_support_subset n Finset.subset_union_left _
        (fun _ _ ↦ Finsupp.single_zero _)
    rw [hmap_sum, Finset.sum_apply']
    have hfib : (∑ u ∈ U, (Finsupp.single (π u) (n u) : J ⊕ PolarizeIdx κ →₀ ℕ) (Sum.inl j)) =
        ∑ u ∈ U.filter (fun u ↦ π u = Sum.inl j), n u := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Finsupp.single_apply, eq_comm]
    rw [hfib]
    have hmap : U.filter (fun u ↦ π u = Sum.inl j) = Finset.univ.map emb := by
      ext ⟨s, r⟩
      simp only [U, emb, Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        true_and]
      rcases s with j' | i'
      · simp only [π, Sum.inl.injEq]
        constructor
        · rintro ⟨_, rfl⟩
          refine ⟨Fin.cast (by simp [κ']) r, ?_⟩
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          rfl
        · rintro ⟨t, ht⟩
          have hj' : Sum.inl j' = (Sum.inl j : J ⊕ I) := (Sigma.mk.inj ht).1.symm
          obtain rfl := Sum.inl.inj hj'
          refine ⟨Or.inr ⟨t, ht⟩, rfl⟩
      · refine ⟨fun h ↦ by simp [π] at h, ?_⟩
        rintro ⟨t, ht⟩
        exact absurd (Sigma.mk.inj ht).1 (by simp)
    rw [hmap, Finset.sum_map]; rfl
  have hpi_inr : ∀ (n : PolarizeIdx κ' →₀ ℕ) (w : PolarizeIdx κ),
      (n.mapDomain π) (Sum.inr w) = n ⟨Sum.inr w.1, Fin.cast (by simp [κ']) w.2⟩ := by
    intro n ⟨i, r⟩
    let u₀ : PolarizeIdx κ' := ⟨Sum.inr i, Fin.cast (by simp [κ']) r⟩
    let U : Finset (PolarizeIdx κ') := insert u₀ n.support
    rw [Finsupp.mapDomain, Finsupp.sum_of_support_subset n (Finset.subset_insert u₀ _) _
      (fun _ _ ↦ Finsupp.single_zero _), Finset.sum_apply']
    rw [Finset.sum_eq_single u₀]
    · have hπu₀ : π u₀ = Sum.inr ⟨i, r⟩ := by
        dsimp only [π, u₀]
        congr 1
      rw [hπu₀, Finsupp.single_eq_same]
    · intro u _ hne
      rcases u with ⟨j' | i', s'⟩
      · simp [π, Finsupp.single_eq_of_ne]
      · have hne' : π ⟨Sum.inr i', s'⟩ ≠ Sum.inr ⟨i, r⟩ := by
          intro h; apply hne
          have hi := (Sum.inr.inj h)
          have hi' : i' = i := (Sigma.mk.inj hi).1
          subst hi'
          have hr : Fin.cast (by simp [κ']) s' = r := eq_of_heq (Sigma.mk.inj hi).2
          have hval := congr_arg Fin.val hr
          change (s' : ℕ) = (r : ℕ) at hval
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          exact hval
        simp [Finsupp.single_eq_of_ne hne'.symm]
    · intro h; exact absurd (Finset.mem_insert_self u₀ _) h
  ext m
  rw [coeff_boundedSymbol_eq (A := PolarizeIdx κ) (B := J) (fun _ : PolarizeIdx κ ↦ 1) Ttilde m]
  let β : J →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
  let δ : PolarizeIdx κ →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
  have hm_decomp : m = β.mapDomain Sum.inl + δ.mapDomain Sum.inr := by
    ext s; rcases s with j | w
    · simp [β, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range]
    · simp [δ, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range]
  rw [polarize_def, map_sum, coeff_sum]
  simp_rw [rename_monomial, coeff_monomial]
  have hfib_sum :
      (∑ n ∈ finsuppIic (fun _ : PolarizeIdx κ' ↦ 1),
        if n.mapDomain π = m then
          (boundedSymbol κ T).coeff (n.mapDomain Sigma.fst) /
            ∏ s : J ⊕ I, ((κ' s).choose ((n.mapDomain Sigma.fst) s) : ℝ)
        else 0) =
        ∑ n ∈ (finsuppIic (fun _ : PolarizeIdx κ' ↦ 1)).filter (fun n ↦ n.mapDomain π = m),
          (boundedSymbol κ T).coeff (n.mapDomain Sigma.fst) /
            ∏ s : J ⊕ I, ((κ' s).choose ((n.mapDomain Sigma.fst) s) : ℝ) := by
    rw [Finset.sum_filter]
  rw [hfib_sum]
  by_cases hδ1 : (δ : PolarizeIdx κ → ℕ) ≤ fun _ ↦ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ1 h]
    let γ : PolarizeIdx κ →₀ ℕ := finsuppOfFun (fun _ ↦ 1) - δ
    have hprod1 : (∏ w : PolarizeIdx κ, ((1 : ℕ).choose (γ w) : ℝ)) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by
        have hw : γ w ≤ 1 := by simp [γ]
        interval_cases γ w <;> simp
    rw [hprod1, one_mul]
    have hTtilde_eq : Ttilde (monomial γ 1) = T (monomial (γ.mapDomain Sigma.fst) 1) := by
      simp only [Ttilde, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_monomial]
    rw [hTtilde_eq]
    let α : I →₀ ℕ := finsuppOfFun κ - δ.mapDomain Sigma.fst
    have hγ_fst : γ.mapDomain Sigma.fst = α := by
      ext i
      rw [mapDomain_sigmaFst_apply]
      have hδα : α i = κ i - (δ.mapDomain Sigma.fst) i := rfl
      rw [hδα, mapDomain_sigmaFst_apply]
      have hsum_add : (∑ r : Fin (κ i), γ ⟨i, r⟩ + ∑ r : Fin (κ i), δ ⟨i, r⟩) = κ i := by
        rw [← Finset.sum_add_distrib]
        calc ∑ r : Fin (κ i), (γ ⟨i, r⟩ + δ ⟨i, r⟩)
            = ∑ _r : Fin (κ i), 1 := Finset.sum_congr rfl fun r _ ↦ by
                have h1 := hδ1 ⟨i, r⟩
                simp only [γ, Finsupp.tsub_apply, finsuppOfFun_apply]
                have hδr : δ ⟨i, r⟩ ≤ 1 := h1
                omega
          _ = κ i := by simp
      omega
    rw [hγ_fst]
    have hfib_cst : ∀ n ∈ (finsuppIic (fun _ : PolarizeIdx κ' ↦ 1)).filter
        (fun n ↦ n.mapDomain π = m),
        (boundedSymbol κ T).coeff (n.mapDomain Sigma.fst) /
          ∏ s : J ⊕ I, ((κ' s).choose ((n.mapDomain Sigma.fst) s) : ℝ) =
        (T (monomial α 1)).coeff β / ∏ j : J, (D.choose (β j) : ℝ) := fun n hn ↦ by
      obtain ⟨_, hn_map⟩ := Finset.mem_filter.mp hn
      have hnfst : n.mapDomain Sigma.fst = β.mapDomain Sum.inl +
          (δ.mapDomain Sigma.fst).mapDomain Sum.inr := by
        have hcomp : (Sigma.fst : PolarizeIdx κ' → J ⊕ I) =
            Sum.map id Sigma.fst ∘ π := by
          ext u
          rcases u with ⟨s, r⟩
          rcases s with j | i <;> rfl
        rw [hcomp, Finsupp.mapDomain_comp, hn_map, hm_decomp, Finsupp.mapDomain_add,
          ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        have h1 : (Sum.map (id : J → J) (Sigma.fst : PolarizeIdx κ → I) ∘ Sum.inl : J → J ⊕ I) =
            Sum.inl := rfl
        have h2 : (Sum.map (id : J → J) (Sigma.fst : PolarizeIdx κ → I) ∘ Sum.inr :
            PolarizeIdx κ → J ⊕ I) = Sum.inr ∘ Sigma.fst := rfl
        rw [h1, h2, Finsupp.mapDomain_comp]
      rw [hnfst, coeff_boundedSymbol_eq]
      have hinl : (β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr).comapDomain
          Sum.inl Sum.inl_injective.injOn = β := by
        ext j; simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range]
      have hinr : (β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr).comapDomain
          Sum.inr Sum.inr_injective.injOn = δ.mapDomain Sigma.fst := by
        ext i; simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
          Finsupp.mapDomain_of_notMem_range]
      rw [hinl, hinr]
      have hδ_le_κ : (δ.mapDomain Sigma.fst : I → ℕ) ≤ κ := mapDomain_sigmaFst_le_of_le_one hδ1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ_le_κ h]
      let denJ : ℝ := ∏ j : J, (D.choose (β j) : ℝ)
      let denI : ℝ := ∏ i : I, ((κ i).choose (α i) : ℝ)
      let ξ : J ⊕ I →₀ ℕ := β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr
      have hξ_inl : ∀ j : J, ξ (Sum.inl j) = β j := fun j ↦ by
        simp [ξ, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range]
      have hξ_inr : ∀ i : I, ξ (Sum.inr i) = (δ.mapDomain Sigma.fst) i := fun i ↦ by
        simp [ξ, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
          Finsupp.mapDomain_of_notMem_range]
      have hprod_den : (∏ s : J ⊕ I, ((κ' s).choose (ξ s) : ℝ)) = denJ * denI := by
        rw [Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hξ_inl j]; rfl
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hξ_inr i, show κ' (Sum.inr i) = κ i from rfl,
            show α i = κ i - (δ.mapDomain Sigma.fst) i from rfl,
            Nat.choose_symm (hδ_le_κ i)]
      have hdenI_ne : denI ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by simp [α])).ne'
      change (denI * (T (monomial α 1)).coeff β) / (∏ s : J ⊕ I, ((κ' s).choose (ξ s) : ℝ)) =
        (T (monomial α 1)).coeff β / denJ
      rw [hprod_den, mul_comm denI _, mul_div_mul_right _ _ hdenI_ne]
    rw [Finset.sum_congr rfl hfib_cst, Finset.sum_const, nsmul_eq_mul]
    by_cases hβD : (β : J → ℕ) ≤ fun _ ↦ D
    · have hcard_fib :
          ((finsuppIic (fun _ : PolarizeIdx κ' ↦ 1)).filter
            (fun n : PolarizeIdx κ' →₀ ℕ ↦ n.mapDomain π = m)).card =
          ∏ j : J, D.choose (β j) := by
        let P := Fintype.piFinset fun j : J ↦
          Finset.powersetCard (β j) (Finset.univ : Finset (Fin D))
        have hP_card : P.card = ∏ j : J, D.choose (β j) := by
          simp [P, Fintype.card_piFinset, Finset.card_powersetCard]
        rw [← hP_card]
        refine Finset.card_bij
          (fun (n : PolarizeIdx κ' →₀ ℕ) _ j ↦ Finset.univ.filter fun r : Fin D ↦
            n ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩ = 1)
          (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
          (fun (S : ∀ j : J, Finset (Fin D)) hS ↦ ?_)
        · obtain ⟨hn_le, hn_map⟩ := Finset.mem_filter.mp hn
          have hn1 := mem_finsuppIic.mp hn_le
          rw [Fintype.mem_piFinset]; intro j
          rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
          have hsum_j : ∑ r : Fin D, n ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩ = β j := by
            rw [← hpi_inl n j, hn_map]
            simp [β, Finsupp.comapDomain_apply]
          rw [← hsum_j, Finset.card_filter]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr : n ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩ ≤ 1 :=
            hn1 ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩
          split_ifs <;> omega
        · obtain ⟨hn1_le, hn1_map⟩ := Finset.mem_filter.mp hn₁
          obtain ⟨hn2_le, hn2_map⟩ := Finset.mem_filter.mp hn₂
          have h1_le := mem_finsuppIic.mp hn1_le
          have h2_le := mem_finsuppIic.mp hn2_le
          ext ⟨s, r⟩
          rcases s with j | i
          · let r' : Fin D := Fin.cast (by simp [κ']) r
            have hiff := Finset.ext_iff.mp (congrFun heq j) r'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
            have ha : n₁ ⟨Sum.inl j, r⟩ ≤ 1 := h1_le ⟨Sum.inl j, r⟩
            have hb : n₂ ⟨Sum.inl j, r⟩ ≤ 1 := h2_le ⟨Sum.inl j, r⟩
            have h1eq : (⟨Sum.inl j, Fin.cast (by simp [κ']) r'⟩ : PolarizeIdx κ') =
                ⟨Sum.inl j, r⟩ := by
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              rfl
            rw [h1eq] at hiff; omega
          · have h1 := Finsupp.ext_iff.mp hn1_map (Sum.inr ⟨i, Fin.cast (by simp [κ']) r⟩)
            have h2 := Finsupp.ext_iff.mp hn2_map (Sum.inr ⟨i, Fin.cast (by simp [κ']) r⟩)
            rw [hpi_inr] at h1 h2
            have h_eq : (⟨Sum.inr i, Fin.cast (by simp [κ'])
                (⟨i, Fin.cast (by simp [κ']) r⟩ : PolarizeIdx κ).2⟩ : PolarizeIdx κ') =
                ⟨Sum.inr i, r⟩ := by
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              rfl
            rw [h_eq] at h1 h2
            exact h1.trans h2.symm
        · rw [Fintype.mem_piFinset] at hS
          let n : PolarizeIdx κ' →₀ ℕ := finsuppOfFun fun u ↦ match u with
            | ⟨Sum.inl j, r⟩ => if Fin.cast (by simp [κ']) r ∈ S j then 1 else 0
            | ⟨Sum.inr i, r⟩ => m (Sum.inr ⟨i, Fin.cast (by simp [κ']) r⟩)
          refine ⟨n, Finset.mem_filter.mpr ⟨mem_finsuppIic.mpr fun u ↦ ?_, ?_⟩, ?_⟩
          · rcases u with ⟨j | i, r⟩
            · simp only [n, finsuppOfFun_apply]; split_ifs <;> omega
            · simp only [n, finsuppOfFun_apply]
              exact hδ1 ⟨i, Fin.cast (by simp [κ']) r⟩
          · ext s; rcases s with j | w
            · rw [hpi_inl]
              have hfilt : (Finset.univ.filter fun i : Fin D ↦
                  Fin.cast rfl (Fin.cast rfl i) ∈ S j) = S j := by
                ext x
                have hxx : (Fin.cast rfl (Fin.cast rfl x) : Fin D) = x := Fin.ext rfl
                rw [Finset.mem_filter, hxx]
                exact and_iff_right (Finset.mem_univ _)
              have hcard_j : (Finset.univ.filter fun i : Fin D ↦
                  Fin.cast rfl (Fin.cast rfl i) ∈ S j).card = m (Sum.inl j) := by
                rw [hfilt, (Finset.mem_powersetCard.mp (hS j)).2]
                rfl
              have hsum_n : (∑ r : Fin D, n ⟨Sum.inl j, Fin.cast (by simp [κ']) r⟩) =
                  (Finset.univ.filter fun i : Fin D ↦
                    Fin.cast rfl (Fin.cast rfl i) ∈ S j).card := by
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hmem_iff : (Fin.cast (show κ' (Sum.inl j) = D from rfl)
                    (Fin.cast (show D = κ' (Sum.inl j) from rfl) r) ∈ S j) ↔
                    (Fin.cast rfl (Fin.cast rfl r) ∈ S j) := by
                  have h1 : (Fin.cast (show κ' (Sum.inl j) = D from rfl)
                      (Fin.cast (show D = κ' (Sum.inl j) from rfl) r) : Fin D) =
                      Fin.cast rfl (Fin.cast rfl r) := Fin.ext rfl
                  exact iff_of_eq (congrArg (· ∈ S j) h1)
                change (if Fin.cast (show κ' (Sum.inl j) = D from rfl)
                    (Fin.cast (show D = κ' (Sum.inl j) from rfl) r) ∈ S j then 1 else 0) =
                  if Fin.cast rfl (Fin.cast rfl r) ∈ S j then 1 else 0
                split_ifs with h1 h2 h2
                · rfl
                · exact False.elim (h2 (hmem_iff.mp h1))
                · exact False.elim (h1 (hmem_iff.mpr h2))
                · rfl
              rw [hsum_n, hcard_j]
            · rw [hpi_inr]
              have hw : (⟨w.1, Fin.cast rfl (Fin.cast rfl w.2)⟩ : PolarizeIdx κ) = w :=
                Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
              change m (Sum.inr ⟨w.1, Fin.cast rfl (Fin.cast rfl w.2)⟩) = m (Sum.inr w)
              rw [hw]
          · funext j; ext r
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, n, finsuppOfFun_apply]
            have hrr : (Fin.cast rfl (Fin.cast rfl r) : Fin D) = r := Fin.ext rfl
            change (if (Fin.cast rfl (Fin.cast rfl r) : Fin D) ∈ S j then 1 else 0) = 1 ↔
              r ∈ S j
            rw [hrr]
            split_ifs with hr
            · exact iff_of_true rfl hr
            · exact iff_of_false (by decide) hr
      rw [hcard_fib, Nat.cast_prod]
      have hD_ne : (∏ j : J, (D.choose (β j) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦
          Nat.cast_ne_zero.mpr (Nat.choose_pos (hβD j)).ne'
      symm
      exact mul_div_cancel₀ ((T (monomial α 1)).coeff β) hD_ne
    · have hnot : ∃ j₀ : J, D < β j₀ := by
        by_contra hall; push Not at hall; exact hβD hall
      obtain ⟨j₀, hj₀⟩ := hnot
      have hzero : (T (monomial α 1)).coeff β = 0 := by
        by_contra hc0
        have hmem : β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr ∈
            (boundedSymbol κ T).support := by
          rw [mem_support_iff, coeff_boundedSymbol_eq]
          have hinl : (β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr).comapDomain
              Sum.inl Sum.inl_injective.injOn = β := by
            ext j; simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
              Finsupp.mapDomain_of_notMem_range]
          have hinr : (β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr).comapDomain
              Sum.inr Sum.inr_injective.injOn = δ.mapDomain Sigma.fst := by
            ext i; simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
              Finsupp.mapDomain_of_notMem_range]
          rw [hinl, hinr]
          have hδ_le_κ : (δ.mapDomain Sigma.fst : I → ℕ) ≤ κ :=
            mapDomain_sigmaFst_le_of_le_one hδ1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ_le_κ h]
          have hprod_ne : (∏ i : I, ((κ i).choose (α i) : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by simp [α])).ne'
          exact mul_ne_zero hprod_ne hc0
        have hdeg : (β.mapDomain Sum.inl + (δ.mapDomain Sigma.fst).mapDomain Sum.inr).degree =
            D := by
          rw [Finsupp.degree_eq_weight_one]; exact hhom (mem_support_iff.mp hmem)
        have hle_j₀ : β j₀ ≤ D := by
          rw [← hdeg, map_add, degree_mapDomain_any, degree_mapDomain_any,
            Finsupp.degree_eq_sum]
          exact (Finset.single_le_sum (f := fun j ↦ β j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j₀)).trans (Nat.le_add_right _ _)
        omega
      have hfib_empty :
          (finsuppIic (fun _ : PolarizeIdx κ' ↦ 1)).filter
            (fun n : PolarizeIdx κ' →₀ ℕ ↦ n.mapDomain π = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hmap
        have hn1 := mem_finsuppIic.mp hn
        have hβj₀ : β j₀ ≤ D := by
          have h := Finsupp.ext_iff.mp hmap (Sum.inl j₀)
          rw [hpi_inl] at h
          have heq : β j₀ = ∑ r : Fin D, n ⟨Sum.inl j₀, Fin.cast (by simp [κ']) r⟩ := by
            simpa [β, Finsupp.comapDomain_apply] using h.symm
          rw [heq]
          exact (Finset.sum_le_sum fun r _ ↦
            hn1 ⟨Sum.inl j₀, Fin.cast (by simp [κ']) r⟩).trans (by simp)
        omega
      rw [hfib_empty, Finset.card_empty, Nat.cast_zero, zero_mul, hzero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ1]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ False.elim (hδ1 fun w ↦ ?_)
    obtain ⟨hn_le, hn_map⟩ := Finset.mem_filter.mp hn
    have hn1 := mem_finsuppIic.mp hn_le
    have h := Finsupp.ext_iff.mp hn_map (Sum.inr w)
    rw [hpi_inr] at h
    simp only [δ, Finsupp.comapDomain_apply]
    rw [← h]
    exact hn1 ⟨Sum.inr w.1, Fin.cast (by simp [κ']) w.2⟩

/-- **Brändén–Huh Bounded-Degree Operator-Symbol Theorem (Generalized Degree)**: let
$T : \mathbb{R}[x_i : i \in I] \to_{\mathbb{R}} \mathbb{R}[y_j : j \in J]$ be a linear operator
between polynomial rings over finite index sets $I, J$, and let $\kappa : I \to \mathbb{N}$ satisfy
$\sum_{i \in I} \kappa_i \le D + d$. If `boundedSymbol κ T` is Lorentzian of degree $D$ and
$f \in \mathbb{R}[x_i : i \in I]$ is Lorentzian of degree $d$ with `HasDegBound κ f`, then
$T(f)$ is Lorentzian of degree $D + d - \sum_{i \in I} \kappa_i$. -/
theorem IsLorentzian.map_of_boundedSymbol_of_le {I J : Type*} [Fintype I] [Fintype J]
    {κ : I → ℕ} {T : MvPolynomial I ℝ →ₗ[ℝ] MvPolynomial J ℝ} {D d : ℕ}
    (hT : (boundedSymbol κ T).IsLorentzian D) {f : MvPolynomial I ℝ} (hf : f.IsLorentzian d)
    (hb : HasDegBound κ f) (_hle : ∑ i : I, κ i ≤ D + d) :
    (T f).IsLorentzian (D + d - ∑ i : I, κ i) := by
  classical
  let Ttilde : MvPolynomial (PolarizeIdx κ) ℝ →ₗ[ℝ] MvPolynomial J ℝ :=
    T.comp (MvPolynomial.rename (Sigma.fst : PolarizeIdx κ → I)).toLinearMap
  let κ' : J ⊕ I → ℕ := Sum.elim (fun _ : J ↦ D) κ
  let π : PolarizeIdx κ' → J ⊕ PolarizeIdx κ := fun u ↦ match u with
    | ⟨Sum.inl j, _⟩ => Sum.inl j
    | ⟨Sum.inr i, r⟩ => Sum.inr ⟨i, r⟩
  have hsym_eq : boundedSymbol (fun _ : PolarizeIdx κ ↦ 1) Ttilde =
      MvPolynomial.rename π (MvPolynomial.polarize κ' (boundedSymbol κ T)) :=
    rename_polarize_boundedSymbol_eq T hT.isHomogeneous
  have hb_sym : HasDegBound (Sum.elim (fun _ : J ↦ D) κ) (boundedSymbol κ T) := by
    rw [hasDegBound_iff]
    intro m hm s
    rcases s with j | i
    · have hdeg : m.degree = D := by
        rw [Finsupp.degree_eq_weight_one]; exact hT.isHomogeneous (mem_support_iff.mp hm)
      rw [← hdeg, Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (Sum.inl j))
    · rw [mem_support_iff, boundedSymbol_def, coeff_sum] at hm
      obtain ⟨α, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [coeff_smul, smul_eq_mul] at hne
      have hne_mul : (MvPolynomial.rename (Sum.inl : J → J ⊕ I) (T (monomial α 1)) *
          MvPolynomial.rename (Sum.inr : I → J ⊕ I)
            (monomial (finsuppOfFun κ - α) 1)).coeff m ≠ 0 :=
        right_ne_zero_of_mul hne
      rw [coeff_mul] at hne_mul
      obtain ⟨pq, hpq, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_mul
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have hmul_ne' : ((MvPolynomial.rename (Sum.inl : J → J ⊕ I) (T (monomial α 1))).coeff pq.1 *
          (MvPolynomial.rename (Sum.inr : I → J ⊕ I)
            (monomial (finsuppOfFun κ - α) 1)).coeff pq.2 : ℝ) ≠ 0 := hmul_ne
      have hq_ne : (MvPolynomial.rename (Sum.inr : I → J ⊕ I)
          (monomial (finsuppOfFun κ - α) (1 : ℝ))).coeff pq.2 ≠ 0 :=
        fun h0 ↦ hmul_ne' (mul_eq_zero_of_right _ h0)
      have hp_ne : (MvPolynomial.rename (Sum.inl : J → J ⊕ I)
          (T (monomial α 1))).coeff pq.1 ≠ 0 :=
        fun h0 ↦ hmul_ne' (mul_eq_zero_of_left h0 _)
      have hp_inr : pq.1 (Sum.inr i) = 0 := by
        have hps : pq.1 ∈ (MvPolynomial.rename (Sum.inl : J → J ⊕ I)
            (T (monomial α 1))).support := mem_support_iff.mpr hp_ne
        have hps' := support_rename_of_injective (R := ℝ)
          (f := (Sum.inl : J → J ⊕ I)) Sum.inl_injective (p := T (monomial α 1))
        rw [hps', Finset.mem_image] at hps
        obtain ⟨x, _, hx⟩ := hps
        have hzero : (Finsupp.mapDomain (Sum.inl : J → J ⊕ I) x) (Sum.inr i) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        rw [← hx, hzero]
      rw [rename_monomial, coeff_monomial] at hq_ne
      split_ifs at hq_ne with hq_eq
      · rw [← hadd, Finsupp.add_apply, hp_inr, zero_add, ← hq_eq,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.tsub_apply,
          finsuppOfFun_apply]
        simp [Sum.elim]
      · exact False.elim (hq_ne rfl)
  have hTtilde : (boundedSymbol (fun _ : PolarizeIdx κ ↦ 1) Ttilde).IsLorentzian D := by
    rw [hsym_eq]
    exact (hT.polarize (Sum.elim (fun _ : J ↦ D) κ) hb_sym).rename _
  have hpol_f := hf.polarize κ hb
  have hpol_b := hasDegBound_one_polarize κ f
  have hcard : Fintype.card (PolarizeIdx κ) = ∑ i : I, κ i := card_polarizeIdx κ
  have hres := isLorentzian_of_hasDegBound_one_boundedSymbol hTtilde hpol_f hpol_b
  have hTf : Ttilde (MvPolynomial.polarize κ f) = T f := by
    simp only [Ttilde, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [rename_sigmaFst_polarize hb]
  rwa [hTf, hcard] at hres

/-- **Brändén–Huh Bounded-Degree Operator-Symbol Theorem (Degree-Preserving Form)**: if
`boundedSymbol κ T` is Lorentzian of degree $\sum_{i \in I} \kappa_i$, then $T$ maps every
$\kappa$-bounded degree-$d$ Lorentzian polynomial $f$ to a degree-$d$ Lorentzian polynomial. -/
theorem IsLorentzian.map_of_boundedSymbol {I J : Type*} [Fintype I] [Fintype J]
    {κ : I → ℕ} {T : MvPolynomial I ℝ →ₗ[ℝ] MvPolynomial J ℝ}
    (hT : (boundedSymbol κ T).IsLorentzian (∑ i : I, κ i)) {d : ℕ} {f : MvPolynomial I ℝ}
    (hf : f.IsLorentzian d) (hb : HasDegBound κ f) :
    (T f).IsLorentzian d := by
  have h := IsLorentzian.map_of_boundedSymbol_of_le hT hf hb (Nat.le_add_right _ _)
  simpa [Nat.add_sub_cancel_left] using h

end BoundedSymbol
end MvPolynomial
