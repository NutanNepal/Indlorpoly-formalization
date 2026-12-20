module

public import IndLorPoly.BaseExchange
public import IndLorPoly.SymbolBase
public import IndLorPoly.SymbolSupport_verified
public import IndLorPoly.MainTheorem_verified
public import IndLorPoly.Vendor.LorentzianLogConcave
public import IndLorPoly.Vendor.LorentzianTruncation

/-! # Lorentzianity of the symbol and the elementary symmetric polynomial

The symbol is κ! times the exponential generating polynomial of the integer
bases of its rank function. The elementary symmetric polynomial uses the
same criterion on the squarefree part of the degree-r simplex.
-/

@[expose] public section

open MvPolynomial Finset

namespace IndLorPoly

variable {m n : ℕ}

namespace Symbol

open Theorem22Core

theorem mem_support_iff_inBase (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ)
    (a : (Fin n ⊕ Fin m) →₀ ℕ) :
    a ∈ (symbolIS S κ).support ↔ HallRado.InBase (symbolRank S κ) a := by
  rw [support_symbolIS, Finset.mem_image]
  have he (p : (Fin n → ℕ) × (Fin m → ℕ)) :
      ⇑(pairExponent p) = Sum.elim p.1 p.2 := by
    funext v
    cases v <;> simp [pairExponent_inl, pairExponent_inr]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [he]
    exact (mem_symLattice_iff_inBase S κ p).mp hp
  · intro ha
    let p := (fun j => a (Sum.inl j), fun i => a (Sum.inr i))
    have heq : pairExponent p = a := by
      ext v
      cases v <;> simp [p, pairExponent_inl, pairExponent_inr]
    refine ⟨p, (mem_symLattice_iff_inBase S κ p).mpr ?_, heq⟩
    rw [← he, heq]
    exact ha

theorem symbolIS_eq_smul_expGenPoly (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    symbolIS S κ = vecFact κ • expGenPoly (symbolIS S κ).support := by
  rw [support_symbolIS, expGenPoly, Finset.sum_image pairExponent_injective.injOn,
    Finset.smul_sum, symbolIS_eq_sum_monomial]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type]
  simp only [pairExponent_inl, pairExponent_inr, symbolEGFCoeff, vecFact]

theorem isLorentzian_symbolIS (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    (symbolIS S κ).IsLorentzian (∑ i, κ i) := by
  have hM : IsMConvex ((symbolIS S κ).support : Set ((Fin n ⊕ Fin m) →₀ ℕ)) := by
    have hset : ((symbolIS S κ).support : Set ((Fin n ⊕ Fin m) →₀ ℕ)) =
        {a : (Fin n ⊕ Fin m) →₀ ℕ | HallRado.InBase (symbolRank S κ) a} :=
      Set.ext (mem_support_iff_inBase S κ)
    rw [hset]
    exact (symbolRank_isPolyRank S κ).isMConvex_inBase
  have hd : ∀ a ∈ (symbolIS S κ).support, a.degree = ∑ i, κ i := by
    intro a ha
    have hid (i : Fin m) : fiber id i = {i} := by ext; simp [fiber]
    rw [Finsupp.degree_eq_sum, ((mem_support_iff_inBase S κ a).mp ha).2,
      symbolRank, HallRado.inducedRank, neighborhoods_cover, directSumUniformRank_univ]
    simp [fiberTarget, hid]
  rw [symbolIS_eq_smul_expGenPoly]
  exact (isLorentzian_expGenPoly (K := ℝ) hM hd).smul_of_nonneg (vecFact_pos κ).le

end Symbol

theorem isLorentzian_elementary (m r : ℕ) : (elementary m r).IsLorentzian r := by
  let J := (univ.filter fun B : Finset (Fin m) => B.card = r).image indFinsupp
  have hJ : (J : Set (Fin m →₀ ℕ)) =
      {a ∈ {a : Fin m →₀ ℕ | a.degree = r} | ∀ i, a i ≤ 1} := by
    ext a
    change a ∈ J ↔ a.degree = r ∧ Squarefree a
    simp only [J, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨by rw [Finsupp.degree_eq_sum, sum_indFinsupp, hB], squarefree_indFinsupp B⟩
    · rintro ⟨hd, hs⟩
      have he := eq_indFinsupp_support a hs
      refine ⟨a.support, ?_, he.symm⟩
      rw [he, Finsupp.degree_eq_sum, sum_indFinsupp] at hd
      exact hd
  have hM : IsMConvex (J : Set (Fin m →₀ ℕ)) := by
    rw [hJ]
    exact (isMConvex_degree_eq r).upperTrunc (fun _ => 1)
  have hd : ∀ a ∈ J, a.degree = r := by
    intro a ha
    change a ∈ (J : Set (Fin m →₀ ℕ)) at ha
    rw [hJ] at ha
    exact ha.1
  have he : elementary m r = expGenPoly J := by
    have hinj : Function.Injective (@indFinsupp m) := fun _ _ h => indFinsupp_eq_iff.mp h
    unfold J
    rw [elementary, expGenPoly, Finset.sum_image hinj.injOn]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp)]
    change _ = monomial _ (vecFact (fun i => indFinsupp B i))⁻¹
    rw [vecFact_indFinsupp, inv_one]
  rw [he]
  exact isLorentzian_expGenPoly hM hd

theorem isLorentzian_maf {d : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsLorentzian d) :
    (maf n f).IsLorentzian d := by
  have he : maf n f = upperTrunc (fun _ => 1) f := by
    ext a
    rw [coeff_maf, coeff_upperTrunc]
    by_cases h : ∀ i, a i ≤ 1 <;> simp [Squarefree, h]
  rw [he]
  exact hf.upperTrunc _

end IndLorPoly
