/- Adapted from Google DeepMind, formal-papers, PaperLib/Combinatorics/MatroidHodge/LorentzianLogConcave.lean.
   Apache-2.0. Imports and scope adjusted for IndLorPoly. See Vendor/README.md. -/
module

public import IndLorPoly.Vendor.LorentzianSupport

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace MvPolynomial

/-! ### 1. Exponential Generating Polynomials of M-Convex Sets -/

section ExpGenPoly

/-- The exponential generating polynomial $\sum_{m \in J} \frac{1}{m!} x^m \in K[x_i : i \in I]$
associated to a finite multi-index set $J \subseteq (I \to_0 \mathbb{N})$. -/
noncomputable def expGenPoly {I K : Type*} [Field K] (J : Finset (I →₀ ℕ)) : MvPolynomial I K :=
  ∑ m ∈ J, monomial m ((m.prod fun _ k ↦ (k.factorial : K))⁻¹)

/-- Definitional unfolding of `MvPolynomial.expGenPoly`. -/
lemma expGenPoly_def {I K : Type*} [Field K] (J : Finset (I →₀ ℕ)) :
    expGenPoly (K := K) J = ∑ m ∈ J, monomial m ((m.prod fun _ k ↦ (k.factorial : K))⁻¹) := rfl

private lemma factorial_prod_ne_zero {I K : Type*} [Field K] [CharZero K] (m : I →₀ ℕ) :
    (m.prod fun _ k ↦ (k.factorial : K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma factorial_prod_pos {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : I →₀ ℕ) : (0 : K) < m.prod fun _ k ↦ (k.factorial : K) :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

private lemma factorial_prod_add_single {I K : Type*} [Field K] (m : I →₀ ℕ) (i : I) :
    ((m + Finsupp.single i 1).prod fun _ k ↦ (k.factorial : K)) =
      (m.prod fun _ k ↦ (k.factorial : K)) * ((m i : K) + 1) := by
  classical
  let s : Finset I := m.support ∪ {i}
  have hmem : i ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self i)
  have h1 : (m + Finsupp.single i 1).prod (fun _ k ↦ (k.factorial : K)) =
      ∏ v ∈ s, (((m + Finsupp.single i 1 : I →₀ ℕ) v).factorial : K) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_single_subset))
      _ (fun _ _ ↦ by simp)
  have h2 : (m.prod fun _ k ↦ (k.factorial : K)) = ∏ v ∈ s, ((m v).factorial : K) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ by simp)
  rw [h1, h2, ← Finset.mul_prod_erase s _ hmem, ← Finset.mul_prod_erase s _ hmem]
  have hrest : ∏ v ∈ s.erase i, (((m + Finsupp.single i 1 : I →₀ ℕ) v).factorial : K) =
      ∏ v ∈ s.erase i, ((m v).factorial : K) :=
    Finset.prod_congr rfl fun v hv ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hv), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]; push_cast; ring

/-- Coefficient extraction for `MvPolynomial.expGenPoly`. -/
@[simp, grind =]
theorem coeff_expGenPoly {I K : Type*} [Field K] [DecidableEq I] (J : Finset (I →₀ ℕ))
    (m : I →₀ ℕ) :
    (expGenPoly (K := K) J).coeff m =
      if m ∈ J then (m.prod fun _ k ↦ (k.factorial : K))⁻¹ else 0 := by
  rw [expGenPoly_def, coeff_sum]; simp_rw [coeff_monomial]
  by_cases hm : m ∈ J
  · rw [Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hm h)]; simp [hm]
  · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ m from fun h ↦ hm (h ▸ hb)]]; simp [hm]

/-- In characteristic zero, the support of `expGenPoly J` is `J`. -/
@[simp, grind =]
theorem support_expGenPoly {I K : Type*} [Field K] [CharZero K] (J : Finset (I →₀ ℕ)) :
    (expGenPoly (K := K) J).support = J := by
  classical
  ext m; rw [mem_support_iff, coeff_expGenPoly]
  split_ifs with hm
  · exact iff_of_true (inv_ne_zero (factorial_prod_ne_zero m)) hm
  · exact iff_of_false (by simp) hm

/-- If every multi-index in $J$ has degree $d$, then `expGenPoly J` is homogeneous of degree $d$. -/
theorem isHomogeneous_expGenPoly {I K : Type*} [Field K] {J : Finset (I →₀ ℕ)} {d : ℕ}
    (hdeg : ∀ m ∈ J, m.degree = d) : (expGenPoly (K := K) J).IsHomogeneous d := by
  rw [expGenPoly_def, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun m hm ↦ (mem_homogeneousSubmodule d _).mpr
    (isHomogeneous_monomial _ (hdeg m hm))

/-- Every coefficient of `expGenPoly J` over a linearly ordered field is nonnegative. -/
theorem coeff_expGenPoly_nonneg {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (J : Finset (I →₀ ℕ)) (m : I →₀ ℕ) : 0 ≤ (expGenPoly (K := K) J).coeff m := by
  classical
  rw [coeff_expGenPoly]; split_ifs
  · exact (inv_pos.mpr (factorial_prod_pos m)).le
  · exact le_rfl

/-- Partial differentiation shifts the index set of `expGenPoly J` by subtracting $e_i$. -/
theorem pderiv_expGenPoly {I K : Type*} [Field K] [CharZero K] [DecidableEq I]
    (J : Finset (I →₀ ℕ)) (i : I) :
    MvPolynomial.pderiv i (expGenPoly (K := K) J) =
      expGenPoly ((J.filter fun m ↦ 0 < m i).image fun m ↦ m - Finsupp.single i 1) := by
  ext m; rw [coeff_pderiv, coeff_expGenPoly, coeff_expGenPoly]
  have hmem : m ∈ (J.filter fun n ↦ 0 < n i).image (fun n ↦ n - Finsupp.single i 1) ↔
      m + Finsupp.single i 1 ∈ J := by
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨n, ⟨hnJ, hni⟩, hne⟩ ↦ hne ▸ (tsub_add_cancel_of_le
        (show Finsupp.single i 1 ≤ n from Finsupp.single_le_iff.mpr hni)).symm ▸ hnJ,
      fun hmJ ↦ ⟨m + Finsupp.single i 1, ⟨hmJ, by simp⟩, add_tsub_cancel_right m _⟩⟩
  by_cases hm : m + Finsupp.single i 1 ∈ J
  · simp only [hm, hmem.mpr hm, ↓reduceIte]
    rw [factorial_prod_add_single, mul_inv, mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (m i)), mul_one]
  · simp [hm, mt hmem.mp hm]

private lemma scalarHessian_expGenPoly_apply {I K : Type*} [Field K] [CharZero K] [DecidableEq I]
    (J : Finset (I →₀ ℕ)) (i j : I) :
    scalarHessian (expGenPoly (K := K) J) i j =
      if Finsupp.single i 1 + Finsupp.single j 1 ∈ J then 1 else 0 := by
  rw [scalarHessian_apply, constantCoeff_eq, coeff_pderiv, coeff_pderiv, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one, coeff_expGenPoly]
  split_ifs with hmem
  · have hfac : ((Finsupp.single i 1 + Finsupp.single j 1).prod fun _ k ↦ (k.factorial : K)) =
        (((Finsupp.single i 1 : I →₀ ℕ) j : ℕ) : K) + 1 := by
      rw [factorial_prod_add_single, Finsupp.prod_single_index (by simp),
        Nat.factorial_one, Nat.cast_one, one_mul]
    have hne : (((Finsupp.single i 1 : I →₀ ℕ) j : ℕ) : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((Finsupp.single i 1 : I →₀ ℕ) j)
    rw [hfac, inv_mul_cancel₀ hne]
  · simp

private lemma mconvex_deg2_nonedge_trans {I : Type*} {J : Finset (I →₀ ℕ)}
    (hM : IsMConvex (J : Set (I →₀ ℕ))) {i j k v : I}
    (hv : Finsupp.single j 1 + Finsupp.single v 1 ∈ J)
    (hij : Finsupp.single i 1 + Finsupp.single j 1 ∉ J)
    (hjk : Finsupp.single j 1 + Finsupp.single k 1 ∉ J) :
    Finsupp.single i 1 + Finsupp.single k 1 ∉ J := by
  intro hik
  have hvi : i ≠ v := fun h ↦ hij (by rw [add_comm, h]; exact hv)
  have hvk : k ≠ v := fun h ↦ hjk (h ▸ hv)
  have hlt : (Finsupp.single i 1 + Finsupp.single k 1 : I →₀ ℕ) v <
      (Finsupp.single j 1 + Finsupp.single v 1 : I →₀ ℕ) v := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hvi.symm,
      Finsupp.single_eq_of_ne hvk.symm, Finsupp.single_eq_same]; omega
  obtain ⟨r, hr_lt, hr_mem⟩ := hM _ (Finset.mem_coe.mpr hv) _ (Finset.mem_coe.mpr hik) v hlt
  rw [add_tsub_cancel_right] at hr_mem
  have hr_pos : 0 < (Finsupp.single i 1 + Finsupp.single k 1 : I →₀ ℕ) r :=
    lt_of_le_of_lt (Nat.zero_le _) hr_lt
  have hr_cases : r = i ∨ r = k := by
    by_contra hne; push Not at hne
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.1,
      Finsupp.single_eq_of_ne hne.2] at hr_pos; omega
  rcases hr_cases with rfl | rfl
  · exact hij (add_comm (Finsupp.single j 1) _ ▸ Finset.mem_coe.mp hr_mem)
  · exact hjk (Finset.mem_coe.mp hr_mem)

private lemma mconvex_deg2_diag_complete {I : Type*} {J : Finset (I →₀ ℕ)}
    (hM : IsMConvex (J : Set (I →₀ ℕ))) {i j v : I}
    (hv : Finsupp.single j 1 + Finsupp.single v 1 ∈ J)
    (hii : Finsupp.single i 1 + Finsupp.single i 1 ∈ J) :
    Finsupp.single i 1 + Finsupp.single j 1 ∈ J := by
  by_contra hij
  have hvi : i ≠ v := fun h ↦ hij (by rw [add_comm, h]; exact hv)
  have hlt : (Finsupp.single i 1 + Finsupp.single i 1 : I →₀ ℕ) v <
      (Finsupp.single j 1 + Finsupp.single v 1 : I →₀ ℕ) v := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hvi.symm,
      Finsupp.single_eq_same]; omega
  obtain ⟨r, hr_lt, hr_mem⟩ := hM _ (Finset.mem_coe.mpr hv) _ (Finset.mem_coe.mpr hii) v hlt
  have hri : r = i := by
    by_contra hne
    have hp : 0 < (Finsupp.single i 1 + Finsupp.single i 1 : I →₀ ℕ) r :=
      lt_of_le_of_lt (Nat.zero_le _) hr_lt
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] at hp; omega
  subst hri; rw [add_tsub_cancel_right, add_comm] at hr_mem
  exact hij (Finset.mem_coe.mp hr_mem)

private lemma hasLorentzianSignature_scalarHessian_expGenPoly_two {I K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] {J : Finset (I →₀ ℕ)}
    (hM : IsMConvex (J : Set (I →₀ ℕ))) :
    (scalarHessian (expGenPoly (K := K) J)).HasLorentzianSignature := by
  classical
  let H : Matrix I I K := scalarHessian (expGenPoly (K := K) J)
  have hH_entry : ∀ i j : I, H i j = if Finsupp.single i 1 + Finsupp.single j 1 ∈ J then 1 else 0 :=
    fun i j ↦ scalarHessian_expGenPoly_apply J i j
  let U : Finset I :=
    Finset.univ.filter fun i ↦ ∃ j : I, Finsupp.single i 1 + Finsupp.single j 1 ∈ J
  have hU_mem : ∀ {i j : I}, Finsupp.single i 1 + Finsupp.single j 1 ∈ J → i ∈ U ∧ j ∈ U :=
    fun hij ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, add_comm (Finsupp.single _ 1) _ ▸ hij⟩⟩
  let R : I → I → Prop := fun i j ↦ i = j ∨ Finsupp.single i 1 + Finsupp.single j 1 ∉ J
  have hR_symm : ∀ {i j}, R i j → R j i := fun {i j} h ↦
    h.elim (fun e ↦ Or.inl e.symm)
      (fun hn ↦ Or.inr fun h' ↦ hn (add_comm (Finsupp.single j 1) _ ▸ h'))
  have hR_trans : ∀ {i j k}, j ∈ U → R i j → R j k → R i k := fun hjU hij hjk ↦ by
    rcases hij with rfl | hij_not
    · exact hjk
    · rcases hjk with rfl | hjk_not
      · exact Or.inr hij_not
      · obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hjU).2
        exact Or.inr (mconvex_deg2_nonedge_trans hM hv hij_not hjk_not)
  let cl : I → Finset I := fun i ↦ U.filter fun j ↦ R i j
  have hcl_eq : ∀ {i j}, i ∈ U → j ∈ U → (cl i = cl j ↔ R i j) := fun {i j} hiU hjU ↦
    ⟨fun heq ↦ (Finset.mem_filter.mp (show j ∈ cl i by
        rw [heq]; exact Finset.mem_filter.mpr ⟨hjU, Or.inl rfl⟩)).2,
      fun hRij ↦ by
        ext k; simp only [cl, Finset.mem_filter]
        exact ⟨fun ⟨hkU, h⟩ ↦ ⟨hkU, hR_trans hiU (hR_symm hRij) h⟩,
          fun ⟨hkU, h⟩ ↦ ⟨hkU, hR_trans hjU hRij h⟩⟩⟩
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  refine ⟨LinearMap.mk ⟨fun x ↦ ∑ i ∈ U, x i, fun _ _ ↦ Finset.sum_add_distrib⟩
    (fun _ _ ↦ by simp [Finset.mul_sum]), fun x hx ↦ ?_⟩
  have hsumU : ∑ i ∈ U, x i = 0 := hx
  have hquad_U : H.toQuadraticForm' x = ∑ i ∈ U, ∑ j ∈ U, x i * (H i j * x j) := by
    rw [Matrix.toQuadraticForm'_apply, dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset (Finset.subset_univ U)
        fun j _ hjU ↦ by
          have hnot : Finsupp.single i 1 + Finsupp.single j 1 ∉ J := fun h ↦ hjU (hU_mem h).2
          simp [hH_entry, hnot]).symm
    · exact fun i _ hiU ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hnot : Finsupp.single i 1 + Finsupp.single j 1 ∉ J := fun h ↦ hiU (hU_mem h).1
        simp [hH_entry, hnot]
  have hsplit : ∀ i ∈ U, ∀ j ∈ U, x i * (H i j * x j) = x i * x j -
      (if cl i = cl j ∧ 2 ≤ (cl i).card then x i * x j else 0) -
      (if i = j ∧ (cl i).card = 1 ∧ Finsupp.single i 1 + Finsupp.single i 1 ∉ J then
        x i * x j else 0) := fun i hiU j hjU ↦ by
    rw [hH_entry]
    by_cases hcl : cl i = cl j
    · have hi_mem : i ∈ cl i := Finset.mem_filter.mpr ⟨hiU, Or.inl rfl⟩
      have hcard_pos : 1 ≤ (cl i).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
      by_cases h2 : 2 ≤ (cl i).card
      · have hnot1 : (cl i).card ≠ 1 := by omega
        have hnotJ : Finsupp.single i 1 + Finsupp.single j 1 ∉ J := by
          rcases eq_or_ne i j with rfl | hne
          · obtain ⟨k, hk_mem, hki⟩ := Finset.exists_mem_ne (by omega : 1 < (cl i).card) i
            obtain ⟨hkU, hRik⟩ := Finset.mem_filter.mp hk_mem
            obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hkU).2
            exact fun hii ↦ hRik.resolve_left hki.symm (mconvex_deg2_diag_complete hM hv hii)
          · exact ((hcl_eq hiU hjU).mp hcl).resolve_left hne
        simp only [h2, hnot1, hnotJ, ↓reduceIte, and_true, false_and, and_false, zero_mul, mul_zero]
        simp [hcl]
      · have h1 : (cl i).card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have hij : i = j := (Finset.mem_singleton.mp (ha ▸ hi_mem)).trans
          (Finset.mem_singleton.mp (ha ▸ hcl ▸ Finset.mem_filter.mpr ⟨hjU, Or.inl rfl⟩)).symm
        subst hij; by_cases hii : Finsupp.single i 1 + Finsupp.single i 1 ∈ J <;> simp [h1, hii]
    · have hnotR : ¬ R i j := mt (hcl_eq hiU hjU).mpr hcl
      have hij : i ≠ j := fun h ↦ hnotR (Or.inl h)
      have hmemJ : Finsupp.single i 1 + Finsupp.single j 1 ∈ J := by_contra fun h ↦ hnotR (Or.inr h)
      simp [hcl, hij, hmemJ]
  have hsum_big : 0 ≤ ∑ i ∈ U, ∑ j ∈ U,
      if cl i = cl j ∧ 2 ≤ (cl i).card then x i * x j else 0 := by
    have hinner : ∀ i ∈ U,
        (∑ j ∈ U, if cl i = cl j ∧ 2 ≤ (cl i).card then x i * x j else 0) =
          if 2 ≤ (cl i).card then x i * ∑ j ∈ cl i, x j else 0 := fun i hiU ↦ by
      by_cases h2 : 2 ≤ (cl i).card
      · simp only [h2, and_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [cl, Finset.mem_filter]
        exact ⟨fun ⟨hjU, h⟩ ↦ ⟨hjU, (hcl_eq hiU hjU).mp h⟩,
          fun ⟨hjU, h⟩ ↦ ⟨hjU, (hcl_eq hiU hjU).mpr h⟩⟩
      · simp [h2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_fiberwise_of_maps_to (g := cl)
      (fun i hi ↦ Finset.mem_image_of_mem cl hi)]
    refine Finset.sum_nonneg fun C hC ↦ ?_
    obtain ⟨i₀, hi₀U, rfl⟩ := Finset.mem_image.mp hC
    have hfib : U.filter (fun i ↦ cl i = cl i₀) = cl i₀ := by
      ext i; simp only [cl, Finset.mem_filter]
      exact ⟨fun ⟨hiU, h⟩ ↦ ⟨hiU, hR_symm ((hcl_eq hiU hi₀U).mp h)⟩,
        fun ⟨hiU, h⟩ ↦ ⟨hiU, (hcl_eq hiU hi₀U).mpr (hR_symm h)⟩⟩
    rw [hfib]
    have hcl_mem : ∀ i ∈ cl i₀, cl i = cl i₀ := fun i hi ↦
      (hcl_eq (Finset.mem_filter.mp hi).1 hi₀U).mpr (hR_symm (Finset.mem_filter.mp hi).2)
    by_cases h2 : 2 ≤ (cl i₀).card
    · have heq : ∑ i ∈ cl i₀, (if 2 ≤ (cl i).card then x i * ∑ j ∈ cl i, x j else 0) =
          (∑ i ∈ cl i₀, x i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hcl_mem i hi, h2]
      rw [heq]; exact sq_nonneg _
    · rw [Finset.sum_eq_zero fun i hi ↦ by simp [hcl_mem i hi, h2]]
  have hsum_sing : 0 ≤ ∑ i ∈ U, ∑ j ∈ U,
      if i = j ∧ (cl i).card = 1 ∧ Finsupp.single i 1 + Finsupp.single i 1 ∉ J then
        x i * x j else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs with h <;> [exact h.1 ▸ mul_self_nonneg _; exact le_rfl]
  have hsum_all : ∑ i ∈ U, ∑ j ∈ U, x i * x j = 0 := by
    simp_rw [← Finset.mul_sum, hsumU, mul_zero, Finset.sum_const_zero]
  rw [hquad_U, Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hsplit i hi j hj]
  simp_rw [Finset.sum_sub_distrib]; linarith

/-- **Brändén–Huh Theorem for Exponential Generating Polynomials of M-Convex Sets**: for any finite
$\mathrm{M}$-convex set $J \subseteq (I \to_0 \mathbb{N})$ of uniform degree $d$ over a finite
index set $I$ and any linearly ordered field $K$, the exponential generating polynomial
$\sum_{m \in J} \frac{1}{m!} x^m \in K[x_i : i \in I]$ is Lorentzian of degree $d$. -/
theorem isLorentzian_expGenPoly {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {J : Finset (I →₀ ℕ)} {d : ℕ} (hM : IsMConvex (J : Set (I →₀ ℕ)))
    (hdeg : ∀ m ∈ J, m.degree = d) :
    (expGenPoly (K := K) J).IsLorentzian d := by
  classical
  induction d generalizing J with
  | zero =>
    exact isLorentzian_zero_iff.mpr ⟨isHomogeneous_expGenPoly hdeg, coeff_expGenPoly_nonneg J⟩
  | succ d ih =>
    rcases d with _ | _ | d
    · exact isLorentzian_one_iff.mpr ⟨isHomogeneous_expGenPoly hdeg, coeff_expGenPoly_nonneg J⟩
    · refine isLorentzian_two_iff.mpr ⟨isHomogeneous_expGenPoly hdeg, coeff_expGenPoly_nonneg J,
        hasLorentzianSignature_scalarHessian_expGenPoly_two hM, by rwa [support_expGenPoly]⟩
    · have hM_supp : IsMConvex ((expGenPoly (K := K) J).support : Set (I →₀ ℕ)) := by
        rwa [support_expGenPoly]
      refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨isHomogeneous_expGenPoly hdeg, hM_supp, fun i ↦ ?_⟩
      rw [pderiv_expGenPoly]
      let Ji := (J.filter fun m ↦ 0 < m i).image fun m ↦ m - Finsupp.single i 1
      have hMi : IsMConvex (Ji : Set (I →₀ ℕ)) := by
        have h1 := hM_supp.pderiv (R := K) i
        rwa [pderiv_expGenPoly, support_expGenPoly] at h1
      refine ih hMi fun m hm ↦ ?_
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hnJ, hni⟩ := Finset.mem_filter.mp hn
      have h := congr_arg Finsupp.degree
        (tsub_add_cancel_of_le (show Finsupp.single i 1 ≤ n from Finsupp.single_le_iff.mpr hni))
      rw [map_add, Finsupp.degree_single, hdeg n hnJ] at h; omega

end ExpGenPoly
end MvPolynomial
