/- Adapted from Google DeepMind, formal-papers, PaperLib/Combinatorics/MatroidHodge/LorentzianPolynomial.lean.
   Apache-2.0. Imports and scope adjusted for IndLorPoly. See Vendor/README.md. -/
module

public import Mathlib
public import IndLorPoly.Vendor.TauCeti.LinearAlgebra.Matrix.Signature
public import IndLorPoly.Vendor.TauCeti.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

open Finset QuadraticMap

/-! ### 1. Lorentzian Quadratic Forms and Symmetric Matrices -/

namespace QuadraticForm

/-- A quadratic form $Q$ has Lorentzian signature bound if $\mathrm{sig}_+(Q) \le 1$. -/
def HasLorentzianBound {K V : Type*} [CommRing K] [LinearOrder K] [AddCommGroup V] [Module K V]
    (Q : _root_.QuadraticForm K V) : Prop := sigPos Q ≤ 1

/-- Definitional unfolding of `QuadraticForm.HasLorentzianBound`. -/
lemma hasLorentzianBound_def {K V : Type*} [CommRing K] [LinearOrder K] [AddCommGroup V]
    [Module K V] (Q : _root_.QuadraticForm K V) : Q.HasLorentzianBound = (sigPos Q ≤ 1) := rfl

/-- Characterization of `QuadraticForm.HasLorentzianBound` as $\mathrm{sig}_+(Q) \le 1$. -/
@[simp, grind =]
lemma hasLorentzianBound_iff {K V : Type*} [CommRing K] [LinearOrder K] [AddCommGroup V]
    [Module K V] {Q : _root_.QuadraticForm K V} : Q.HasLorentzianBound ↔ sigPos Q ≤ 1 := Iff.rfl

section Criteria
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- **Codimension-One Negative-Semidefinite Hyperplane Criterion**: on a finite-dimensional vector
space $V$ over a linearly ordered field $K$, $\mathrm{sig}_+(Q) \le 1$ holds iff $Q$ is nonpositive
on the kernel of some linear functional $\varphi : V \to_K K$. -/
theorem hasLorentzianBound_iff_exists_ker {Q : _root_.QuadraticForm K V} :
    Q.HasLorentzianBound ↔ ∃ φ : V →ₗ[K] K, ∀ w ∈ LinearMap.ker φ, Q w ≤ 0 := by
  classical
  rw [hasLorentzianBound_iff]; refine ⟨fun hle ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hcard : {i : Fin (Module.finrank K V) | 0 < w i}.ncard ≤ 1 := by
      rwa [← QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
    by_cases hne : {i : Fin (Module.finrank K V) | 0 < w i}.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have honly : ∀ i, 0 < w i → i = i₀ := fun i hi ↦ by
        by_contra hne_i
        have hsub : ({i, i₀} : Set _) ⊆ {j | 0 < w j} := by rintro x (rfl | rfl) <;> assumption
        have h2 := (Set.ncard_pair hne_i).symm.trans_le (Set.ncard_le_ncard hsub); omega
      refine ⟨(LinearMap.proj i₀).comp e.toLinearEquiv.toLinearMap, fun v hv ↦ ?_⟩
      rw [← e.map_app, weightedSumSquares_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; have hv0 : e v i = 0 := hv; simp [hv0]
      · exact smul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun hp ↦ hi (honly i hp))
          (mul_self_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; refine ⟨0, fun v _ ↦ ?_⟩
      rw [← e.map_app, weightedSumSquares_apply]
      exact Finset.sum_nonpos fun i _ ↦ smul_nonpos_of_nonpos_of_nonneg
        (not_lt.mp fun hp ↦ Set.notMem_empty i (hne ▸ hp)) (mul_self_nonneg _)
  · have hdim := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank K (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    have hsig := QuadraticForm.sigPos_add_finrank_le_of_nonpos hφ; omega

/-- **Codimension-One Negative-Semidefinite Subspace Criterion**: on a finite-dimensional vector
space $V$ over a linearly ordered field $K$, $\mathrm{sig}_+(Q) \le 1$ holds iff there exists a
subspace $W \le V$ with $\dim_K(V) \le \dim_K(W) + 1$ on which $Q$ is nonpositive. -/
theorem hasLorentzianBound_iff_exists_submodule {Q : _root_.QuadraticForm K V} :
    Q.HasLorentzianBound ↔
      ∃ W : Submodule K V, Module.finrank K V ≤ Module.finrank K W + 1 ∧ ∀ w ∈ W, Q w ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨W, hdim, hW⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := hasLorentzianBound_iff_exists_ker.mp h
    have hd := LinearMap.finrank_range_add_finrank_ker φ
    have hr : Module.finrank K (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    exact ⟨LinearMap.ker φ, by omega, hφ⟩
  · rw [hasLorentzianBound_iff]
    have hsig := QuadraticForm.sigPos_add_finrank_le_of_nonpos hW; omega

private lemma one_le_sigPos_of_pos (Q : _root_.QuadraticForm K V) {v₀ : V} (hv₀ : 0 < Q v₀) :
    1 ≤ sigPos Q := by
  have hv0_ne : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  rw [← finrank_span_singleton (K := K) hv0_ne]
  refine le_sigPos_of_posDef Q fun ⟨x, hx⟩ hx0 ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hc : c ≠ 0 := by rintro rfl; exact hx0 (by simp)
  rw [QuadraticMap.restrict_apply, Q.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.mpr hc) hv₀

/-- If $Q(v_0) > 0$ and $Q$ is nonpositive on $(K v_0)^\perp$, then $\mathrm{sig}_+(Q) = 1$. -/
theorem sigPos_eq_one_of_pos_of_nonpos_orthogonal {Q : _root_.QuadraticForm K V} {v₀ : V}
    (hv₀ : 0 < Q v₀)
    (horth : ∀ w ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (K ∙ v₀), Q w ≤ 0) :
    sigPos Q = 1 := by
  have hunit : IsUnit (Q.polarBilin v₀ v₀) := by
    rw [polarBilin_apply_apply, polar_self, two_nsmul]; exact (add_pos hv₀ hv₀).ne'.isUnit
  have hcompl := LinearMap.BilinForm.isCompl_span_singleton_orthogonal_of_isUnit
    Q.polarBilin v₀ hunit
  have hv0_ne : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos horth
  have hge := one_le_sigPos_of_pos Q hv₀
  rw [finrank_span_singleton hv0_ne] at hdim; omega
end Criteria

/-- Non-vacuity witness for `QuadraticForm.HasLorentzianBound` on a nontrivial carrier. -/
theorem exists_nontrivial_hasLorentzianBound :
    ∃ Q : _root_.QuadraticForm ℚ (Fin 2 → ℚ), Nontrivial (Fin 2 → ℚ) ∧ Q.HasLorentzianBound :=
  ⟨0, inferInstance, hasLorentzianBound_iff.mpr <|
    ((forall_nonpos_iff_sigPos_eq_zero _).mp fun _ ↦ le_rfl).trans_le (Nat.zero_le 1)⟩

/-- Non-tautology witness for `QuadraticForm.HasLorentzianBound` on a nontrivial carrier. -/
theorem exists_nontrivial_not_hasLorentzianBound :
    ∃ Q : _root_.QuadraticForm ℚ (Fin 2 → ℚ), Nontrivial (Fin 2 → ℚ) ∧ ¬ Q.HasLorentzianBound := by
  refine ⟨weightedSumSquares ℚ (fun _ : Fin 2 ↦ (1 : ℚ)), inferInstance, ?_⟩
  rw [hasLorentzianBound_iff, sigPos_weightedSumSquares,
    show ({i : Fin 2 | 0 < (1 : ℚ)} : Set (Fin 2)) = Set.univ by ext; simp,
    Set.ncard_univ, Nat.card_fin]; decide
end QuadraticForm

namespace Matrix
section LorentzianSignature
variable {K I : Type*} [Field K] [LinearOrder K] [Fintype I]
/-- A square matrix $H \in M_I(K)$ has Lorentzian signature bound if $\mathrm{sig}_+(Q_H) \le 1$. -/
def HasLorentzianSignature (H : Matrix I I K) : Prop :=
  have := Classical.decEq I; _root_.sigPos H.toQuadraticForm' ≤ 1

/-- Definitional unfolding of `Matrix.HasLorentzianSignature`. -/
lemma hasLorentzianSignature_def [DecidableEq I] (H : Matrix I I K) :
    H.HasLorentzianSignature = (_root_.sigPos H.toQuadraticForm' ≤ 1) := by
  rw [HasLorentzianSignature, Subsingleton.elim (Classical.decEq I) ‹DecidableEq I›]

/-- Characterization of `Matrix.HasLorentzianSignature` as $\mathrm{sig}_+(Q_H) \le 1$. -/
@[simp, grind =]
lemma hasLorentzianSignature_iff [DecidableEq I] {H : Matrix I I K} :
    H.HasLorentzianSignature ↔ _root_.sigPos H.toQuadraticForm' ≤ 1 := by
  rw [hasLorentzianSignature_def]

/-- A square matrix $H \in M_I(K)$ is strictly Lorentzian if $\mathrm{sig}_+(Q_H) = 1$ and
$\mathrm{sig}_-(Q_H) + 1 = |I|$. -/
def IsStrictlyLorentzian (H : Matrix I I K) : Prop :=
  have := Classical.decEq I
  _root_.sigPos H.toQuadraticForm' = 1 ∧ _root_.sigNeg H.toQuadraticForm' + 1 = Fintype.card I

/-- Definitional unfolding of `Matrix.IsStrictlyLorentzian`. -/
lemma isStrictlyLorentzian_def [DecidableEq I] (H : Matrix I I K) :
    H.IsStrictlyLorentzian = (_root_.sigPos H.toQuadraticForm' = 1 ∧
      _root_.sigNeg H.toQuadraticForm' + 1 = Fintype.card I) := by
  rw [IsStrictlyLorentzian, Subsingleton.elim (Classical.decEq I) ‹DecidableEq I›]

/-- Characterization of `Matrix.IsStrictlyLorentzian` by its positive and negative inertia. -/
@[simp, grind =]
lemma isStrictlyLorentzian_iff [DecidableEq I] {H : Matrix I I K} :
    H.IsStrictlyLorentzian ↔ _root_.sigPos H.toQuadraticForm' = 1 ∧
      _root_.sigNeg H.toQuadraticForm' + 1 = Fintype.card I := by rw [isStrictlyLorentzian_def]

/-- Every strictly Lorentzian matrix has Lorentzian signature bound. -/
theorem IsStrictlyLorentzian.hasLorentzianSignature {H : Matrix I I K}
    (h : H.IsStrictlyLorentzian) : H.HasLorentzianSignature := by
  classical exact hasLorentzianSignature_iff.mpr (isStrictlyLorentzian_iff.mp h).1.le
end LorentzianSignature

section BinaryLorentzian
private lemma toQuadraticForm'_fin2 {R : Type*} [CommRing R] (a b c : R) (x : Fin 2 → R) :
    (Matrix.of ![![a, b], ![b, c]]).toQuadraticForm' x =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct, Fin.sum_univ_two,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Binary $2 \times 2$ Lorentzian Determinant Criterion**: for a symmetric $2 \times 2$ matrix
$H = \begin{pmatrix} a & b \\ b & c \end{pmatrix}$ over a linearly ordered field $K$ with $a, c \ge
0$, $\mathrm{sig}_+(Q_H) \le 1$ holds if and only if $a c \le b^2$. -/
theorem hasLorentzianSignature_fin2_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c : K} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (Matrix.of ![![a, b], ![b, c]]).HasLorentzianSignature ↔ a * c ≤ b ^ 2 := by
  rw [hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff]
  refine ⟨fun hsig ↦ ?_, fun hac ↦ ?_⟩
  · rw [QuadraticForm.hasLorentzianBound_iff] at hsig; by_contra hlt
    have hac : b ^ 2 < a * c := not_le.mp hlt
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [mul_zero] at hac; exact absurd hac (not_lt_of_ge (_root_.sq_nonneg b))
    · have ha_pos : 0 < a := pos_of_mul_pos_left (_root_.sq_nonneg b |>.trans_lt hac) hc_pos.le
      have hposDef : ((Matrix.of ![![a, b], ![b, c]]).toQuadraticForm'.restrict ⊤).PosDef := by
        rintro ⟨x, _⟩ hx0; rw [QuadraticMap.restrict_apply, toQuadraticForm'_fin2]
        refine pos_of_mul_pos_right ?_ ha_pos.le
        rw [show a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) =
          (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 by ring]
        by_cases hx1 : x 1 = 0
        · have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx0 <| Subtype.ext <| _root_.funext fun i ↦ by
            fin_cases i <;> assumption
          rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
          exact _root_.sq_pos_of_ne_zero (mul_ne_zero ha_pos.ne' hx0_ne)
        · exact add_pos_of_nonneg_of_pos (_root_.sq_nonneg _)
            (mul_pos (sub_pos.mpr hac) (_root_.sq_pos_of_ne_zero hx1))
      have hle := le_sigPos_of_posDef _ hposDef
      rw [finrank_top, Module.finrank_fin_fun] at hle; omega
  · rw [QuadraticForm.hasLorentzianBound_iff_exists_ker]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · refine ⟨LinearMap.proj 1, fun w hw ↦ ?_⟩
      have hw1 : w 1 = 0 := hw; rw [toQuadraticForm'_fin2, hw1]; ring_nf; exact le_rfl
    · refine ⟨a • LinearMap.proj 0 + b • LinearMap.proj 1, fun w hw ↦ ?_⟩
      have hker : a * w 0 + b * w 1 = 0 := by simpa using hw
      rw [toQuadraticForm'_fin2]; refine nonpos_of_mul_nonpos_right ?_ ha_pos
      rw [show a * (a * w 0 ^ 2 + 2 * b * w 0 * w 1 + c * w 1 ^ 2) =
        (a * w 0 + b * w 1) ^ 2 + (a * c - b ^ 2) * w 1 ^ 2 by ring, hker, zero_pow two_ne_zero,
        zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hac) (_root_.sq_nonneg _)

/-- Positive witness: the hyperbolic plane Gram matrix over $\mathbb{Q}$ is strictly Lorentzian. -/
theorem isStrictlyLorentzian_hyperbolic_rat :
    (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).IsStrictlyLorentzian := by
  rw [isStrictlyLorentzian_iff, Fintype.card_fin]
  let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![1, -1]]
  have hP : IsUnit P.det := by rw [Matrix.det_fin_two_of]; norm_num
  have hd : P * Matrix.of ![![(0 : ℚ), 1], ![1, 0]] * Pᵀ = Matrix.diagonal ![2, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsig : Matrix.signature (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]) = 0 := by
    rw [Matrix.signature_eq_of_congr_diagonal hP hd, Fin.sum_univ_two]; norm_num
  rw [Matrix.signature_def] at hsig
  have hle1 : _root_.sigPos (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).toQuadraticForm' ≤ 1 := by
    rw [← hasLorentzianSignature_iff, hasLorentzianSignature_fin2_iff le_rfl le_rfl]; norm_num
  have hpos : 0 < (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).toQuadraticForm' ![1, 1] := by
    rw [toQuadraticForm'_fin2]; norm_num
  have hne0 : _root_.sigPos (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).toQuadraticForm' ≠ 0 := fun h0 ↦
    hpos.not_ge ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mpr h0 ![1, 1])
  omega

/-- Negative witness: the $2 \times 2$ identity matrix over $\mathbb{Q}$ is not Lorentzian. -/
theorem not_hasLorentzianSignature_one_rat :
    ¬ (Matrix.of ![![(1 : ℚ), 0], ![0, 1]]).HasLorentzianSignature := by
  rw [hasLorentzianSignature_fin2_iff (by norm_num) (by norm_num)]; norm_num

/-- Non-vacuity witness for `Matrix.HasLorentzianSignature`. -/
theorem exists_nontrivial_hasLorentzianSignature :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ H.HasLorentzianSignature :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], inferInstance,
    isStrictlyLorentzian_hyperbolic_rat.hasLorentzianSignature⟩

/-- Non-tautology witness for `Matrix.HasLorentzianSignature`. -/
theorem exists_nontrivial_not_hasLorentzianSignature :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ ¬ H.HasLorentzianSignature :=
  ⟨Matrix.of ![![1, 0], ![0, 1]], inferInstance, not_hasLorentzianSignature_one_rat⟩

/-- Non-vacuity witness for `Matrix.IsStrictlyLorentzian`. -/
theorem exists_nontrivial_isStrictlyLorentzian :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ H.IsStrictlyLorentzian :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], inferInstance, isStrictlyLorentzian_hyperbolic_rat⟩

/-- Non-tautology witness for `Matrix.IsStrictlyLorentzian`. -/
theorem exists_nontrivial_not_isStrictlyLorentzian :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ ¬ H.IsStrictlyLorentzian :=
  ⟨Matrix.of ![![1, 0], ![0, 1]], inferInstance,
    fun h ↦ not_hasLorentzianSignature_one_rat h.hasLorentzianSignature⟩
end BinaryLorentzian
end Matrix

/-! ### 2. Iterated Partial Derivatives, Hessians, and Euler's Homogeneous Identity -/

namespace MvPolynomial
/-- Submonoid of $R$-linear endomorphisms of $R[x_i : i \in I]$ generated by $\partial_{x_i}$. -/
noncomputable def pderivSubmonoid (I R : Type*) [CommSemiring R] :
    Submonoid (Module.End R (MvPolynomial I R)) :=
  Submonoid.closure (Set.range fun i : I ↦ (pderiv (R := R) i).toLinearMap)

/-- Any two elements of `pderivSubmonoid` commute. -/
lemma pderivSubmonoid_mul_comm {I R : Type*} [CommSemiring R]
    {a b : Module.End R (MvPolynomial I R)}
    (ha : a ∈ pderivSubmonoid I R) (hb : b ∈ pderivSubmonoid I R) : a * b = b * a :=
  Submonoid.closure_induction₂
    (fun _ _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ hi ▸ hj ▸ LinearMap.ext fun f ↦ pderiv_comm i j f)
    (fun _ _ ↦ by rw [one_mul, mul_one]) (fun _ _ ↦ by rw [mul_one, one_mul])
    (fun _ _ _ _ _ _ hxz hyz ↦ by rw [mul_assoc, hyz, ← mul_assoc, hxz, mul_assoc])
    (fun _ _ _ _ _ _ hzx hzy ↦ by rw [← mul_assoc, hzx, mul_assoc, hzy, ← mul_assoc]) ha hb

/-- Commutative monoid instance on `pderivSubmonoid` induced by `pderiv_comm`. -/
noncomputable instance instCommMonoidPderivSubmonoid (I R : Type*) [CommSemiring R] :
    CommMonoid (pderivSubmonoid I R) where
  mul_comm a b := Subtype.ext (pderivSubmonoid_mul_comm a.2 b.2)

section IterPDeriv
variable {I R : Type*} [CommSemiring R]
/-- Each coordinate partial derivation $\partial_{x_i}$ belongs to `pderivSubmonoid`. -/
lemma pderiv_mem_pderivSubmonoid (i : I) :
    (pderiv (R := R) i).toLinearMap ∈ pderivSubmonoid I R := Submonoid.subset_closure ⟨i, rfl⟩

/-- The iterated partial derivative $\partial^\alpha : R[x_i : i \in I] \to_R R[x_i : i \in I]$
associated to a finitely supported multi-index $\alpha : I \to_0 \mathbb{N}$. -/
noncomputable def iterPDeriv (α : I →₀ ℕ) : MvPolynomial I R →ₗ[R] MvPolynomial I R :=
  ((α.prod fun i k ↦ (⟨(pderiv i).toLinearMap, pderiv_mem_pderivSubmonoid i⟩ :
    pderivSubmonoid I R) ^ k) : pderivSubmonoid I R).1

/-- Definitional unfolding of `MvPolynomial.iterPDeriv`. -/
lemma iterPDeriv_def (α : I →₀ ℕ) : iterPDeriv (R := R) α =
    ((α.prod fun i k ↦ (⟨(pderiv i).toLinearMap, pderiv_mem_pderivSubmonoid i⟩ :
      pderivSubmonoid I R) ^ k) : pderivSubmonoid I R).1 := rfl

/-- The zero multi-index acts as the identity map. -/
@[simp, grind =]
theorem iterPDeriv_zero : iterPDeriv (0 : I →₀ ℕ) = LinearMap.id (R := R) := by
  rw [iterPDeriv_def, Finsupp.prod_zero_index]; rfl

/-- A single-coordinate multi-index acts as the $k$-th power of $\partial_{x_i}$. -/
@[simp, grind =]
theorem iterPDeriv_single (i : I) (k : ℕ) :
    iterPDeriv (Finsupp.single i k) = ((pderiv (R := R) i).toLinearMap) ^ k := by
  rw [iterPDeriv_def]
  have h1 : ((Finsupp.single i k).prod fun j n ↦
      (⟨(pderiv j).toLinearMap, pderiv_mem_pderivSubmonoid j⟩ : pderivSubmonoid I R) ^ n) =
      (⟨(pderiv i).toLinearMap, pderiv_mem_pderivSubmonoid i⟩ : pderivSubmonoid I R) ^ k :=
    Finsupp.prod_single_index (pow_zero _)
  rw [h1, SubmonoidClass.coe_pow]

/-- Iterated partial derivatives compose additively in the multi-index. -/
theorem iterPDeriv_add (α β : I →₀ ℕ) :
    iterPDeriv (α + β) = (iterPDeriv (R := R) α) * (iterPDeriv (R := R) β) := by
  rw [iterPDeriv_def, iterPDeriv_def, iterPDeriv_def,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), Submonoid.coe_mul]

/-- Action of $\partial^\alpha$ on a monomial $a x^m$: each coordinate $i$ multiplies by the
descending factorial $(m_i)_{\alpha_i}$ and shifts the exponent to $m - \alpha$. -/
@[simp, grind =]
theorem iterPDeriv_monomial (α m : I →₀ ℕ) (a : R) :
    iterPDeriv α (monomial m a) =
      monomial (m - α) (a * (α.prod fun i k ↦ ((m i).descFactorial k : R))) := by
  classical
  refine Finsupp.induction α (by simp) fun i k β hi _ ih ↦ ?_
  rw [iterPDeriv_add, mul_apply_eq_comp, ih, iterPDeriv_single]
  have hpow : ∀ (n : ℕ) (m' : I →₀ ℕ) (c : R),
      (((pderiv (R := R) i).toLinearMap) ^ n) (monomial m' c) =
        monomial (m' - Finsupp.single i n) (c * ((m' i).descFactorial n : R)) := by
    intro n; induction n with
    | zero => intro m' c; simp
    | succ n ihn =>
      intro m' c; rw [pow_succ', mul_apply_eq_comp, ihn]
      change pderiv i _ = _; rw [pderiv_monomial]
      have hsub : m' - Finsupp.single i n - Finsupp.single i 1 =
          m' - Finsupp.single i (n + 1) := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
      rw [hsub, mul_assoc, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_mul,
        mul_comm _ (m' i - n), ← Nat.descFactorial_succ]
  have hdisj : Disjoint (Finsupp.single i k).support β.support :=
    Finset.disjoint_left.mpr fun x hx ↦ by
      rcases eq_or_ne x i with rfl | hxi
      · exact hi
      · exact absurd (Finsupp.single_eq_of_ne hxi (b := k)) (Finsupp.mem_support_iff.mp hx)
  rw [hpow, Finsupp.prod_add_index_of_disjoint hdisj, Finsupp.prod_single_index (by simp),
    show m - β - Finsupp.single i k = m - (Finsupp.single i k + β) by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega,
    show (m - β) i = m i by simp [Finsupp.notMem_support_iff.mp hi]]
  congr 1; ring

/-- Iterated partial differentiation $\partial^\alpha$ maps homogeneous polynomials of degree $d$
to homogeneous polynomials of degree $d - |\alpha|$. -/
theorem IsHomogeneous.iterPDeriv {d : ℕ} {f : MvPolynomial I R} (hf : f.IsHomogeneous d)
    (α : I →₀ ℕ) :
    (_root_.MvPolynomial.iterPDeriv α f).IsHomogeneous (d - α.sum fun _ k ↦ k) := by
  classical
  refine Finsupp.induction α (by simpa using hf) fun i k β _ _ ih ↦ ?_
  rw [iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single,
    show d - (Finsupp.single i k + β).sum (fun _ n ↦ n) = (d - β.sum fun _ n ↦ n) - k by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega]
  have hpow : ∀ (n m : ℕ) (g : MvPolynomial I R), g.IsHomogeneous m →
      (((_root_.MvPolynomial.pderiv (R := R) i).toLinearMap ^ n) g).IsHomogeneous (m - n) := by
    intro n; induction n with
    | zero => intro m g hg; simpa using hg
    | succ n ihn =>
      intro m g hg; rw [pow_succ', mul_apply_eq_comp, Nat.sub_succ]
      exact (ihn m g hg).pderiv (i := i)
  exact hpow k _ _ ih
end IterPDeriv

section HessianAndEuler
/-- The polynomial Hessian matrix $\mathrm{Hess}(f)_{i j} = \partial_{x_i} \partial_{x_j} f$. -/
noncomputable def hessianMatrix {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    Matrix I I (MvPolynomial I R) := fun i j ↦ pderiv i (pderiv j f)

/-- Definitional unfolding of `MvPolynomial.hessianMatrix`. -/
lemma hessianMatrix_def {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    hessianMatrix f = fun i j ↦ pderiv i (pderiv j f) := rfl

/-- Entrywise evaluation of `MvPolynomial.hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) (i j : I) :
    hessianMatrix f i j = pderiv i (pderiv j f) := rfl

/-- Symmetry of the polynomial Hessian matrix. -/
theorem hessianMatrix_isSymm {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    (hessianMatrix f).IsSymm := Matrix.IsSymm.ext fun i j ↦ pderiv_comm j i f

/-- The scalar Hessian matrix $\mathrm{hess}_0(f)_{i j} = \mathrm{coeff}_0(\partial_{x_i}
\partial_{x_j} f)$. -/
noncomputable def scalarHessian {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    Matrix I I R := fun i j ↦ constantCoeff (pderiv i (pderiv j f))

/-- Definitional unfolding of `MvPolynomial.scalarHessian`. -/
lemma scalarHessian_def {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    scalarHessian f = fun i j ↦ constantCoeff (pderiv i (pderiv j f)) := rfl

/-- Entrywise evaluation of `MvPolynomial.scalarHessian`. -/
@[simp, grind =]
lemma scalarHessian_apply {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) (i j : I) :
    scalarHessian f i j = constantCoeff (pderiv i (pderiv j f)) := rfl

/-- Symmetry of the scalar Hessian matrix. -/
theorem scalarHessian_isSymm {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    (scalarHessian f).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ congrArg constantCoeff (pderiv_comm j i f)

/-- **Euler's First Homogeneous Differential Identity**: for a degree-$d$ homogeneous polynomial
$f \in R[x_i : i \in I]$ over a finite index set $I$,
$\sum_{i \in I} x_i \partial_{x_i} f = d f$. -/
theorem sum_X_mul_pderiv_eq {I R : Type*} [CommSemiring R] [Fintype I] {d : ℕ}
    {f : MvPolynomial I R} (hf : f.IsHomogeneous d) :
    ∑ i : I, X i * pderiv i f = d • f := by
  classical
  conv_rhs => rw [f.as_sum]
  rw [Finset.smul_sum]
  simp_rw [show ∀ i : I, X i * pderiv i f =
      ∑ m ∈ f.support, X i * pderiv i (monomial m (f.coeff m)) from fun i ↦ by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Finset.mul_sum]]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp_rw [X_mul_pderiv_monomial, ← Finset.sum_smul]
  rw [← Finset.sum_subset (Finset.subset_univ m.support) fun _ _ hi ↦
    Finsupp.notMem_support_iff.mp hi, (hf.degree_eq_sum_deg_support hm).symm]

/-- **Euler's Second Homogeneous Differential Identity**: for a degree-$d$ homogeneous polynomial
$f \in R[x_i : i \in I]$ over a finite index set $I$,
$\sum_{i, j \in I} x_i x_j \partial_{x_i} \partial_{x_j} f = d(d - 1) f$. -/
theorem sum_X_mul_X_mul_pderiv_pderiv_eq {I R : Type*} [CommSemiring R] [Fintype I] {d : ℕ}
    {f : MvPolynomial I R} (hf : f.IsHomogeneous d) :
    ∑ i : I, ∑ j : I, X i * X j * pderiv i (pderiv j f) = (d * (d - 1)) • f := by
  classical
  rcases eq_or_ne d 0 with rfl | hd0
  · have hf0 : ∀ j : I, pderiv j f = 0 := fun j ↦ by
      ext m; change (pderiv j f).coeff m = 0
      rw [coeff_pderiv, hf.coeff_eq_zero (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]
    simp [hf0]
  · have step : ∀ j : I, ∑ i : I, X i * X j * pderiv i (pderiv j f) =
        X j * ((d - 1) • pderiv j f) := fun j ↦ by
      rw [← sum_X_mul_pderiv_eq (hf.pderiv (i := j)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_comm]
    simp_rw [step, mul_smul_comm, ← Finset.smul_sum, sum_X_mul_pderiv_eq hf, smul_smul,
      mul_comm (d - 1) d]

/-- For a degree-$2$ homogeneous polynomial $f$, the quadratic form of its scalar Hessian satisfies
$Q_{\mathrm{hess}_0(f)}(x) = 2 f(x)$. -/
theorem scalarHessian_toQuadraticForm'_eq_two_mul_eval {I R : Type*} [CommRing R] [Fintype I]
    [DecidableEq I] {f : MvPolynomial I R} (hf : f.IsHomogeneous 2) (x : I → R) :
    (scalarHessian f).toQuadraticForm' x = 2 * eval x f := by
  have heuler := congrArg (eval x) (sum_X_mul_X_mul_pderiv_pderiv_eq hf)
  rw [map_sum] at heuler
  have h0 : ∀ i j : I, pderiv i (pderiv j f) = C (scalarHessian f i j) := fun i j ↦ by
    have hh : (pderiv i (pderiv j f)).IsHomogeneous 0 := (hf.pderiv (i := j)).pderiv (i := i)
    ext m; rw [coeff_C, scalarHessian_apply, constantCoeff_eq]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm
      have hdeg : m.degree ≠ 0 := by
        rw [Finsupp.degree_eq_sum]
        exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero hk⟩).ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm, hh.coeff_eq_zero hdeg]
  simp only [Nat.add_one_sub_one, mul_one, two_smul, map_add] at heuler
  rw [Matrix.toQuadraticForm'_apply, dotProduct, two_mul, ← heuler]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h0 i j]; simp; ring

/-- A degree-$d$ polynomial $f \in K[x_i : i \in I]$ over a linearly ordered field has Lorentzian
quadratic derivatives if $f$ is homogeneous of degree $d$ with nonnegative coefficients and every
$(d - 2)$-fold partial derivative $\partial^\alpha f$ ($|\alpha| + 2 = d$) has Lorentzian scalar
Hessian. -/
def HasLorentzianQuadDerivs {I K : Type*} [Field K] [LinearOrder K] [Fintype I] (d : ℕ)
    (f : MvPolynomial I K) : Prop :=
  f.IsHomogeneous d ∧ (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
    ∀ α : I →₀ ℕ, (α.sum fun _ k ↦ k) + 2 = d →
      Matrix.HasLorentzianSignature (scalarHessian (iterPDeriv α f))

/-- Definitional unfolding of `MvPolynomial.HasLorentzianQuadDerivs`. -/
lemma hasLorentzianQuadDerivs_def {I K : Type*} [Field K] [LinearOrder K] [Fintype I] (d : ℕ)
    (f : MvPolynomial I K) : f.HasLorentzianQuadDerivs d = (f.IsHomogeneous d ∧
      (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧ ∀ α : I →₀ ℕ, (α.sum fun _ k ↦ k) + 2 = d →
        Matrix.HasLorentzianSignature (scalarHessian (iterPDeriv α f))) := rfl

/-- Characterization of `MvPolynomial.HasLorentzianQuadDerivs` by homogeneity, nonnegativity, and
Lorentzian scalar Hessians of $(d - 2)$-fold partial derivatives. -/
@[simp, grind =]
lemma hasLorentzianQuadDerivs_iff {I K : Type*} [Field K] [LinearOrder K] [Fintype I] {d : ℕ}
    {f : MvPolynomial I K} : f.HasLorentzianQuadDerivs d ↔ f.IsHomogeneous d ∧
      (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧ ∀ α : I →₀ ℕ, (α.sum fun _ k ↦ k) + 2 = d →
        Matrix.HasLorentzianSignature (scalarHessian (iterPDeriv α f)) := Iff.rfl
end HessianAndEuler
end MvPolynomial
