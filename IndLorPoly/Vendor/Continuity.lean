/- Adapted from Google DeepMind, formal-papers, KahlerTensor.lean and Discriminant.lean.
   Apache-2.0. Only signature continuity and directional derivatives are needed.
   Define the derivative directly by summing partials. See Vendor/README.md. -/
module

public import IndLorPoly.Vendor.LorentzianSupport

@[expose] public section

open Set Finset Filter Topology
open scoped DirectSum

/-! ### 1. Lower Semicontinuity and Homotopy Invariance of Bilinear Signature -/

namespace LinearMap.BilinForm

section SignatureContinuity
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma posDef_of_close_on_basis {n : ℕ} {B₀ : LinearMap.BilinForm ℝ V}
    (u : Fin n → V)
    (hpos : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < B₀ (∑ i, c i • u i) (∑ i, c i • u i)) :
    ∃ δ > 0, ∀ B' : LinearMap.BilinForm ℝ V,
      (∀ i j, |B' (u i) (u j) - B₀ (u i) (u j)| < δ) →
      ∀ c : Fin n → ℝ, c ≠ 0 → 0 < B' (∑ i, c i • u i) (∑ i, c i • u i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ _ c hc ↦ False.elim (hc (Subsingleton.elim c 0))⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let q₀ : (Fin n → ℝ) → ℝ := fun c ↦ ∑ i, ∑ j, c i * c j * B₀ (u i) (u j)
  have hq₀_eq : ∀ (B' : LinearMap.BilinForm ℝ V) (c : Fin n → ℝ),
      B' (∑ i, c i • u i) (∑ i, c i • u i) = ∑ i, ∑ j, c i * c j * B' (u i) (u j) := by
    intro B' c
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hq₀_cont : Continuous q₀ := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (((continuous_apply i).mul (continuous_apply j)).mul continuous_const)
  have hs_comp : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
  have hs_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    simp [Finset.sup_const (Finset.univ_nonempty (α := Fin n))]
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hs_comp.exists_isMinOn hs_ne hq₀_cont.continuousOn
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [Metric.mem_sphere, h0, dist_self] at hc₀_mem; linarith
  have hm_pos : 0 < q₀ c₀ := by dsimp only [q₀]; rw [← hq₀_eq B₀ c₀]; exact hpos c₀ hc₀_ne
  let m : ℝ := q₀ c₀
  have hN_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
  refine ⟨m / ((n : ℝ) * (n : ℝ)), div_pos hm_pos hN_pos, fun B' hclose c hc ↦ ?_⟩
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let c' : Fin n → ℝ := ‖c‖⁻¹ • c
  have hc'_mem : c' ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hc'_le : ∀ i, |c' i| ≤ 1 := fun i ↦ by
    have h1 : ‖c' i‖ ≤ ‖c'‖ := norm_le_pi_norm c' i
    rw [Metric.mem_sphere, dist_zero_right] at hc'_mem
    simpa [Real.norm_eq_abs, hc'_mem] using h1
  have hdiff : |∑ i, ∑ j, c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| < m := by
    have hle1 : |∑ i, ∑ j, c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| ≤
        ∑ i : Fin n, ∑ j : Fin n, |c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    have hlt2 : ∑ i : Fin n, ∑ j : Fin n, |c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| <
        ∑ _i : Fin n, ∑ _j : Fin n, m / ((n : ℝ) * (n : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      have hprod : |c' i| * |c' j| ≤ 1 := by
        simpa using mul_le_mul (hc'_le i) (hc'_le j) (abs_nonneg _) zero_le_one
      calc |c' i| * |c' j| * |B' (u i) (u j) - B₀ (u i) (u j)|
          ≤ 1 * |B' (u i) (u j) - B₀ (u i) (u j)| :=
            mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        _ < m / ((n : ℝ) * (n : ℝ)) := by rw [one_mul]; exact hclose i j
    have hsum_eq : ∑ _i : Fin n, ∑ _j : Fin n, (m / ((n : ℝ) * (n : ℝ))) = m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  have hB'_c' : 0 < B' (∑ i, c' i • u i) (∑ i, c' i • u i) := by
    rw [hq₀_eq B' c']
    have hmin : m ≤ q₀ c' := hc₀_min hc'_mem
    have hsplit : (∑ i, ∑ j, c' i * c' j * B' (u i) (u j)) - q₀ c' =
        ∑ i, ∑ j, c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j)) := by
      dsimp only [q₀]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    linarith [(abs_lt.mp hdiff).1]
  have hscale : ∑ i, c' i • u i = ‖c‖⁻¹ • ∑ i, c i • u i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c', Pi.smul_apply, smul_smul]
  rw [hscale, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hB'_c'
  exact pos_of_mul_pos_right hB'_c' (mul_self_nonneg _)

/-- **Lower semicontinuity of `sigPos`**: if `B n → B₀` entrywise along a filter `l`, then
eventually `sigPos B₀.toQuadraticMap ≤ sigPos (B n).toQuadraticMap`. -/
theorem eventually_sigPos_le_of_tendsto {ι : Type*} {l : Filter ι}
    {B : ι → LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V}
    (htend : ∀ x y : V, Tendsto (fun n ↦ B n x y) l (nhds (B₀ x y))) :
    ∀ᶠ n in l, sigPos B₀.toQuadraticMap ≤ sigPos (B n).toQuadraticMap := by
  classical
  obtain ⟨U, hUrank, hUpos⟩ := QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef
    B₀.toQuadraticMap
  let p : ℕ := sigPos B₀.toQuadraticMap
  let bU : Module.Basis (Fin p) ℝ U :=
    (Module.finBasis ℝ U).reindex (finCongr hUrank)
  let u : Fin p → V := fun i ↦ (bU i : V)
  have hpos_u : ∀ c : Fin p → ℝ, c ≠ 0 → 0 < B₀ (∑ i, c i • u i) (∑ i, c i • u i) := by
    intro c hc
    let w : U := ∑ i, c i • bU i
    have hw_ne : w ≠ 0 := fun h0 ↦ hc (funext fun i ↦
      Fintype.linearIndependent_iff.mp bU.linearIndependent c h0 i)
    have hw_val : (w : V) = ∑ i, c i • u i := by simp [w, u]
    simpa [hw_val] using hUpos w hw_ne
  obtain ⟨δ, hδ, hclose⟩ := posDef_of_close_on_basis u hpos_u
  have hev : ∀ᶠ n in l, ∀ i j : Fin p, |B n (u i) (u j) - B₀ (u i) (u j)| < δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have ht := (Metric.tendsto_nhds.mp (htend (u i) (u j))) δ hδ
    exact ht.mono fun n hn ↦ by simpa [Real.dist_eq] using hn
  refine hev.mono fun n hn ↦ ?_
  have hpos_n := hclose (B n) hn
  have hUpos_n : ((B n).toQuadraticMap.restrict U).PosDef := by
    intro w hw
    let c : Fin p → ℝ := fun i ↦ bU.repr w i
    have hc_ne : c ≠ 0 := fun h0 ↦ hw (bU.repr.injective (Finsupp.ext fun i ↦ by
      simpa [c] using congrFun h0 i))
    have hw_eq : (w : V) = ∑ i, c i • u i := by
      have h := congrArg Subtype.val (bU.sum_repr w).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply, hw_eq]
    exact hpos_n c hc_ne
  rw [← hUrank]
  exact le_sigPos_of_posDef (B n).toQuadraticMap hUpos_n

/-- **Closedness of `sigPos ≤ r`**: if `B n → B₀` along a nontrivial filter `l` and eventually
`sigPos (B n) ≤ r`, then `sigPos B₀ ≤ r`. -/
theorem sigPos_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : ι → LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V} {r : ℕ}
    (htend : ∀ x y : V, Tendsto (fun n ↦ B n x y) l (nhds (B₀ x y)))
    (hle : ∀ᶠ n in l, sigPos (B n).toQuadraticMap ≤ r) :
    sigPos B₀.toQuadraticMap ≤ r := by
  obtain ⟨n, h1, h2⟩ := ((eventually_sigPos_le_of_tendsto htend).and hle).exists
  exact h1.trans h2
end SignatureContinuity
end LinearMap.BilinForm

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

noncomputable def dirDeriv (a : σ → R) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ i, a i • (pderiv i).toLinearMap

theorem dirDeriv_apply (a : σ → R) (f : MvPolynomial σ R) :
    dirDeriv a f = ∑ i : σ, a i • pderiv i f := by
  simp [dirDeriv, LinearMap.sum_apply]

@[simp, grind =] theorem dirDeriv_C (a : σ → R) (r : R) : dirDeriv a (C r) = 0 := by
  simp [dirDeriv_apply]

@[simp, grind =] theorem dirDeriv_X (a : σ → R) (i : σ) : dirDeriv a (X i) = C (a i) := by
  classical
  rw [dirDeriv_apply, Finset.sum_eq_single i]
  · simp [smul_eq_C_mul]
  · intro j _ hji; simp [pderiv_X_of_ne (Ne.symm hji)]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
/-- Product (Leibniz) rule for directional derivatives. -/
theorem dirDeriv_mul (a : σ → R) (f g : MvPolynomial σ R) :
    dirDeriv a (f * g) = dirDeriv a f * g + f * dirDeriv a g := by
  simp only [dirDeriv_apply, Derivation.leibniz, smul_add, Finset.sum_add_distrib,
    smul_eq_C_mul, Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

end MvPolynomial

/- Adapted from Google DeepMind, formal-papers, KahlerPackage.lean (Apache-2.0). -/
namespace LinearMap.BilinForm

section LorentzianCauchySchwarz
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Lorentzian Reverse Cauchy–Schwarz Inequality**: for any symmetric bilinear form `B` on a
finite-dimensional vector space `V` over a linearly ordered field `K` with
`sigPos B.toQuadraticMap ≤ 1`, every `x, y : V` with `0 ≤ B x x` satisfies
`B x x * B y y ≤ (B x y) ^ 2`. -/
theorem mul_self_le_sq_of_sigPos_le_one (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hsig : sigPos B.toQuadraticMap ≤ 1) {x y : V} (hx : 0 ≤ B x x) :
    B x x * B y y ≤ (B x y) ^ 2 := by
  rcases eq_or_lt_of_le hx with hx0 | hxp
  · rw [← hx0, zero_mul]; exact sq_nonneg (B x y)
  · have h_ortho : ∀ z ∈ B.orthogonal (Submodule.span K {x}), B z z ≤ 0 := fun z hz ↦ by
      by_contra hlt; have hzp : 0 < B z z := not_le.mp hlt
      have hzx : B x z = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hz) x (Submodule.mem_span_singleton_self x)
      have hv_ortho : B.iIsOrtho ![x, z] := by
        rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hzx
        · exact (hB.eq z x).trans hzx
        · exact absurd rfl hij
      have hcard := B.card_le_sigPos_toQuadraticMap_of_iIsOrtho hv_ortho
        (fun i ↦ by fin_cases i <;> [exact hxp; exact hzp])
      rw [Fintype.card_fin] at hcard; omega
    let z : V := B x x • y - B x y • x
    have hz_nonpos : B z z ≤ 0 := h_ortho z <| LinearMap.BilinForm.mem_orthogonal_iff.mpr
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        simp only [z, map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul]; ring
    have hz_eval : B z z = B x x * (B x x * B y y - (B x y) ^ 2) := by
      simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hB.eq y x]; ring
    linarith [nonpos_of_mul_nonpos_right (hz_eval ▸ hz_nonpos) hxp]

end LorentzianCauchySchwarz
end LinearMap.BilinForm
