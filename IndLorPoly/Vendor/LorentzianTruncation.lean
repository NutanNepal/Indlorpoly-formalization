/- Adapted from Google DeepMind, formal-papers, PaperLib/Combinatorics/MatroidHodge/LorentzianTruncation.lean.
   Apache-2.0. Imports and scope adjusted for IndLorPoly. See Vendor/README.md. -/
module

public import IndLorPoly.Vendor.LorentzianSupport

public section

open Finset MvPolynomial QuadraticMap

/-! ### 1. M-Convex Symmetric Exchange and Basis-Exchange Connectivity -/

namespace IsMConvex

section SymmetricExchange

variable {I : Type*}

private lemma degree_tsub_eq_of_degree_eq {a b : I →₀ ℕ} (hdeg : a.degree = b.degree) :
    (b - a).degree = (a - b).degree := by
  classical
  let T : Finset I := a.support ∪ b.support
  have hsum : ∀ c : I →₀ ℕ, c.support ⊆ T → c.degree = ∑ k ∈ T, c k := fun c hc ↦
    (Finsupp.degree_apply c).trans <|
      Finset.sum_subset hc fun _ _ hk ↦ Finsupp.notMem_support_iff.mp hk
  have ha := hsum a Finset.subset_union_left
  have hb := hsum b Finset.subset_union_right
  have hba := hsum (b - a) (Finsupp.support_tsub.trans Finset.subset_union_right)
  have hab := hsum (a - b) (Finsupp.support_tsub.trans Finset.subset_union_left)
  simp_rw [Finsupp.tsub_apply] at hba hab
  have hpt : ∑ k ∈ T, (a k + (b k - a k)) = ∑ k ∈ T, (b k + (a k - b k)) :=
    Finset.sum_congr rfl fun k _ ↦ by omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← ha, ← hb, ← hba, ← hab, hdeg] at hpt
  omega

private lemma exists_lt_of_degree_eq {a b : I →₀ ℕ} (hdeg : a.degree = b.degree) {i : I}
    (hi : a i < b i) : ∃ q : I, b q < a q := by
  have hpos : 0 < (b - a).degree := by
    have hle : Finsupp.single i 1 ≤ b - a := by
      rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
    have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h; omega
  rw [degree_tsub_eq_of_degree_eq hdeg] at hpos
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr
    (show a - b ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hpos; omega)
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hq
  exact ⟨q, by omega⟩

private lemma eq_single_of_degree_eq_one {γ : I →₀ ℕ} (h1 : γ.degree = 1) {i : I}
    (hi : 1 ≤ γ i) : γ = Finsupp.single i 1 := by
  have hle : Finsupp.single i 1 ≤ γ := Finsupp.single_le_iff.mpr hi
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single, h1] at h
  have h0 : γ - Finsupp.single i 1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  simpa [h0] using (tsub_add_cancel_of_le hle).symm

private lemma add_single_tsub_single_comm (a : I →₀ ℕ) {i j : I} (hij : i ≠ j) (hj : 1 ≤ a j) :
    a + Finsupp.single i 1 - Finsupp.single j 1 =
      a - Finsupp.single j 1 + Finsupp.single i 1 := by
  classical
  ext v
  rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

private lemma degree_add_single_tsub_single (a : I →₀ ℕ) {i j : I} (hij : i ≠ j)
    (hj : 1 ≤ a j) : (a + Finsupp.single i 1 - Finsupp.single j 1).degree = a.degree := by
  have hle : Finsupp.single j 1 ≤ a + Finsupp.single i 1 := by
    rw [Finsupp.single_le_iff, Finsupp.add_apply]; omega
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single] at h
  have _ := hij; omega

private lemma degree_tsub_step_add_one {x y : I →₀ ℕ} {p q : I} (hp : x p < y p)
    (hq : y q < x q) :
    (y - (x + Finsupp.single p 1 - Finsupp.single q 1)).degree + 1 = (y - x).degree := by
  classical
  have hsub : y - (x + Finsupp.single p 1 - Finsupp.single q 1) = (y - x) - Finsupp.single p 1 :=
    by
      ext v
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
      have hp' := hp; have hq' := hq
      split_ifs <;> subst_vars <;> omega
  rw [hsub]
  have hle : Finsupp.single p 1 ≤ y - x := by
    rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at h; omega

/-- Forward basis-exchange property for an $\mathrm{M}$-convex set: if $a, b \in S$ and
$a_i < b_i$, there exists $j \in I$ with $b_j < a_j$ and $a + e_i - e_j \in S$. -/
theorem forward_exchange {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {a b : I →₀ ℕ}
    (ha : a ∈ S) (hb : b ∈ S) {i : I} (hi : a i < b i) :
    ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S := by
  classical
  suffices h : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (y - x).degree = n → ∀ k : I, x k < y k →
      ∃ j : I, y j < x j ∧ x + Finsupp.single k 1 - Finsupp.single j 1 ∈ S from
    h (b - a).degree a ha b hb rfl i hi
  intro n; refine Nat.strongRecOn n fun n ih x hx y hy hdeg k hxk ↦ ?_
  obtain ⟨q, hyq⟩ := exists_lt_of_degree_eq (hS.degree_eq hx hy) hxk
  obtain ⟨p, hxp, hz0⟩ := hS x hx y hy q hyq
  have hpq : p ≠ q := by rintro rfl; omega
  have hz : x + Finsupp.single p 1 - Finsupp.single q 1 ∈ S := by
    rwa [add_single_tsub_single_comm x hpq (by omega)]
  by_cases hpk : p = k
  · exact ⟨q, hyq, hpk ▸ hz⟩
  · let z : I →₀ ℕ := x + Finsupp.single p 1 - Finsupp.single q 1
    have hzk : z k < y k := by
      have hz_eq : z k = (x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) k := rfl
      rw [hz_eq, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have hdeg_step := degree_tsub_step_add_one hxp hyq
    have hdeg_lt : (y - z).degree < n := by change (y - z).degree + 1 = _ at hdeg_step; omega
    obtain ⟨r, hyr, hw⟩ := ih (y - z).degree hdeg_lt z hz y hy rfl k hzk
    have hyr_exp : y r < x r + (if p = r then 1 else 0) - (if q = r then 1 else 0) := by
      simpa [z, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] using hyr
    have hrp : r ≠ p := by
      rintro rfl; split_ifs at hyr_exp <;> subst_vars <;> first | contradiction | omega
    have hyr' : y r < x r - (if q = r then 1 else 0) := by simpa [hrp.symm] using hyr_exp
    have hyr_x : y r < x r := by split_ifs at hyr' <;> omega
    let w : I →₀ ℕ := z + Finsupp.single k 1 - Finsupp.single r 1
    have hxp_w : x p < w p := by
      have hw_eq : w p = ((x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) +
        Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) p := rfl
      rw [hw_eq, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply]
      simp only [Finsupp.single_apply]
      split_ifs <;> subst_vars <;> first | contradiction | omega
    obtain ⟨s, hws, hmem⟩ := hS w hw x hx p hxp_w
    have hsq_or_r : s = q ∨ s = r := by
      by_contra hnot; push Not at hnot
      change ((x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) +
        Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) s < x s at hws
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hws
      rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hws
      omega
    by_cases hsr : s = r
    · subst hsr
      refine ⟨q, hyq, ?_⟩
      convert hmem using 1; ext v
      change (x + Finsupp.single k (1 : ℕ) - Finsupp.single q (1 : ℕ)) v =
        (((x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) +
          Finsupp.single k (1 : ℕ) - Finsupp.single s (1 : ℕ)) -
          Finsupp.single p (1 : ℕ) + Finsupp.single s (1 : ℕ)) v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hyr' ⊢ <;> subst_vars <;> first | contradiction | omega
    · have hsq : s = q := hsq_or_r.resolve_right hsr
      subst hsq
      refine ⟨r, hyr_x, ?_⟩
      convert hmem using 1; ext v
      change (x + Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) v =
        (((x + Finsupp.single p (1 : ℕ) - Finsupp.single s (1 : ℕ)) +
          Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) -
          Finsupp.single p (1 : ℕ) + Finsupp.single s (1 : ℕ)) v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hyr' ⊢ <;> subst_vars <;> first | contradiction | omega

private lemma degree_eq_of_forward {S : Set (I →₀ ℕ)}
    (hF : ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, a i < b i →
      ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S)
    {a b : I →₀ ℕ} (ha : a ∈ S) (hb : b ∈ S) : a.degree = b.degree := by
  classical
  have hle : ∀ {x y : I →₀ ℕ}, x ∈ S → y ∈ S → y.degree ≤ x.degree := fun {x y} hx hy ↦ by
    suffices h : ∀ n : ℕ, ∀ z ∈ S, (y - z).degree = n → y.degree ≤ z.degree from
      h (y - x).degree x hx rfl
    intro n; induction n with
    | zero =>
      intro z _ hz0
      have hyz : y ≤ z := tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff (y - z)).mp hz0)
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact (Finset.sum_le_sum fun v _ ↦ hyz v).trans (Finset.sum_le_sum_of_subset fun v hv ↦ by
        rw [Finsupp.mem_support_iff] at hv ⊢; have := hyz v; omega)
    | succ n ih =>
      intro z hz hdeg
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
        (show y - z ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
      have hzi : z i < y i := by rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; omega
      obtain ⟨j, hyj, hz'⟩ := hF z hz y hy i hzi
      have hij : i ≠ j := by rintro rfl; omega
      have hstep := degree_tsub_step_add_one hzi hyj
      rw [← degree_add_single_tsub_single z hij (by omega)]
      exact ih _ hz' (by omega)
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- Equivalence of $\mathrm{M}$-convexity with the forward exchange axiom. -/
theorem iff_forward_exchange {S : Set (I →₀ ℕ)} :
    IsMConvex S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, a i < b i →
      ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S := by
  classical
  refine ⟨fun hS _ ha _ hb _ hi ↦ hS.forward_exchange ha hb hi, fun hF a ha b hb i hbi ↦ ?_⟩
  suffices h : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (x - y).degree = n → ∀ k : I, y k < x k →
      ∃ j : I, x j < y j ∧ x - Finsupp.single k 1 + Finsupp.single j 1 ∈ S from
    h (a - b).degree a ha b hb rfl i hbi
  intro n; refine Nat.strongRecOn n fun n ih x hx y hy hdeg k hyk ↦ ?_
  obtain ⟨q, hxq⟩ := exists_lt_of_degree_eq (degree_eq_of_forward hF hy hx) hyk
  obtain ⟨p, hyp, hz⟩ := hF x hx y hy q hxq
  have hqp : q ≠ p := by rintro rfl; omega
  by_cases hpk : p = k
  · subst hpk
    refine ⟨q, hxq, ?_⟩
    rwa [← add_single_tsub_single_comm x hqp (by omega)]
  · let z : I →₀ ℕ := x + Finsupp.single q 1 - Finsupp.single p 1
    have hyk_z : y k < z k := by
      have hz_eq : z k = (x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) k := rfl
      rw [hz_eq, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have hzy_lt : (z - y).degree < n := by
      have hsub : z - y = (x - y) - Finsupp.single p 1 := by
        ext v
        change (x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) v - y v =
          (x v - y v) - Finsupp.single p (1 : ℕ) v
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs <;> subst_vars <;> first | contradiction | omega
      rw [hsub, ← hdeg]
      have hle : Finsupp.single p 1 ≤ x - y := by
        rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
      have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at h; omega
    obtain ⟨r, hzr, hw⟩ := ih (z - y).degree hzy_lt z hz y hy rfl k hyk_z
    have hzr_exp : x r + (if q = r then 1 else 0) - (if p = r then 1 else 0) < y r := by
      simpa [z, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] using hzr
    have hrp : r ≠ p := by
      rintro rfl; split_ifs at hzr_exp <;> subst_vars <;> first | contradiction | omega
    have hzr' : x r + (if q = r then 1 else 0) < y r := by simpa [hrp.symm] using hzr_exp
    have hxr : x r < y r := by split_ifs at hzr' <;> omega
    let w : I →₀ ℕ := z - Finsupp.single k 1 + Finsupp.single r 1
    have hwp : w p < x p := by
      change ((x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
        Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) p < x p
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs <;> subst_vars <;> first | contradiction | omega
    obtain ⟨s, hxs, hmem⟩ := hF w hw x hx p hwp
    have hsq_or_r : s = q ∨ s = r := by
      by_contra hnot; push Not at hnot
      change x s < ((x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
        Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) s at hxs
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hxs
      rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hxs
      omega
    by_cases hsr : s = r
    · subst hsr
      refine ⟨q, hxq, ?_⟩
      convert hmem using 1; ext v
      change (x - Finsupp.single k (1 : ℕ) + Finsupp.single q (1 : ℕ)) v =
        (((x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
          Finsupp.single k (1 : ℕ) + Finsupp.single s (1 : ℕ)) +
          Finsupp.single p (1 : ℕ) - Finsupp.single s (1 : ℕ)) v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hzr' ⊢ <;> subst_vars <;> (try contradiction) <;> omega
    · have hsq : s = q := hsq_or_r.resolve_right hsr
      subst hsq
      refine ⟨r, hxr, ?_⟩
      convert hmem using 1; ext v
      change (x - Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) v =
        (((x + Finsupp.single s (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
          Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) +
          Finsupp.single p (1 : ℕ) - Finsupp.single s (1 : ℕ)) v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hzr' ⊢ <;> subst_vars <;> (try contradiction) <;> omega

private lemma symmetric_exchange_of_degree_le_two {S : Set (I →₀ ℕ)} (hS : IsMConvex S)
    {a b : I →₀ ℕ} (ha : a ∈ S) (hb : b ∈ S) (hdeg2 : (b - a).degree ≤ 2) {i : I}
    (hi : a i < b i) :
    ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S ∧
      b - Finsupp.single i 1 + Finsupp.single j 1 ∈ S := by
  classical
  have hab_eq : (a - b).degree = (b - a).degree :=
    degree_tsub_eq_of_degree_eq (hS.degree_eq hb ha)
  have hle_ba : Finsupp.single i 1 ≤ b - a := by
    rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
  have hdeg_pos : 1 ≤ (b - a).degree := by
    have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_ba)
    rw [map_add, Finsupp.degree_single] at h; omega
  rcases eq_or_lt_of_le hdeg_pos with hdeg1 | hdeg_gt1
  · obtain ⟨j, hbj⟩ := exists_lt_of_degree_eq (hS.degree_eq ha hb) hi
    have hba1 : b - a = Finsupp.single i 1 :=
      eq_single_of_degree_eq_one hdeg1.symm (by rw [Finsupp.tsub_apply]; omega)
    have hab1 : a - b = Finsupp.single j 1 :=
      eq_single_of_degree_eq_one (hab_eq.trans hdeg1.symm) (by rw [Finsupp.tsub_apply]; omega)
    refine ⟨j, hbj, ?_, ?_⟩
    · convert hb using 1; ext v
      have h1 := Finsupp.ext_iff.mp hba1 v; have h2 := Finsupp.ext_iff.mp hab1 v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> subst_vars <;> omega
    · convert ha using 1; ext v
      have h1 := Finsupp.ext_iff.mp hba1 v; have h2 := Finsupp.ext_iff.mp hab1 v
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> subst_vars <;> omega
  · have hba_deg : (b - a).degree = 2 := by omega
    obtain ⟨j₁, hj₁_lt, hx₁⟩ := hS.forward_exchange ha hb hi
    obtain ⟨j₂, hj₂_lt, hy₂⟩ := hS b hb a ha i hi
    by_cases hj12 : j₁ = j₂
    · exact ⟨j₁, hj₁_lt, hx₁, hj12 ▸ hy₂⟩
    · have hab_le : Finsupp.single j₁ 1 + Finsupp.single j₂ 1 ≤ a - b := fun v ↦ by
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hv1 : j₁ = v <;> by_cases hv2 : j₂ = v
        · exact absurd (hv1.trans hv2.symm) hj12
        · subst hv1; simp [hv2]; omega
        · subst hv2; simp [hv1]; omega
        · simp [hv1, hv2]
      have hab_eq_two : a - b = Finsupp.single j₁ 1 + Finsupp.single j₂ 1 := by
        have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hab_le)
        rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hab_eq, hba_deg] at h
        have h0 : (a - b) - (Finsupp.single j₁ 1 + Finsupp.single j₂ 1) = 0 :=
          (Finsupp.degree_eq_zero_iff _).mp (by omega)
        simpa [h0] using (tsub_add_cancel_of_le hab_le).symm
      have hrem_deg : ((b - a) - Finsupp.single i 1).degree = 1 := by
        have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_ba)
        rw [map_add, Finsupp.degree_single, hba_deg] at h; omega
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr (show (b - a) - Finsupp.single i 1 ≠ 0
        from fun h0 ↦ by rw [h0, map_zero] at hrem_deg; omega)
      have hba_eq_two : b - a = Finsupp.single i 1 + Finsupp.single p 1 := by
        have hp1 := eq_single_of_degree_eq_one hrem_deg
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
        rw [← hp1, add_comm, tsub_add_cancel_of_le hle_ba]
      obtain ⟨r, har, hz⟩ := hS a ha b hb j₂ hj₂_lt
      have hr_ip : r = i ∨ r = p := by
        by_contra hnot; push Not at hnot
        have hpos : 0 < (b - a) r := by rw [Finsupp.tsub_apply]; omega
        rw [hba_eq_two, Finsupp.add_apply, Finsupp.single_eq_of_ne hnot.1,
          Finsupp.single_eq_of_ne hnot.2] at hpos
        omega
      by_cases hri : r = i
      · subst hri
        have hij2 : r ≠ j₂ := by rintro rfl; omega
        refine ⟨j₂, hj₂_lt, ?_, hy₂⟩
        rwa [add_single_tsub_single_comm a hij2 (by omega)]
      · have hrp : r = p := hr_ip.resolve_left hri
        subst hrp
        refine ⟨j₁, hj₁_lt, hx₁, ?_⟩
        convert hz using 1; ext v
        have h1 := Finsupp.ext_iff.mp hba_eq_two v; have h2 := Finsupp.ext_iff.mp hab_eq_two v
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> subst_vars <;> omega

private lemma step_two_exchange {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {x : I →₀ ℕ} (hx : x ∈ S)
    {p k u₁ u₂ : I} (hku₁ : k ≠ u₁) (hku₂ : k ≠ u₂)
    (hw : (x + Finsupp.single p 1 - Finsupp.single u₁ 1) +
        Finsupp.single k 1 - Finsupp.single u₂ 1 ∈ S) :
    ∃ r : I, (r = u₁ ∨ r = u₂) ∧ x + Finsupp.single k 1 - Finsupp.single r 1 ∈ S ∧
      ((x + Finsupp.single p 1 - Finsupp.single u₁ 1) +
        Finsupp.single k 1 - Finsupp.single u₂ 1) -
        Finsupp.single k 1 + Finsupp.single r 1 ∈ S := by
  classical
  let w : I →₀ ℕ := (x + Finsupp.single p 1 - Finsupp.single u₁ 1) +
    Finsupp.single k 1 - Finsupp.single u₂ 1
  have hxk_w : x k < w k := by
    change x k < ((x + Finsupp.single p (1 : ℕ) - Finsupp.single u₁ (1 : ℕ)) +
      Finsupp.single k (1 : ℕ) - Finsupp.single u₂ (1 : ℕ)) k
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    rw [Finsupp.single_eq_of_ne hku₁, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hku₂]
    omega
  have hw_le : w - x ≤ Finsupp.single p 1 + Finsupp.single k 1 := fun v ↦ by
    change ((x + Finsupp.single p (1 : ℕ) - Finsupp.single u₁ (1 : ℕ)) +
      Finsupp.single k (1 : ℕ) - Finsupp.single u₂ (1 : ℕ)) v - x v ≤
      (Finsupp.single p (1 : ℕ) + Finsupp.single k (1 : ℕ)) v
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hw_deg : (w - x).degree ≤ 2 := by
    have hle_sum : (w - x).degree ≤ (Finsupp.single p 1 + Finsupp.single k 1).degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact (Finset.sum_le_sum fun v _ ↦ hw_le v).trans (Finset.sum_le_sum_of_subset fun v hv ↦ by
        rw [Finsupp.mem_support_iff] at hv ⊢; have := hw_le v; omega)
    simpa [map_add, Finsupp.degree_single] using hle_sum
  obtain ⟨r, hxr_w, hxr_mem, hw_r⟩ := symmetric_exchange_of_degree_le_two hS hx hw hw_deg hxk_w
  refine ⟨r, ?_, hxr_mem, hw_r⟩
  by_contra hnot; push Not at hnot
  change ((x + Finsupp.single p (1 : ℕ) - Finsupp.single u₁ (1 : ℕ)) +
    Finsupp.single k (1 : ℕ) - Finsupp.single u₂ (1 : ℕ)) r < x r at hxr_w
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hxr_w
  rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hxr_w
  omega

/-- **Murota's Symmetric Exchange Theorem**: in an $\mathrm{M}$-convex set $S \subseteq
(I \to_0 \mathbb{N})$, for every $a, b \in S$ and $i \in I$ with $a_i < b_i$, there exists
$j \in I$ with $b_j < a_j$ such that both $a + e_i - e_j \in S$ and $b - e_i + e_j \in S$. -/
theorem symmetric_exchange {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {a b : I →₀ ℕ}
    (ha : a ∈ S) (hb : b ∈ S) {i : I} (hi : a i < b i) :
    ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S ∧
      b - Finsupp.single i 1 + Finsupp.single j 1 ∈ S := by
  classical
  suffices h : ∀ m : ℕ, ∀ x ∈ S, ∀ y ∈ S, (y - x).degree = m → ∀ k : I, x k < y k →
      ∃ j : I, y j < x j ∧ x + Finsupp.single k 1 - Finsupp.single j 1 ∈ S ∧
        y - Finsupp.single k 1 + Finsupp.single j 1 ∈ S from
    h (b - a).degree a ha b hb rfl i hi
  intro m; refine Nat.strongRecOn m fun m ih x hx y hy hdeg k hxk ↦ ?_
  by_cases hle2 : m ≤ 2
  · exact symmetric_exchange_of_degree_le_two hS hx hy (hdeg ▸ hle2) hxk
  · have hex_p : ∃ p : I, x p < y p ∧ (p = k → x k + 1 < y k) := by
      by_cases h2 : x k + 1 < y k
      · exact ⟨k, hxk, fun _ ↦ h2⟩
      · have hle_yx : Finsupp.single k 1 ≤ y - x := by
          rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
        have hrem_pos : 0 < ((y - x) - Finsupp.single k 1).degree := by
          have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_yx)
          rw [map_add, Finsupp.degree_single, hdeg] at h; omega
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr
          (show (y - x) - Finsupp.single k 1 ≠ 0 from fun h0 ↦ by
            rw [h0, map_zero] at hrem_pos; omega)
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.tsub_apply,
          Finsupp.single_apply] at hp
        split_ifs at hp with hpk
        · subst hpk; omega
        · exact ⟨p, by omega, fun h ↦ absurd h.symm hpk⟩
    obtain ⟨p, hxp, hpk_cond⟩ := hex_p
    have z_lt_y : ∀ {q : I}, y q < x q →
        (x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) k < y k := fun {q} hyq ↦ by
      rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2
      · omega
      · subst h1; have := hpk_cond rfl; omega
      · omega
      · omega
    have j_lt_x : ∀ {q j : I}, y q < x q →
        y j < (x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) j → y j < x j ∧ j ≠ p :=
      fun {q j} hyq hjz ↦ by
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
          Finsupp.single_apply] at hjz
        split_ifs at hjz with h1 h2
        · subst h1 h2; omega
        · subst h1; omega
        · exact ⟨by omega, fun h ↦ h1 h.symm⟩
        · exact ⟨by omega, fun h ↦ h1 h.symm⟩
    obtain ⟨q₁, hyq₁, hz₁⟩ := hS.forward_exchange hx hy hxp
    have hstep1 := degree_tsub_step_add_one hxp hyq₁
    obtain ⟨j₁, hyj₁_z₁, hw₁, hy_j₁⟩ := ih _ (by omega) _ hz₁ y hy rfl k (z_lt_y hyq₁)
    obtain ⟨hyj₁, _⟩ := j_lt_x hyq₁ hyj₁_z₁
    by_cases hxj₁ : x + Finsupp.single k 1 - Finsupp.single j₁ 1 ∈ S
    · exact ⟨j₁, hyj₁, hxj₁, hy_j₁⟩
    · have hkq₁ : k ≠ q₁ := by rintro rfl; omega
      have hkj₁ : k ≠ j₁ := by rintro rfl; omega
      obtain ⟨r₁, hr₁_cases, hxr₁_mem, hw₁_r₁⟩ := step_two_exchange hS hx hkq₁ hkj₁ hw₁
      have hr₁_ne_j₁ : r₁ ≠ j₁ := fun h ↦ hxj₁ (h ▸ hxr₁_mem)
      have hr₁_eq_q₁ : r₁ = q₁ := hr₁_cases.resolve_right hr₁_ne_j₁
      have hq₁_ne_j₁ : q₁ ≠ j₁ := hr₁_eq_q₁ ▸ hr₁_ne_j₁
      have hz₂_eq : x + Finsupp.single p 1 - Finsupp.single j₁ 1 =
          ((x + Finsupp.single p 1 - Finsupp.single q₁ 1) +
            Finsupp.single k 1 - Finsupp.single j₁ 1) -
            Finsupp.single k 1 + Finsupp.single r₁ 1 := by
        subst hr₁_eq_q₁; ext v
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        have _ := hxp; have _ := hyq₁; have _ := hyj₁; have _ := hq₁_ne_j₁
        split_ifs <;> subst_vars <;> (try contradiction) <;> omega
      have hz₂ : x + Finsupp.single p 1 - Finsupp.single j₁ 1 ∈ S := hz₂_eq ▸ hw₁_r₁
      have hstep2 := degree_tsub_step_add_one hxp hyj₁
      obtain ⟨j₂, hyj₂_z₂, hw₂, hy_j₂⟩ := ih _ (by omega) _ hz₂ y hy rfl k (z_lt_y hyj₁)
      obtain ⟨hyj₂, _⟩ := j_lt_x hyj₁ hyj₂_z₂
      have hkj₂ : k ≠ j₂ := by rintro rfl; omega
      obtain ⟨r₂, hr₂_cases, hxr₂_mem, _⟩ := step_two_exchange hS hx hkj₁ hkj₂ hw₂
      rcases hr₂_cases with rfl | rfl
      · exact ⟨r₂, hyj₁, hxr₂_mem, hy_j₁⟩
      · exact ⟨r₂, hyj₂, hxr₂_mem, hy_j₂⟩

/-- Equivalence of $\mathrm{M}$-convexity with Murota's simultaneous symmetric exchange axiom. -/
theorem iff_symmetric_exchange {S : Set (I →₀ ℕ)} :
    IsMConvex S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, a i < b i →
      ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S ∧
        b - Finsupp.single i 1 + Finsupp.single j 1 ∈ S :=
  ⟨fun hS _ ha _ hb _ hi ↦ hS.symmetric_exchange ha hb hi,
    fun hSA ↦ iff_forward_exchange.mpr fun a ha b hb i hi ↦
      let ⟨j, hj, ha', _⟩ := hSA a ha b hb i hi; ⟨j, hj, ha'⟩⟩

/-- An elementary exchange step in $S \subseteq (I \to_0 \mathbb{N})$ moves from $a \in S$ to
$b = a + e_i - e_j \in S$ along distinct coordinates $i \ne j$ with $a_j \ge 1$. -/
def ElemStep (S : Set (I →₀ ℕ)) (a b : I →₀ ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ i j : I, i ≠ j ∧ 1 ≤ a j ∧ b = a + Finsupp.single i 1 - Finsupp.single j 1

lemma elemStep_def (S : Set (I →₀ ℕ)) (a b : I →₀ ℕ) :
    ElemStep S a b =
      (a ∈ S ∧ b ∈ S ∧
        ∃ i j : I, i ≠ j ∧ 1 ≤ a j ∧ b = a + Finsupp.single i 1 - Finsupp.single j 1) := by
  unfold ElemStep; rfl

@[simp, grind =]
lemma elemStep_iff {S : Set (I →₀ ℕ)} {a b : I →₀ ℕ} :
    ElemStep S a b ↔
      a ∈ S ∧ b ∈ S ∧
        ∃ i j : I, i ≠ j ∧ 1 ≤ a j ∧ b = a + Finsupp.single i 1 - Finsupp.single j 1 := by
  rw [elemStep_def]

/-- Connectivity of the elementary basis-exchange graph on any $\mathrm{M}$-convex set: any two
points $a, b \in S$ are joined by a finite sequence of elementary exchanges inside $S$. -/
theorem reflTransGen_elemStep {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {a b : I →₀ ℕ}
    (ha : a ∈ S) (hb : b ∈ S) : Relation.ReflTransGen (ElemStep S) a b := by
  classical
  suffices h : ∀ n : ℕ, ∀ x ∈ S, (b - x).degree = n → Relation.ReflTransGen (ElemStep S) x b from
    h (b - a).degree a ha rfl
  intro n; induction n with
  | zero =>
    intro x hx h0
    have hbx : b - x = 0 := (Finsupp.degree_eq_zero_iff _).mp h0
    have hxb : x - b = 0 := (Finsupp.degree_eq_zero_iff _).mp
      ((degree_tsub_eq_of_degree_eq (hS.degree_eq hb hx)).trans h0)
    have hEq : x = b := le_antisymm (tsub_eq_zero_iff_le.mp hxb) (tsub_eq_zero_iff_le.mp hbx)
    exact hEq ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    intro x hx hdeg
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (show b - x ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
    have hxi : x i < b i := by rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; omega
    obtain ⟨j, hbj, hx'⟩ := hS.forward_exchange hx hb hxi
    have hij : i ≠ j := by rintro rfl; omega
    have hstep : ElemStep S x (x + Finsupp.single i 1 - Finsupp.single j 1) :=
      elemStep_iff.mpr ⟨hx, hx', i, j, hij, by omega, rfl⟩
    have hlt := degree_tsub_step_add_one hxi hbj
    exact Relation.ReflTransGen.head hstep (ih _ hx' (by omega))

/-- Intersecting an $\mathrm{M}$-convex set with a coordinatewise upper box $\{a \mid \forall i,
a_i \le u_i\}$ preserves $\mathrm{M}$-convexity. -/
theorem upperTrunc {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (u : I → ℕ) :
    IsMConvex {a ∈ S | ∀ i : I, a i ≤ u i} := by
  classical
  rintro a ⟨ha, hau⟩ b ⟨hb, hbu⟩ i hbi
  obtain ⟨j, haj, hmem⟩ := hS a ha b hb i hbi
  refine ⟨j, haj, hmem, fun k ↦ ?_⟩
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  have _ := hau i; have _ := hau k; have _ := hbu j
  split_ifs <;> subst_vars <;> omega

/-- Intersecting an $\mathrm{M}$-convex set with a coordinatewise lower cone $\{a \mid \ell \le a\}$
preserves $\mathrm{M}$-convexity. -/
theorem lowerTrunc {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (ℓ : I →₀ ℕ) :
    IsMConvex {a ∈ S | ℓ ≤ a} := by
  classical
  rintro a ⟨ha, haℓ⟩ b ⟨hb, hbℓ⟩ i hbi
  obtain ⟨j, haj, hmem⟩ := hS a ha b hb i hbi
  refine ⟨j, haj, hmem, fun k ↦ ?_⟩
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  have _ := haℓ j; have _ := haℓ k; have _ := hbℓ i
  split_ifs <;> subst_vars <;> omega

/-- Translating an $\mathrm{M}$-convex set by a unit coordinate vector $e_k$ preserves
$\mathrm{M}$-convexity. -/
theorem add_single {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (k : I) :
    IsMConvex ((· + Finsupp.single k 1) '' S) := by
  classical
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ i hbi
  rw [Finsupp.add_apply, Finsupp.add_apply] at hbi
  obtain ⟨j, haj, hmem⟩ := hS a ha b hb i (by omega)
  refine ⟨j, by rw [Finsupp.add_apply, Finsupp.add_apply]; omega,
    a - Finsupp.single i 1 + Finsupp.single j 1, hmem, ?_⟩
  ext v
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

end SymmetricExchange

end IsMConvex

/-! ### 2. Lorentzian Truncations and Formal Variable Integration -/

namespace MvPolynomial

section UpperTrunc

variable {I R : Type*} [CommSemiring R]

/-- Coordinatewise upper truncation $\mathrm{trunc}_{\le u}(f) = \sum_{m \le u} f_m x^m$, retaining
monomials $x^m$ satisfying $m_i \le u_i$ for all $i \in I$. -/
noncomputable def upperTrunc (u : I → ℕ) (f : MvPolynomial I R) : MvPolynomial I R :=
  have := Classical.decPred fun m : I →₀ ℕ ↦ ∀ i : I, m i ≤ u i
  ∑ m ∈ f.support.filter (fun m ↦ ∀ i : I, m i ≤ u i), monomial m (f.coeff m)

lemma upperTrunc_def (u : I → ℕ) [DecidablePred fun m : I →₀ ℕ ↦ ∀ i : I, m i ≤ u i]
    (f : MvPolynomial I R) :
    upperTrunc u f = ∑ m ∈ f.support.filter (fun m ↦ ∀ i : I, m i ≤ u i), monomial m (f.coeff m) :=
  by
    unfold upperTrunc
    exact Finset.sum_congr (by congr 1) fun _ _ ↦ rfl

@[simp, grind =]
theorem coeff_upperTrunc (u : I → ℕ) (f : MvPolynomial I R) (m : I →₀ ℕ)
    [Decidable (∀ i : I, m i ≤ u i)] :
    (upperTrunc u f).coeff m = if ∀ i : I, m i ≤ u i then f.coeff m else 0 := by
  classical
  rw [upperTrunc_def, coeff_sum]; simp_rw [coeff_monomial]
  split_ifs with hle
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hb)
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hm, hle⟩) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : b = m) ↦
        False.elim (hm (h ▸ (Finset.mem_filter.mp hb).1)), notMem_support_iff.mp hm]
  · exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : b = m) ↦
      False.elim (hle (h ▸ (Finset.mem_filter.mp hb).2))

@[simp]
theorem upperTrunc_zero (u : I → ℕ) : upperTrunc u (0 : MvPolynomial I R) = 0 := by
  classical ext m; simp

@[simp]
theorem upperTrunc_add (u : I → ℕ) (f g : MvPolynomial I R) :
    upperTrunc u (f + g) = upperTrunc u f + upperTrunc u g := by
  classical
  ext m; by_cases h : ∀ i : I, m i ≤ u i <;> simp [coeff_upperTrunc, h]

@[simp]
theorem upperTrunc_smul (u : I → ℕ) (c : R) (f : MvPolynomial I R) :
    upperTrunc u (c • f) = c • upperTrunc u f := by
  classical
  ext m; by_cases h : ∀ i : I, m i ≤ u i <;> simp [coeff_upperTrunc, h]

@[simp]
theorem upperTrunc_monomial (u : I → ℕ) (m : I →₀ ℕ) (a : R) [Decidable (∀ i : I, m i ≤ u i)] :
    upperTrunc u (monomial m a) = if ∀ i : I, m i ≤ u i then monomial m a else 0 := by
  classical
  ext n; by_cases hm : ∀ i : I, m i ≤ u i <;> by_cases hn : ∀ i : I, n i ≤ u i <;>
    by_cases hmn : m = n
  · subst hmn; simp [coeff_upperTrunc, hm]
  · simp [coeff_upperTrunc, hm, hn, coeff_monomial, hmn]
  · subst hmn; exact absurd hm hn
  · simp [coeff_upperTrunc, hm, hn, coeff_monomial, hmn]
  · subst hmn; exact absurd hn hm
  · simp [coeff_upperTrunc, hm, hn, coeff_monomial, hmn]
  · subst hmn; simp [coeff_upperTrunc, hm]
  · simp [coeff_upperTrunc, hm, hn]

/-- Support of `MvPolynomial.upperTrunc` as a filtered `Finset`. -/
theorem support_upperTrunc (u : I → ℕ) [DecidablePred fun m : I →₀ ℕ ↦ ∀ i : I, m i ≤ u i]
    (f : MvPolynomial I R) :
    (upperTrunc u f).support = f.support.filter (fun m ↦ ∀ i : I, m i ≤ u i) := by
  ext m; rw [mem_support_iff, Finset.mem_filter, mem_support_iff, coeff_upperTrunc]
  split_ifs with h <;> simp [h]

/-- Support of `MvPolynomial.upperTrunc` as a subset of $I \to_0 \mathbb{N}$. -/
theorem coe_support_upperTrunc (u : I → ℕ) (f : MvPolynomial I R) :
    ((upperTrunc u f).support : Set (I →₀ ℕ)) =
      {m : I →₀ ℕ | m ∈ (f.support : Set (I →₀ ℕ)) ∧ ∀ i : I, m i ≤ u i} := by
  classical
  ext m; simp [mem_support_iff, coeff_upperTrunc]
  by_cases h : ∀ i : I, m i ≤ u i <;> simp [h]

/-- Coordinatewise upper truncation preserves homogeneity of degree $d$. -/
theorem IsHomogeneous.upperTrunc {d : ℕ} {f : MvPolynomial I R} (hf : f.IsHomogeneous d)
    (u : I → ℕ) : (MvPolynomial.upperTrunc u f).IsHomogeneous d := by
  classical
  intro m hm; rw [coeff_upperTrunc] at hm
  split_ifs at hm with h <;> [exact hf hm; exact absurd rfl hm]

/-- Partial differentiation of an upper truncation lowers the $i$-th cap by $1$ (and vanishes when
$u_i = 0$). -/
theorem pderiv_upperTrunc [DecidableEq I] (u : I → ℕ) (i : I) (f : MvPolynomial I R) :
    pderiv i (upperTrunc u f) =
      if u i = 0 then 0 else upperTrunc (Function.update u i (u i - 1)) (pderiv i f) := by
  classical
  ext m; split_ifs with hui
  · rw [coeff_pderiv, coeff_upperTrunc, ite_eq_right_iff.mpr fun hle ↦ by
      have h := hle i; simp [hui] at h, zero_mul]
    simp
  · rw [coeff_pderiv, coeff_upperTrunc, coeff_upperTrunc, coeff_pderiv]
    have hiff : (∀ k : I, (m + Finsupp.single i (1 : ℕ)) k ≤ u k) ↔
        (∀ k : I, m k ≤ Function.update u i (u i - 1) k) := by
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h k; rw [Finsupp.add_apply] at hk
        by_cases hki : k = i
        · rw [hki, Finsupp.single_eq_same] at hk; rw [hki, Function.update_self]; omega
        · rw [Finsupp.single_eq_of_ne hki] at hk; rw [Function.update_of_ne hki]; omega
      · have hk := h k; rw [Finsupp.add_apply]
        by_cases hki : k = i
        · rw [hki, Function.update_self] at hk; rw [hki, Finsupp.single_eq_same]; omega
        · rw [Function.update_of_ne hki] at hk; rw [Finsupp.single_eq_of_ne hki]; omega
    by_cases h2 : ∀ k : I, m k ≤ Function.update u i (u i - 1) k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr h2) h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]

end UpperTrunc

section UpperTruncLorentzian

/-- **Ross–Süß–Wannerer Upper-Truncation Theorem**: for every degree-$d$ Lorentzian polynomial $f$
over a linearly ordered field $K$ and every upper bound $u : I \to \mathbb{N}$, the coordinatewise
upper truncation $\mathrm{trunc}_{\le u}(f)$ is Lorentzian of degree $d$. -/
theorem IsLorentzian.upperTrunc {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) (u : I → ℕ) :
    (MvPolynomial.upperTrunc u f).IsLorentzian d := by
  classical
  induction d generalizing f u with
  | zero =>
    refine isLorentzian_zero_iff.mpr ⟨hf.isHomogeneous.upperTrunc u, fun m ↦ ?_⟩
    rw [coeff_upperTrunc]; split_ifs <;> [exact hf.coeff_nonneg m; exact le_rfl]
  | succ d ih =>
    rcases d with _ | _ | d
    · refine isLorentzian_one_iff.mpr ⟨hf.isHomogeneous.upperTrunc u, fun m ↦ ?_⟩
      rw [coeff_upperTrunc]; split_ifs <;> [exact hf.coeff_nonneg m; exact le_rfl]
    · refine isLorentzian_two_iff.mpr ⟨hf.isHomogeneous.upperTrunc u, fun m ↦ ?_, ?_, ?_⟩
      · rw [coeff_upperTrunc]; split_ifs <;> [exact hf.coeff_nonneg m; exact le_rfl]
      · let π : (I → K) →ₗ[K] (I → K) :=
          { toFun := fun x k ↦ if u k = 0 then 0 else x k
            map_add' := fun x y ↦ _root_.funext fun k ↦ by dsimp; split_ifs <;> simp
            map_smul' := fun c x ↦ _root_.funext fun k ↦ by dsimp; split_ifs <;> simp }
        have heval_le : ∀ x : I → K, eval x (MvPolynomial.upperTrunc u f) ≤ eval (π x) f :=
          fun x ↦ by
            rw [eval_eq, eval_eq]
            have hsub : (MvPolynomial.upperTrunc u f).support ⊆ f.support := by
              rw [support_upperTrunc]; exact Finset.filter_subset _ _
            rw [Finset.sum_subset hsub fun m _ hm ↦ by rw [notMem_support_iff.mp hm, zero_mul]]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [coeff_upperTrunc]; split_ifs with hle
            · refine le_of_eq (congrArg (f.coeff m * ·) (Finset.prod_congr rfl fun k hk ↦ ?_))
              have hmk : 1 ≤ m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              have huk : u k ≠ 0 := by have := hle k; omega
              simp [π, huk]
            · rw [zero_mul]
              by_cases hex0 : ∃ k ∈ m.support, u k = 0
              · obtain ⟨k, hk, huk0⟩ := hex0
                have hmk : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
                rw [Finset.prod_eq_zero hk (by simp [π, huk0, zero_pow hmk]), mul_zero]
              · push Not at hex0 hle
                obtain ⟨i, hi_gt⟩ := hle
                have hi_supp : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
                have hui_pos : 1 ≤ u i := Nat.pos_of_ne_zero (hex0 i hi_supp)
                have hm_deg : m.degree = 2 := by
                  rw [Finsupp.degree_apply]
                  exact (hf.isHomogeneous.degree_eq_sum_deg_support hm).symm
                have hge : Finsupp.single i (2 : ℕ) ≤ m := Finsupp.single_le_iff.mpr (by omega)
                have hm_eq : m = Finsupp.single i (2 : ℕ) := by
                  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hge)
                  rw [map_add, Finsupp.degree_single, hm_deg] at h
                  have h0 := (Finsupp.degree_eq_zero_iff (m - Finsupp.single i 2)).mp (by omega)
                  simpa [h0] using (tsub_add_cancel_of_le hge).symm
                refine mul_nonneg (hf.coeff_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_)
                rw [hm_eq, Finsupp.single_apply]
                split_ifs
                · exact _root_.sq_nonneg _
                · rw [pow_zero]; exact zero_le_one
        have hH := (isLorentzian_two_iff.mp hf).2.2.1
        rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
          QuadraticForm.hasLorentzianBound_iff_exists_ker] at hH ⊢
        obtain ⟨φ, hφ⟩ := hH
        refine ⟨φ.comp π, fun x hx ↦ ?_⟩
        rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval (hf.isHomogeneous.upperTrunc u) x]
        exact (mul_le_mul_of_nonneg_left (heval_le x) (by norm_num)).trans
          ((scalarHessian_toQuadraticForm'_eq_two_mul_eval hf.isHomogeneous (π x)).symm.trans_le
            (hφ (π x) hx))
      · rw [coe_support_upperTrunc]; exact hf.isMConvex_support.upperTrunc u
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨hf.isHomogeneous.upperTrunc u, ?_, fun i ↦ ?_⟩
      · rw [coe_support_upperTrunc]; exact hf.isMConvex_support.upperTrunc u
      · rw [pderiv_upperTrunc]
        split_ifs with hui
        · exact isLorentzian_zero (d + 2)
        · exact ih (hf.pderiv i) (Function.update u i (u i - 1))

end UpperTruncLorentzian
end MvPolynomial
