module

public import IndLorPoly.HallRado_feasibility
public import IndLorPoly.Vendor.LorentzianSupport

/-! # Exchange for the integer bases of a polymatroid -/

@[expose] public section

open Finset

namespace IndLorPoly.HallRado

variable {E : Type*} [Fintype E] [DecidableEq E] {r : Finset E → ℕ}

/-- Integer bases satisfy the exchange property. If aᵢ > bᵢ, choose j with
aⱼ < bⱼ outside the largest a-tight set avoiding i. Then no tight set
obstructs moving one unit from i to j. -/
theorem IsPolyRank.isMConvex_inBase (hr : IsPolyRank r) :
    IsMConvex {x : E →₀ ℕ | InBase r x} := by
  classical
  intro a ha b hb i hi
  change InBase r a at ha
  change InBase r b at hb
  let F := univ.filter fun A : Finset E => i ∉ A ∧ ∑ e ∈ A, a e = r A
  have h0 : ∅ ∈ F := by simp [F, hr.empty]
  obtain ⟨A, hA, hmax⟩ := exists_max_image F Finset.card ⟨∅, h0⟩
  obtain ⟨hiA, ht⟩ := (mem_filter.mp hA).2
  have hsub (B : Finset E) (hiB : i ∉ B) (hB : ∑ e ∈ B, a e = r B) : B ⊆ A := by
    have hu : A ∪ B ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, by simp [hiA, hiB], ?_⟩
      -- Submodularity forces the union of two tight sets to be tight.
      have hsum : (∑ e ∈ A ∪ B, a e) + ∑ e ∈ A ∩ B, a e =
          (∑ e ∈ A, a e) + ∑ e ∈ B, a e := sum_union_inter
      have := hr.submod A B
      have := ha.1 (A ∩ B)
      have := ha.1 (A ∪ B)
      omega
    exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left (hmax _ hu)).symm
  obtain ⟨j, hjA, hj⟩ : ∃ j ∈ Aᶜ, a j < b j := by
    by_contra! h
    have hlt := sum_lt_sum h ⟨i, mem_compl.mpr hiA, hi⟩
    have hle := hb.1 A
    have sa := sum_add_sum_compl A (fun e => a e)
    have sb := sum_add_sum_compl A (fun e => b e)
    rw [ha.2] at sa
    rw [hb.2] at sb
    omega
  let z := a - Finsupp.single i 1 + Finsupp.single j 1
  have hz (B : Finset E) : (∑ e ∈ B, z e) + (if i ∈ B then 1 else 0) =
      (∑ e ∈ B, a e) + (if j ∈ B then 1 else 0) := by
    have he (k : E) : ∑ e ∈ B, (Finsupp.single k 1 : E →₀ ℕ) e =
        if k ∈ B then 1 else 0 := by simp [Finsupp.single_apply]
    rw [← he, ← he, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hle : (Finsupp.single i 1 : E →₀ ℕ) ≤ a := Finsupp.single_le_iff.mpr (by omega)
    simp only [z, Finsupp.add_apply, Finsupp.tsub_apply]
    have := hle e
    omega
  refine ⟨j, hj, ?_⟩
  change InBase r z
  constructor
  · intro B
    have h := hz B
    have hle := ha.1 B
    split_ifs at h with hiB hjB hjB
    · omega
    · omega
    · by_cases htB : ∑ e ∈ B, a e = r B
      · exact (mem_compl.mp hjA (hsub B hiB htB hjB)).elim
      · omega
    · omega
  · simpa [ha.2] using hz univ

end IndLorPoly.HallRado
