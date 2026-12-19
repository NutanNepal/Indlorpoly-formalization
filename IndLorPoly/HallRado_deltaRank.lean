/-
A proved uniform-polymatroid case of the corrected Hall--Rado converse.

The general `mcdiarmid` axiom in `HallRado_feasibility.lean` is not used here.
-/
import IndLorPoly.HallRado_feasibility

open Finset
open scoped BigOperators

namespace IndLorPoly.HallRado

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- For a nonempty uniform polymatroid, every induced-base point admits an
`ℰ`-matching from a base point, provided the sets `ℰ j` cover the ground set.
The construction puts all demand of a column on one chosen element of that column. -/
theorem mcdiarmid_deltaRank (N r : ℕ) (ℰ : L → Finset (Fin N))
    (hcover : (univ : Finset L).biUnion ℰ = univ) (δ : L → ℕ)
    (hδ : InBase (inducedRank (deltaRank N r) ℰ) δ) :
    ∃ γ : Fin N → ℕ, InBase (deltaRank N r) γ ∧ AdmitsEMatching ℰ γ δ := by
  classical
  by_cases hN : N = 0
  · subst N
    have htotal : ∑ j, δ j = 0 := by
      have h := hδ.2
      rw [inducedRank, show (univ : Finset L).biUnion ℰ = ∅ by
          ext e
          exact e.elim0, deltaRank, if_pos rfl] at h
      exact h
    have hδzero : ∀ j, δ j = 0 := by
      intro j
      exact (sum_eq_zero_iff.mp htotal) j (mem_univ j)
    refine ⟨fun _ => 0, ?_, fun _ _ => 0, ?_⟩
    · constructor
      · intro A
        have hA : A = ∅ := by
          ext e
          exact e.elim0
        simp [hA, deltaRank]
      · simpa [deltaRank] using htotal
    · refine ⟨by simp, by simp, ?_⟩
      intro j
      simp [hδzero j]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let e0 : Fin N := ⟨0, hNpos⟩
    have huniv : (univ : Finset (Fin N)) ≠ ∅ := by
      intro h
      have : e0 ∈ (∅ : Finset (Fin N)) := h ▸ mem_univ e0
      simpa using this
    have htotal : ∑ j, δ j = r := by
      simpa [inducedRank, hcover, deltaRank, huniv] using hδ.2
    have hδzero_of_empty : ∀ j, ℰ j = ∅ → δ j = 0 := by
      intro j hj
      have hbound := hδ.1 {j}
      have hzero : δ j = 0 := by
        simpa [inducedRank, hj, deltaRank] using hbound
      exact hzero
    let pick : L → Fin N := fun j =>
      if h : (ℰ j).Nonempty then h.choose else e0
    let w : Fin N → L → ℕ := fun e j => if e = pick j then δ j else 0
    let γ : Fin N → ℕ := fun e => ∑ j, w e j
    have hcol : ∀ j, ∑ e, w e j = δ j := by
      intro j
      simp [w]
    have htotalγ : ∑ e, γ e = r := by
      calc
        ∑ e, γ e = ∑ e, ∑ j, w e j := rfl
        _ = ∑ j, ∑ e, w e j := sum_comm
        _ = ∑ j, δ j := sum_congr rfl fun j _ => hcol j
        _ = r := htotal
    refine ⟨γ, ?_, w, ?_⟩
    · constructor
      · intro A
        by_cases hA : A = ∅
        · simp [hA, deltaRank]
        · rw [deltaRank, if_neg hA, ← htotalγ]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ A)
            (fun _ _ _ => Nat.zero_le _)
      · simpa [deltaRank, huniv] using htotalγ
    · refine ⟨?_, fun _ => rfl, hcol⟩
      intro e j hw
      by_cases he : e = pick j
      · have hδj : δ j ≠ 0 := by
          intro hj
          simp [w, he, hj] at hw
        by_cases hset : (ℰ j).Nonempty
        · have hp : pick j = hset.choose := dif_pos hset
          rw [he, hp]
          exact hset.choose_spec
        · have hempty : ℰ j = ∅ := not_nonempty_iff_eq_empty.mp hset
          exact (hδj (hδzero_of_empty j hempty)).elim
      · simp [w, he] at hw

/-- Proposition 2.3, fully proved for the uniform polymatroid. -/
theorem inBase_induced_iff_deltaRank (N r : ℕ) (ℰ : L → Finset (Fin N))
    (hcover : (univ : Finset L).biUnion ℰ = univ) (δ : L → ℕ) :
    InBase (inducedRank (deltaRank N r) ℰ) δ ↔
      ∃ γ : Fin N → ℕ, InBase (deltaRank N r) γ ∧ AdmitsEMatching ℰ γ δ := by
  constructor
  · exact mcdiarmid_deltaRank N r ℰ hcover δ
  · rintro ⟨γ, hγ, w, hw⟩
    exact inBase_induced_of_admits hcover hw hγ

#print axioms mcdiarmid_deltaRank
#print axioms inBase_induced_iff_deltaRank

end IndLorPoly.HallRado
