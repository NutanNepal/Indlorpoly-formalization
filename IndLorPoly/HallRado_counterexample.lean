module

/- Counterexample to the unguarded McDiarmid statement. -/
public import IndLorPoly.HallRado_feasibility

@[expose] public section

open Finset
open scoped BigOperators

namespace IndLorPoly.HallRado

/-- The unguarded proposition asserted before `mcdiarmid` was repaired with `hcover`. -/
def UncoveredMcDiarmidStatement : Prop :=
  ∀ {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (rk : Finset E → ℕ), IsPolyRank rk → ∀ (ℰ : L → Finset E) (δ : L → ℕ),
    InBase (inducedRank rk ℰ) δ →
      ∃ γ : E → ℕ, InBase rk γ ∧ AdmitsEMatching ℰ γ δ

/-- `E = L = Fin 1`, `rk = Δ¹_[1]`, `ℰ = ∅`, and `δ = 0` refute the
unguarded statement. This proof never invokes `mcdiarmid`. -/
theorem uncovered_mcdiarmid_statement_false : ¬ UncoveredMcDiarmidStatement := by
  intro h
  have hδ : InBase (inducedRank (deltaRank 1 1) (fun _ : Fin 1 => (∅ : Finset (Fin 1))))
      (fun _ => 0) := by
    simp [InBase, inducedRank, deltaRank]
  obtain ⟨γ, hγ, w, hw⟩ := h (deltaRank 1 1) (deltaRank_isPolyRank 1 1)
    (fun _ : Fin 1 => (∅ : Finset (Fin 1))) (fun _ => 0) hδ
  have hzero : γ 0 = 0 := by
    rw [← hw.2.1 0]
    apply sum_eq_zero
    intro j _
    by_contra hn
    have hm := hw.1 0 j hn
    simp at hm
  have hone : γ 0 = 1 := by
    have hsum := (inBase_deltaRank_iff 1 1 zero_lt_one γ).mp hγ
    simpa using hsum
  omega

#print axioms uncovered_mcdiarmid_statement_false

end IndLorPoly.HallRado
