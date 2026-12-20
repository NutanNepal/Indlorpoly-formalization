module

public import IndLorPoly.HallRado_feasibility

@[expose] public section

/-! # Linear realizability by subspace arrangements

Use the subspace-sum formulation of rank. In the projection formulation of
the paper, the corresponding subspaces are the images of the dual projections.
-/

namespace IndLorPoly

variable {E I : Type*} {K : Type*} [Field K]

/-- A representation in a finite-dimensional coordinate space over K. -/
def LinearlyRealizable (K : Type*) [Field K] (rk : Finset E → ℕ) : Prop :=
  ∃ (d : ℕ) (V : E → Submodule K (Fin d → K)),
    ∀ A : Finset E, rk A = Module.finrank K ↥(A.sup V)

/-- Replace each index by the sum of the subspaces in its set. -/
theorem LinearlyRealizable.induced [DecidableEq E] [DecidableEq I]
    {rk : Finset E → ℕ} (h : LinearlyRealizable K rk) (S : I → Finset E) :
    LinearlyRealizable K (HallRado.inducedRank rk S) := by
  obtain ⟨d, V, hV⟩ := h
  refine ⟨d, fun i => (S i).sup V, fun A => ?_⟩
  rw [HallRado.inducedRank, hV, Finset.sup_biUnion]

/-- Every nonempty subset spans the entire r-dimensional ambient space. -/
theorem linearlyRealizable_deltaRank (K : Type*) [Field K] (N r : ℕ) :
    LinearlyRealizable K (HallRado.deltaRank N r) := by
  refine ⟨r, fun _ => ⊤, fun A => ?_⟩
  by_cases h : A = ∅
  · subst A
    rw [Finset.sup_empty]
    simp [HallRado.deltaRank]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have ht : A.sup (fun _ => (⊤ : Submodule K (Fin r → K))) = ⊤ :=
      top_unique (Finset.le_sup (f := fun _ => (⊤ : Submodule K (Fin r → K))) hi)
    rw [ht]
    simp [HallRado.deltaRank, h]

end IndLorPoly
