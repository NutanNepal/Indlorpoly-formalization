module

public import IndLorPoly.Theorem22Core_verified

@[expose] public section

open Finset
open scoped BigOperators

namespace IndLorPoly.Theorem22Core

open IndLorPoly.HallRado

/-- The uncovered-left-vertex example showing why the graph construction in the
paper's proof of Theorem 2.2 needs an additional hypothesis at empty fibres.
With one vertex on each side, no edges and `κ = 1`, `(0,0)` admits an
S-matching, but `(κ,0)` is not in the stated induced base polytope. -/
theorem uncovered_left_vertex_counterexample :
    let S : Fin 1 → Finset (Fin 1) := fun _ => ∅
    let κ : Fin 1 → ℕ := fun _ => 1
    let z : Fin 1 → ℕ := fun _ => 0
    SMatching S z z ∧
      ¬ InBase (inducedRank (graphRank S κ) (incident S)) (vertexDegree κ z z) := by
  classical
  intro S κ z
  constructor
  · refine ⟨0, ?_, ?_, ?_⟩ <;> simp [z]
  · intro hbase
    have htotal := hbase.2
    rw [inducedRank, incident_cover, graphRank, directSumUniformRank_univ] at htotal
    have hempty : ∀ i, fiber (leftEndpoint S) i = ∅ := by
      intro i
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hs := e.2
      simp [S] at hs
    simp [Fintype.sum_sum_type, vertexDegree, fiberTarget, hempty, κ, z] at htotal

end IndLorPoly.Theorem22Core
