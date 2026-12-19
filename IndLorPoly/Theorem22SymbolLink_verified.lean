/-
Integration of the proved graph/base-polytope forward implication with the
symbol support defined in `IndLorPoly.Symbol_verified`.
-/
import IndLorPoly.Theorem22Core_verified
import IndLorPoly.Symbol_verified

open Finset
open scoped BigOperators

namespace IndLorPoly.Theorem22Core

open IndLorPoly.HallRado

/-- Every lattice point occurring in the support of `sym_{I_S}` lies in the
base polytope of the induced polymatroid constructed in the proof of Theorem
2.2.  This uses the proved easy direction of Proposition 2.3 only. -/
theorem inBase_induced_of_mem_symLattice
    {m n : ℕ} (S : Fin n → Finset (Fin m)) (hS : LeftCover S) (κ : Fin m → ℕ)
    {p : (Fin n → ℕ) × (Fin m → ℕ)} (hp : p ∈ Symbol.symLattice S κ) :
    InBase (inducedRank (graphRank S κ) (incident S)) (Sum.elim p.2 p.1) := by
  obtain ⟨α, hαbox, hmatch, hδ⟩ := (Symbol.mem_symLattice).mp hp
  have hα : ∀ i, α i ≤ κ i := Symbol.mem_boxFinset.mp hαbox
  have hbase := inBase_induced_of_smatching S hS hα hmatch
  rw [← hδ]
  have heq : Sum.elim (κ - α) p.1 = vertexDegree κ α p.1 := by
    funext v
    cases v <;> rfl
  rw [heq]
  exact hbase

end IndLorPoly.Theorem22Core
