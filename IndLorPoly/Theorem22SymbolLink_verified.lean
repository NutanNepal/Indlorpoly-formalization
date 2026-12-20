module

/-
Integration of the proved graph/base-polytope forward implication with the
symbol support defined in `IndLorPoly.Symbol_verified`.
-/
public import IndLorPoly.BlockMatching
public import IndLorPoly.Symbol_verified

@[expose] public section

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

/-- The singleton rank inequality bounds the exponent of each left variable.
This bound does not require the lifting hypothesis. -/
lemma left_exponent_le {m n : ℕ} (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ)
    {δ : Fin m ⊕ Fin n → ℕ}
    (h : InBase (inducedRank (graphRank S κ) (incident S)) δ) (i : Fin m) :
    δ (.inl i) ≤ κ i := by
  classical
  have hi := h.1 {Sum.inl i}
  rw [Finset.sum_singleton, inducedRank, Finset.singleton_biUnion] at hi
  have he : incident S (.inl i) = fiber (leftEndpoint S) i := by ext; simp
  rw [he, graphRank, directSumUniformRank_fiber] at hi
  exact hi.trans (by unfold fiberTarget; split <;> simp)

/-- Lattice-point step of Theorem 2.2 for left-covered systems. -/
theorem mem_symLattice_iff_inBase_induced
    {m n : ℕ} (S : Fin n → Finset (Fin m)) (hS : LeftCover S) (κ : Fin m → ℕ)
    (p : (Fin n → ℕ) × (Fin m → ℕ)) :
    p ∈ Symbol.symLattice S κ ↔
      InBase (inducedRank (graphRank S κ) (incident S)) (Sum.elim p.2 p.1) := by
  refine ⟨inBase_induced_of_mem_symLattice S hS κ, fun hp => ?_⟩
  have hle : p.2 ≤ κ := fun i => left_exponent_le S κ hp i
  have hsub : κ - (κ - p.2) = p.2 := tsub_tsub_cancel_of_le hle
  have hbox : ∀ i, (κ - p.2) i ≤ κ i := fun i => Nat.sub_le _ _
  refine Symbol.mem_symLattice.mpr ⟨κ - p.2, Symbol.mem_boxFinset.mpr hbox, ?_, hsub⟩
  apply smatching_of_exists_graph_base_ematching S hS hbox
  have he : vertexDegree κ (κ - p.2) p.1 = Sum.elim p.2 p.1 := by
    rw [← show Sum.elim (κ - (κ - p.2)) p.1 = Sum.elim p.2 p.1 by rw [hsub]]
    funext v
    cases v <;> rfl
  rw [he]
  exact mcdiarmid_directSumUniform (leftEndpoint S) κ (incident S)
    (isPolyRank_directSumUniform _ _) (incident_cover S) _ hp

end IndLorPoly.Theorem22Core
