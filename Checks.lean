module

public meta import IndLorPoly.Computable
public import IndLorPoly
public import IndLorPoly.HallRado_counterexample
public import IndLorPoly.Theorem22Counterexample_verified

open IndLorPoly IndLorPoly.Computable

-- Example 1.4. The last count includes all matrices with the prescribed column sums.
#guard (gammaEdges ex14).card == 8
#guard (SMatch ex14 ex14α).card == 36
#guard (smatchBetas ex14 ex14α).card == 17
#guard ((SMatch ex14 ex14α).filter (fun w => colSum w = ex14β)).card == 5

-- There is one empty matching even when the right vertex set is empty.
example (S : Fin 0 → Finset (Fin 1)) : CT S ∅ = 1 := by
  classical
  have h : AdmitsSMatching S ∅ ∅ :=
    ⟨Equiv.equivOfIsEmpty _ _, fun t => Fin.elim0 t.val⟩
  rw [CT_eq_filter]
  simp [Finset.filter_singleton, h]

-- Concrete statements and the dependencies of the two Lorentzian proofs.
#check IndLorPoly.Theorem_1_3_lorentzian
#check IndLorPoly.Theorem_1_1_lorentzian
#print axioms IndLorPoly.Theorem_1_3_lorentzian
#print axioms IndLorPoly.Theorem_1_1_lorentzian
#print axioms IndLorPoly.Symbol.isLorentzian_symbolIS
#print axioms MvPolynomial.IsLorentzian.map_of_boundedSymbol
#print axioms MvPolynomial.isLorentzian_expGenPoly
#print axioms MvPolynomial.IsLorentzian.upperTrunc

#print axioms IndLorPoly.maf_IS_elementary
#print axioms IndLorPoly.Theorem_1_1_of_symbol
#print axioms IndLorPoly.Theorem_1_3_of_symbol
#print axioms IndLorPoly.LinearlyRealizable.induced
#print axioms IndLorPoly.linearlyRealizable_deltaRank
#print axioms IndLorPoly.HallRado.mcdiarmid_deltaRank
#print axioms IndLorPoly.Theorem22Core.mem_symLattice_iff_inBase_induced
#print axioms IndLorPoly.Theorem22Core.mcdiarmid_directSumUniform
#print axioms IndLorPoly.Symbol.theorem_2_2

-- An isolated input retains its full capacity in the auxiliary exponent.
example (κ : Fin 1 → ℕ) :
    HallRado.InBase (Symbol.symbolRank (fun _ : Fin 0 => ∅) κ)
      (Sum.elim (0 : Fin 0 → ℕ) κ) := by
  apply (Symbol.mem_symLattice_iff_inBase _ κ (0, κ)).mp
  refine Symbol.mem_symLattice.mpr ⟨0, Symbol.mem_boxFinset.mpr (by simp), ?_, by simp⟩
  exact ⟨0, by simp, by simp, by simp⟩
