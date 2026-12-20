module

/-
The exact EGF form of the symbol computation in Eur--Nepal--Qin, §2.

This file adds the single-set identity needed to apply Theorem 2.2: the existing
`symbolIS_eq_latticeEGF` is a sum over the fibres `symLatticeFam`, whereas the
polymatroid realization theorem concerns the one finite set `symLattice`.
No axioms or statement changes are introduced.
-/
public import IndLorPoly.Symbol_verified

@[expose] public section

open MvPolynomial Finset
open Classical

namespace IndLorPoly.Symbol

variable {m n : ℕ}

/-- Distinct fibres of `symLattice` over the box are disjoint.  Indeed, on the
box, `α` is recovered from the second coordinate `κ - α` by subtracting from `κ`
again. -/
lemma symLatticeFam_pairwiseDisjoint (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    (↑(boxFinset κ) : Set (Fin m → ℕ)).PairwiseDisjoint (symLatticeFam S κ) := by
  intro α hα α' hα' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  simp only [symLatticeFam, Finset.mem_image, mem_matchingBetas] at hp hp'
  obtain ⟨β, hβ, rfl⟩ := hp
  obtain ⟨β', hβ', heq⟩ := hp'
  have hδ : κ - α' = κ - α := congrArg Prod.snd heq
  have hrecover := congrArg (fun δ : Fin m → ℕ => κ - δ) hδ
  rw [sub_sub_self_vec (mem_boxFinset.mp hα'),
    sub_sub_self_vec (mem_boxFinset.mp hα)] at hrecover
  exact hne hrecover.symm

/-- The divided-power EGF over `symLattice` decomposes into exactly the fibres
used in `symbolIS_eq_latticeEGF`. -/
lemma EGF_symLattice_eq_sum_fibres (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    EGF (symLattice S κ) =
      ∑ α ∈ boxFinset κ, ∑ p ∈ symLatticeFam S κ α,
        MvPolynomial.C ((vecFact p.1 * vecFact p.2)⁻¹) *
          (∏ j, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.1 j) *
            ∏ i, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) ℝ) ^ p.2 i := by
  rw [EGF, symLattice_eq_biUnion,
    Finset.sum_biUnion (symLatticeFam_pairwiseDisjoint S κ)]

/-- **Exact EGF identity (paper §2).**  The symbol of `I_S` is `κ!` times the
exponential generating function of the single lattice-point set `symLattice S κ`.
Here `EGF` uses divided powers `y^β u^δ / (β! δ!)`, so the scalar `κ!` is precisely
the one in the paper's displayed symbol computation. -/
theorem symbolIS_eq_scaled_latticeEGF (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    symbolIS S κ = MvPolynomial.C (vecFact κ) * EGF (symLattice S κ) := by
  rw [symbolIS_eq_latticeEGF, EGF_symLattice_eq_sum_fibres]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun p _ => ?_))
  rw [MvPolynomial.C_mul]
  ring

/-- The same identity in scalar-action notation, convenient for transporting
realizability hypotheses from an EGF to `symbolIS`. -/
theorem symbolIS_eq_smul_latticeEGF (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    symbolIS S κ = vecFact κ • EGF (symLattice S κ) := by
  rw [symbolIS_eq_scaled_latticeEGF, MvPolynomial.smul_eq_C_mul]

end IndLorPoly.Symbol
