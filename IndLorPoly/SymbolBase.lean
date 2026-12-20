module

public import IndLorPoly.BlockMatching
public import IndLorPoly.SymbolEGF_verified

/-! # A base polytope for the symbol without a cover assumption

Give input i a block of κ i coordinates. Output j can use the blocks in S j.
The auxiliary variable u i can use precisely block i, so it accounts for the
unused capacity even when i has no neighbor.
-/

@[expose] public section

open Finset

namespace IndLorPoly.Symbol

open HallRado Theorem22Core

variable {m n : ℕ}

/-- In symbol variable order, the first summand indexes y and the second u. -/
def neighborhoods (S : Fin n → Finset (Fin m)) : Fin n ⊕ Fin m → Finset (Fin m) :=
  Sum.elim S fun i => {i}

lemma neighborhoods_cover (S : Fin n → Finset (Fin m)) :
    univ.biUnion (neighborhoods S) = univ := by
  apply eq_univ_of_forall
  intro i
  exact mem_biUnion.mpr ⟨.inr i, mem_univ _, mem_singleton_self _⟩

/-- Rank of a set of variables is the total capacity of the blocks it meets. -/
noncomputable def symbolRank (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :=
  HallRado.inducedRank (directSumUniformRank id κ) (neighborhoods S)

private lemma capacity_isPolyRank (κ : Fin m → ℕ) :
    IsPolyRank (directSumUniformRank id κ) := by
  have h := isPolyRank_directSumUniform (id : Fin m → Fin m) κ
  rw [Subsingleton.elim (fun a b : Fin m => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin m))] at h
  exact h

theorem symbolRank_isPolyRank (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    IsPolyRank (symbolRank S κ) := by
  have h := capacity_isPolyRank κ
  let N := neighborhoods S
  refine ⟨by simp [symbolRank, HallRado.inducedRank], ?_, ?_⟩
  · intro A B hAB
    exact h.mono _ _ (biUnion_subset_biUnion_of_subset_left N hAB)
  · intro A B
    have hs : (A ∩ B).biUnion N ⊆ A.biUnion N ∩ B.biUnion N :=
      subset_inter (biUnion_subset_biUnion_of_subset_left N inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left N inter_subset_right)
    unfold symbolRank HallRado.inducedRank
    rw [union_biUnion]
    exact (Nat.add_le_add_left (h.mono _ _ hs) _).trans (h.submod _ _)

theorem symbolRank_realizable (K : Type*) [Field K]
    (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    LinearlyRealizable K (symbolRank S κ) :=
  (linearlyRealizable_directSumUniform K id κ).induced (neighborhoods S)

private lemma inBase_id_iff (κ γ : Fin m → ℕ) :
    HallRado.InBase (directSumUniformRank id κ) γ ↔ γ = κ := by
  have he (i : Fin m) : fiber id i = {i} := by ext; simp
  rw [inBase_directSumUniform_iff, funext_iff]
  simp [fiberTarget, he]

private lemma base_iff_matching (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ)
    (δ : Fin n ⊕ Fin m → ℕ) :
    HallRado.InBase (symbolRank S κ) δ ↔ AdmitsEMatching (neighborhoods S) κ δ := by
  rw [symbolRank, inBase_induced_iff (capacity_isPolyRank κ)
    (neighborhoods S) (neighborhoods_cover S) (mcdiarmid_directSumUniform _ _ _)]
  simp only [inBase_id_iff, exists_eq_left]

/-- Matching exponents are exactly the integer bases, including for isolated inputs. -/
theorem mem_symLattice_iff_inBase (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ)
    (p : (Fin n → ℕ) × (Fin m → ℕ)) :
    p ∈ symLattice S κ ↔ HallRado.InBase (symbolRank S κ) (Sum.elim p.1 p.2) := by
  rw [mem_symLattice, base_iff_matching]
  constructor
  · rintro ⟨α, hα, ⟨W, hW, hrow, hcol⟩, hδ⟩
    let w (i : Fin m) : Fin n ⊕ Fin m → ℕ :=
      Sum.elim (W i) fun k => if i = k then p.2 k else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i v hv
      cases v with
      | inl j => exact hW i j (Nat.pos_of_ne_zero hv)
      | inr k =>
        apply mem_singleton.mpr
        by_contra h
        exact hv (ite_eq_right h)
    · intro i
      have hi := mem_boxFinset.mp hα i
      have hd := congrFun hδ i
      simp only [Pi.sub_apply] at hd
      simp [Fintype.sum_sum_type, w, hrow]
      omega
    · intro v
      cases v <;> simp [w, hcol]
  · rintro ⟨w, hw, hrow, hcol⟩
    let α (i : Fin m) := ∑ j : Fin n, w i (.inl j)
    have hdiag (i k : Fin m) (hne : i ≠ k) : w i (.inr k) = 0 := by
      by_contra h
      exact hne (mem_singleton.mp (hw i (.inr k) h))
    have hsum (i : Fin m) : α i + p.2 i = κ i := by
      have hr := hrow i
      have hc := hcol (.inr i)
      rw [Fintype.sum_sum_type, sum_eq_single i (fun k _ h => hdiag i k (Ne.symm h))
        (fun h => False.elim (h (mem_univ i)))] at hr
      rw [sum_eq_single i (fun k _ h => hdiag k i h)
        (fun h => False.elim (h (mem_univ i)))] at hc
      rw [hc] at hr
      exact hr
    refine ⟨α, mem_boxFinset.mpr (fun i => (Nat.le_add_right _ _).trans (hsum i).le),
      ⟨Matrix.of fun i j => w i (.inl j), ?_, fun _ => rfl, fun j => hcol (.inl j)⟩, ?_⟩
    · exact fun i j hij => hw i (.inl j) (Nat.ne_of_gt hij)
    · funext i
      exact Nat.sub_eq_of_eq_add' (hsum i).symm

/-- Theorem 2.2 with the factorial scalar from the symbol expansion explicit. -/
theorem theorem_2_2 (K : Type*) [Field K] (S : Fin n → Finset (Fin m)) (κ : Fin m → ℕ) :
    IsPolyRank (symbolRank S κ) ∧ LinearlyRealizable K (symbolRank S κ) ∧
    ∃ B : Finset ((Fin n → ℕ) × (Fin m → ℕ)),
      (∀ p, p ∈ B ↔ HallRado.InBase (symbolRank S κ) (Sum.elim p.1 p.2)) ∧
      symbolIS S κ = vecFact κ • EGF B :=
  ⟨symbolRank_isPolyRank S κ, symbolRank_realizable K S κ,
    symLattice S κ, mem_symLattice_iff_inBase S κ, symbolIS_eq_smul_latticeEGF S κ⟩

end IndLorPoly.Symbol
