module

public import IndLorPoly.Theorem22Core_verified
public import IndLorPoly.Cited

/-! # Lifting a base for a direct sum of constant nonempty ranks

Give block i exactly κ i labelled slots. Each unit of demand at j can use any
slot in a block meeting ℰ j. The induced rank inequalities are Hall's inequalities
for these requests. After matching, choose one incident element in the assigned
block for each request and count the resulting weights.
-/

@[expose] public section

open Finset IndLorPoly.HallRado

namespace IndLorPoly.Theorem22Core

variable {E M L : Type*} [Fintype M] [DecidableEq M]

private def slots (p : E → M) (κ : M → ℕ) (A : Finset E) : Finset (Σ i, Fin (κ i)) :=
  (A.image p).sigma fun _ => univ

private lemma card_slots (p : E → M) (κ : M → ℕ) (A : Finset E) :
    (slots p κ A).card = directSumUniformRank p κ A := by
  classical
  rw [slots, card_sigma, directSumUniformRank]
  have he : A.image p = univ.filter (fun i => i ∈ A.image p) := by ext; simp
  rw [he, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [card_univ, Fintype.card_fin, filter_eq_empty_iff, mem_image]
  split <;> split <;> first | rfl | grind

open Module Submodule in
/-- A distinct coordinate line for each member of a finite set. -/
theorem linearlyRealizable_card (K : Type*) [Field K] (X : Type*) [Fintype X] :
    LinearlyRealizable K (fun A : Finset X => A.card) := by
  let b := (Pi.basisFun K (Fin (Fintype.card X))).reindex (Fintype.equivFin X).symm
  refine ⟨Fintype.card X, fun i => K ∙ b i, fun A => ?_⟩
  have h := finrank_span_eq_card (b.linearIndependent.comp
    (Subtype.val : ↥A → X) Subtype.val_injective)
  rw [Fintype.card_coe, span_range_eq_iSup, iSup_subtype] at h
  rw [Finset.sup_eq_iSup]
  exact h.symm

/-- Each element represents the coordinate subspace of its block. -/
theorem linearlyRealizable_directSumUniform [DecidableEq E]
    (K : Type*) [Field K] (p : E → M) (κ : M → ℕ) :
    LinearlyRealizable K (directSumUniformRank p κ) := by
  let V := fun e => slots p κ {e}
  have he : directSumUniformRank p κ = inducedRank
      (fun A : Finset (Σ i, Fin (κ i)) => A.card) V := by
    funext A
    rw [← card_slots, inducedRank]
    have hs : slots p κ A = A.biUnion V := by
      ext x
      simp [V, slots, mem_image, eq_comm]
    rw [hs]
  rw [he]
  exact (linearlyRealizable_card K _).induced V

variable [DecidableEq E] [DecidableEq L]

private theorem assignSlots (p : E → M) (κ : M → ℕ) (ℰ : L → Finset E) (δ : L → ℕ)
    (h : ∀ J : Finset L, ∑ j ∈ J, δ j ≤ directSumUniformRank p κ (J.biUnion ℰ)) :
    ∃ f : (Σ j, Fin (δ j)) → (Σ i, Fin (κ i)), Function.Injective f ∧
      ∀ x, ∃ e ∈ ℰ x.1, p e = (f x).1 := by
  let N := fun x : Σ j, Fin (δ j) => slots p κ (ℰ x.1)
  have hall : ∀ D : Finset (Σ j, Fin (δ j)), D.card ≤ (D.biUnion N).card := by
    intro D
    let J := D.image Sigma.fst
    calc
      D.card ≤ (J.sigma fun j => (univ : Finset (Fin (δ j)))).card := by
        apply card_le_card
        intro x hx
        exact mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
      _ = ∑ j ∈ J, δ j := by simp [card_sigma]
      _ ≤ directSumUniformRank p κ (J.biUnion ℰ) := h J
      _ ≤ (D.biUnion N).card := by
        rw [← card_slots]
        apply card_le_card
        intro y hy
        obtain ⟨e, he, hp⟩ := mem_image.mp (mem_sigma.mp hy).1
        obtain ⟨j, hj, he⟩ := mem_biUnion.mp he
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨x, hx, mem_sigma.mpr
          ⟨mem_image.mpr ⟨e, he, hp⟩, mem_univ _⟩⟩
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨f, hf, fun x => mem_image.mp (mem_sigma.mp (hmem x)).1⟩

variable [Fintype E] [Fintype L]

/-- Proposition 2.3 for every direct sum used in the graph construction.
Empty blocks and zero demands are allowed. -/
theorem mcdiarmid_directSumUniform (p : E → M) (κ : M → ℕ) (ℰ : L → Finset E) :
    McDiarmid (directSumUniformRank p κ) ℰ := by
  intro _ hcover δ hδ
  obtain ⟨f, hf, hmem⟩ := assignSlots p κ ℰ δ hδ.1
  choose edge hedge hblock using hmem
  let w (e : E) (j : L) := (univ.filter fun k : Fin (δ j) => edge ⟨j, k⟩ = e).card
  let γ (e : E) := ∑ j, w e j
  have count (A : Finset E) :
      ∑ e ∈ A, γ e = (univ.filter fun x => edge x ∈ A).card := by
    unfold γ w
    rw [sum_comm, card_filter, Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    rw [sum_card_fiberwise_eq_card_filter _ A (fun k => edge ⟨j, k⟩), card_filter]
  refine ⟨γ, ⟨?_, ?_⟩, w, ?_, fun _ => rfl, ?_⟩
  · intro A
    rw [count, ← card_slots]
    apply card_le_card_of_injOn f _ hf.injOn
    intro x hx
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨edge x, (mem_filter.mp hx).2, hblock x⟩, mem_univ _⟩
  · have ht := hδ.2
    rw [inducedRank, hcover] at ht
    rw [count]
    simpa [Fintype.card_sigma] using ht
  · intro e j h
    obtain ⟨k, hk⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    rw [← (mem_filter.mp hk).2]
    exact hedge ⟨j, k⟩
  · intro j
    unfold w
    rw [sum_card_fiberwise_eq_card_filter _ univ (fun k => edge ⟨j, k⟩)]
    simp

end IndLorPoly.Theorem22Core
