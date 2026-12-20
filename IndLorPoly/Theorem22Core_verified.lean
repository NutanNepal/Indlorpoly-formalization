module

/-
The combinatorial core of Eur--Nepal--Qin, Theorem 2.2.

This file deliberately does not use `HallRado.McDiarmid` or
`HallRado.inBase_induced_iff`: it isolates the component that needs neither the cited
general converse nor its cover hypothesis.  The proved endpoint is the equivalence
between an S-matching and an edge matching from a lattice point of the direct sum of
uniform polymatroids.  Thus the full lattice-point equivalence still requires the
correctly stated general Hall--Rado converse; linear realizability is separate remaining
work.
-/
public import IndLorPoly.Basic_verified
public import IndLorPoly.HallRado_feasibility

@[expose] public section

open Finset
open scoped BigOperators

namespace IndLorPoly.Theorem22Core

open IndLorPoly.HallRado

attribute [local instance] Classical.propDecidable

section DirectSumUniform

variable {E M : Type*} [Fintype E] [Fintype M]

/-- The fibre of `p : E → M` over `i`. -/
noncomputable def fiber (p : E → M) (i : M) : Finset E := by
  classical
  exact univ.filter (fun e => p e = i)

omit [Fintype M] in
@[simp] lemma mem_fiber {p : E → M} {i : M} {e : E} :
    e ∈ fiber p i ↔ p e = i := by
  simp [fiber]

/-- The rank function of the direct sum, over the fibres of `p`, of the uniform
polymatroids of ranks `κ i`.  Empty fibres correctly have rank zero. -/
noncomputable def directSumUniformRank (p : E → M) (κ : M → ℕ) (A : Finset E) : ℕ := by
  classical
  exact ∑ i, if (A.filter (fun e => p e = i)) = ∅ then 0 else κ i

/-- The prescribed total on a fibre: zero on an empty fibre, and `κ i` otherwise. -/
noncomputable def fiberTarget (p : E → M) (κ : M → ℕ) (i : M) : ℕ := by
  classical
  exact if fiber p i = ∅ then 0 else κ i

omit [Fintype E] in
@[simp] lemma directSumUniformRank_empty (p : E → M) (κ : M → ℕ) :
    directSumUniformRank p κ ∅ = 0 := by
  simp [directSumUniformRank]

lemma directSumUniformRank_mono {p : E → M} {κ : M → ℕ}
    {A B : Finset E} (hAB : A ⊆ B) :
    directSumUniformRank p κ A ≤ directSumUniformRank p κ B := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hA : A.filter (fun e => p e = i) = ∅
  · simp [hA]
  · have hB : B.filter (fun e => p e = i) ≠ ∅ := by
      intro h
      apply hA
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have heB : e ∈ B.filter (fun e => p e = i) := by
        exact Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp he).1,
          (Finset.mem_filter.mp he).2⟩
      rw [h] at heB
      simp at heB
    simp [hA, hB]

omit [Fintype E] in
lemma filter_union_pred (A B : Finset E) (q : E → Prop) :
    (A ∪ B).filter q = A.filter q ∪ B.filter q := by
  classical
  ext e
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

omit [Fintype E] in
lemma filter_inter_subset_left (A B : Finset E) (q : E → Prop) :
    (A ∩ B).filter q ⊆ A.filter q := by
  classical
  intro e he
  simp only [Finset.mem_filter, Finset.mem_inter] at he ⊢
  exact ⟨he.1.1, he.2⟩

omit [Fintype M] [Fintype E] in
lemma block_submodular (p : E → M) (r : ℕ) (i : M) (A B : Finset E) :
    (if ((A ∪ B).filter (fun e => p e = i)) = ∅ then 0 else r) +
      (if ((A ∩ B).filter (fun e => p e = i)) = ∅ then 0 else r) ≤
    (if (A.filter (fun e => p e = i)) = ∅ then 0 else r) +
      (if (B.filter (fun e => p e = i)) = ∅ then 0 else r) := by
  classical
  have hU := filter_union_pred A B (fun e => p e = i)
  by_cases hA : A.filter (fun e => p e = i) = ∅ <;>
    by_cases hB : B.filter (fun e => p e = i) = ∅
  · have hUA : (A ∪ B).filter (fun e => p e = i) = ∅ := by
      rw [hU, hA, hB, empty_union]
    have hIA : (A ∩ B).filter (fun e => p e = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have := filter_inter_subset_left A B (fun e => p e = i) he
      rw [hA] at this
      simp at this
    simp [hUA, hIA, hA, hB]
  · have hUB : (A ∪ B).filter (fun e => p e = i) ≠ ∅ := by
      rw [hU, hA, empty_union]
      exact hB
    have hIA : (A ∩ B).filter (fun e => p e = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have := filter_inter_subset_left A B (fun e => p e = i) he
      rw [hA] at this
      simp at this
    simp [hUB, hIA, hA, hB]
  · have hUA : (A ∪ B).filter (fun e => p e = i) ≠ ∅ := by
      rw [hU, hB, union_empty]
      exact hA
    have hIB : (A ∩ B).filter (fun e => p e = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have heB : e ∈ B.filter (fun e => p e = i) := by
        simp only [Finset.mem_filter, Finset.mem_inter] at he ⊢
        exact ⟨he.1.2, he.2⟩
      rw [hB] at heB
      simp at heB
    simp [hUA, hIB, hA, hB]
  · have hUAB : (A ∪ B).filter (fun e => p e = i) ≠ ∅ := by
      intro h
      apply hA
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have heU : e ∈ (A ∪ B).filter (fun e => p e = i) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left B (Finset.mem_filter.mp he).1,
          (Finset.mem_filter.mp he).2⟩
      rw [h] at heU
      simp at heU
    by_cases hI : (A ∩ B).filter (fun e => p e = i) = ∅
    · simp [hUAB, hI, hA, hB]
    · simp [hUAB, hI, hA, hB]

/-- The finite direct sum of uniform polymatroids is a polymatroid. -/
theorem isPolyRank_directSumUniform (p : E → M) (κ : M → ℕ) :
    IsPolyRank (directSumUniformRank p κ) := by
  classical
  refine ⟨directSumUniformRank_empty p κ, ?_, ?_⟩
  · intro A B hAB
    exact directSumUniformRank_mono hAB
  · intro A B
    simp only [directSumUniformRank]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact block_submodular p (κ i) i A B


lemma sum_fibers (p : E → M) (f : E → ℕ) :
    (∑ i, ∑ e ∈ fiber p i, f e) = ∑ e, f e := by
  classical
  simpa [fiber] using
    (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset E)) (t := (univ : Finset M))
      (g := p) (fun i _ => Finset.mem_univ (p i)) f)

omit [Fintype E] in
lemma sum_fibers_of_subset (p : E → M) (A : Finset E) (f : E → ℕ) :
    (∑ i, ∑ e ∈ A.filter (fun e => p e = i), f e) = ∑ e ∈ A, f e := by
  classical
  simpa using
    (Finset.sum_fiberwise_of_maps_to (s := A) (t := (univ : Finset M))
      (g := p) (fun i _ => Finset.mem_univ (p i)) f)

lemma directSumUniformRank_univ (p : E → M) (κ : M → ℕ) :
    directSumUniformRank p κ univ = ∑ i, fiberTarget p κ i := by
  classical
  simp [directSumUniformRank, fiberTarget, fiber]

lemma directSumUniformRank_fiber (p : E → M) (κ : M → ℕ) (i : M) :
    directSumUniformRank p κ (fiber p i) = fiberTarget p κ i := by
  classical
  have hfilter : (fiber p i).filter (fun e => p e = i) = fiber p i := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact mem_fiber.mp he
  simp only [directSumUniformRank, fiberTarget]
  rw [Finset.sum_eq_single i]
  · rw [hfilter]
  · intro b _ hbi
    have hfilter : (fiber p i).filter (fun e => p e = b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have he' := Finset.mem_filter.mp he
      have h1 : p e = i := mem_fiber.mp he'.1
      have h2 : p e = b := he'.2
      exact hbi (h2 ▸ h1)
    simp [hfilter]
  · simp

/-- Lattice points of the base polytope of a direct sum of uniform polymatroids
are exactly the vectors with the prescribed sum on each fibre. -/
theorem inBase_directSumUniform_iff (p : E → M) (κ : M → ℕ) (γ : E → ℕ) :
    InBase (directSumUniformRank p κ) γ ↔
      ∀ i, (∑ e ∈ fiber p i, γ e) = fiberTarget p κ i := by
  classical
  constructor
  · intro hγ
    have hle : ∀ i ∈ (univ : Finset M),
        (∑ e ∈ fiber p i, γ e) ≤ fiberTarget p κ i := by
      intro i _
      have h := hγ.1 (fiber p i)
      rwa [directSumUniformRank_fiber] at h
    have hsum : (∑ i, ∑ e ∈ fiber p i, γ e) = ∑ i, fiberTarget p κ i := by
      rw [sum_fibers, hγ.2, directSumUniformRank_univ]
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum) i (Finset.mem_univ i)
  · intro hγ
    refine ⟨fun A => ?_, ?_⟩
    · rw [← sum_fibers_of_subset p A γ]
      simp only [directSumUniformRank]
      apply Finset.sum_le_sum
      intro i _
      by_cases hAi : A.filter (fun e => p e = i) = ∅
      · simp [hAi]
      · have hsub : A.filter (fun e => p e = i) ⊆ fiber p i := by
          intro e he
          exact mem_fiber.mpr (Finset.mem_filter.mp he).2
        have hfull : fiber p i ≠ ∅ := by
          intro hempty
          have : A.filter (fun e => p e = i) = ∅ := Finset.subset_empty.mp (hempty ▸ hsub)
          exact hAi this
        rw [ite_eq_right hAi]
        calc
          (∑ e ∈ A.filter (fun e => p e = i), γ e) ≤ ∑ e ∈ fiber p i, γ e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          _ = fiberTarget p κ i := hγ i
          _ = κ i := by simp [fiberTarget, hfull]
    · rw [← sum_fibers p γ, directSumUniformRank_univ]
      exact Finset.sum_congr rfl (fun i _ => hγ i)

end DirectSumUniform


section Graph

variable {m n : ℕ} (S : Fin n → Finset (Fin m))

/-- An edge of the bipartite graph `Γ_S`. -/
abbrev Edge : Type _ := {e : Fin m × Fin n // e.1 ∈ S e.2}

noncomputable instance : Fintype (Edge S) := by
  classical
  change Fintype {e : Fin m × Fin n // e.1 ∈ S e.2}
  infer_instance

noncomputable instance : DecidableEq (Edge S) := Classical.decEq _

/-- The left endpoint of an edge. -/
def leftEndpoint (e : Edge S) : Fin m := e.1.1

/-- The right endpoint of an edge. -/
def rightEndpoint (e : Edge S) : Fin n := e.1.2

/-- The direct sum of uniform polymatroids on the left-edge fibres. -/
noncomputable def graphRank (κ : Fin m → ℕ) : Finset (Edge S) → ℕ :=
  directSumUniformRank (leftEndpoint S) κ

/-- The sets of edges incident to the vertices `[m] ⊔ [n]`. -/
noncomputable def incident : Fin m ⊕ Fin n → Finset (Edge S) := by
  classical
  intro v
  cases v with
  | inl i => exact univ.filter (fun e => leftEndpoint S e = i)
  | inr j => exact univ.filter (fun e => rightEndpoint S e = j)

@[simp] lemma mem_incident_inl {i : Fin m} {e : Edge S} :
    e ∈ incident S (Sum.inl i) ↔ leftEndpoint S e = i := by
  simp [incident]

@[simp] lemma mem_incident_inr {j : Fin n} {e : Edge S} :
    e ∈ incident S (Sum.inr j) ↔ rightEndpoint S e = j := by
  simp [incident]

/-- Every edge is incident to a vertex, so the edge-cover hypothesis of
Proposition 2.3 is automatic for this construction. -/
theorem incident_cover :
    (univ : Finset (Fin m ⊕ Fin n)).biUnion (incident S) = univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro e
  rw [Finset.mem_biUnion]
  exact ⟨Sum.inl (leftEndpoint S e), Finset.mem_univ _, (mem_incident_inl S).mpr rfl⟩

/-- Existence of an incident right vertex at every left vertex.  The proof in
the paper implicitly uses this condition when it chooses the complementary
weighting `w`; it is necessary when some `κ i` is positive. -/
def LeftCover : Prop := ∀ i, ∃ j, i ∈ S j

lemma fiber_left_nonempty (hS : LeftCover S) (i : Fin m) :
    (fiber (leftEndpoint S) i).Nonempty := by
  classical
  obtain ⟨j, hj⟩ := hS i
  exact ⟨⟨(i, j), hj⟩, mem_fiber.mpr rfl⟩

lemma inBase_graphRank_iff_of_leftCover (hS : LeftCover S) (κ : Fin m → ℕ)
    (γ : Edge S → ℕ) :
    InBase (graphRank S κ) γ ↔
      ∀ i, (∑ e ∈ fiber (leftEndpoint S) i, γ e) = κ i := by
  classical
  change InBase (directSumUniformRank (leftEndpoint S) κ) γ ↔ _
  rw [inBase_directSumUniform_iff]
  apply forall_congr'
  intro i
  have hne : fiber (leftEndpoint S) i ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp (fiber_left_nonempty S hS i)
  simp [fiberTarget, hne]

/-- Sum of a supported matrix over all graph edges. -/
lemma sum_edges_of_support {F : Matrix (Fin m) (Fin n) ℕ}
    (hF : ∀ i j, F i j ≠ 0 → i ∈ S j) :
    (∑ e : Edge S, F (leftEndpoint S e) (rightEndpoint S e)) = ∑ i, ∑ j, F i j := by
  classical
  let A : Finset (Fin m × Fin n) := univ.filter (fun e => e.1 ∈ S e.2)
  have hA : ∀ e : Fin m × Fin n, e ∈ A ↔ e.1 ∈ S e.2 := by
    intro e
    simp [A]
  have hsub : (∑ e ∈ A, F e.1 e.2) =
      ∑ e : Edge S, F (leftEndpoint S e) (rightEndpoint S e) :=
    Finset.sum_subtype A hA (fun e => F e.1 e.2)
  rw [← hsub]
  have hzero : ∀ e ∈ (univ : Finset (Fin m × Fin n)), e ∉ A → F e.1 e.2 = 0 := by
    intro e _ he
    by_contra hne
    exact he ((hA e).mpr (hF e.1 e.2 hne))
  rw [Finset.sum_subset (Finset.filter_subset _ _) hzero]
  exact Fintype.sum_prod_type _

/-- Sum of a supported matrix over the edges at a fixed left vertex. -/
lemma sum_left_fiber_of_support (i : Fin m) {F : Matrix (Fin m) (Fin n) ℕ}
    (hF : ∀ i j, F i j ≠ 0 → i ∈ S j) :
    (∑ e ∈ fiber (leftEndpoint S) i, F (leftEndpoint S e) (rightEndpoint S e)) =
      ∑ j, F i j := by
  classical
  let A : Finset (Fin n) := univ.filter (fun j => i ∈ S j)
  have hbij :
      (∑ e ∈ fiber (leftEndpoint S) i, F (leftEndpoint S e) (rightEndpoint S e)) =
        ∑ j ∈ A, F i j := by
    apply Finset.sum_bij (fun e _ => rightEndpoint S e)
    · intro e he
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hei : leftEndpoint S e = i := mem_fiber.mp he
      have hs : leftEndpoint S e ∈ S (rightEndpoint S e) := e.2
      rwa [hei] at hs
    · intro e₁ he₁ e₂ he₂ heq
      apply Subtype.ext
      apply Prod.ext
      · have h1 := mem_fiber.mp he₁
        have h2 := mem_fiber.mp he₂
        exact h1.trans h2.symm
      · exact heq
    · intro j hj
      have hjS : i ∈ S j := (Finset.mem_filter.mp hj).2
      let e : Edge S := ⟨(i, j), hjS⟩
      exact ⟨e, mem_fiber.mpr rfl, rfl⟩
    · intro e he
      have hei : leftEndpoint S e = i := mem_fiber.mp he
      rw [hei]
  rw [hbij]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj
  by_contra hne
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF i j hne⟩)

/-- Sum of a supported matrix over the edges at a fixed right vertex. -/
lemma sum_right_fiber_of_support (j : Fin n) {F : Matrix (Fin m) (Fin n) ℕ}
    (hF : ∀ i j, F i j ≠ 0 → i ∈ S j) :
    (∑ e ∈ univ.filter (fun e => rightEndpoint S e = j),
        F (leftEndpoint S e) (rightEndpoint S e)) = ∑ i, F i j := by
  classical
  let A : Finset (Fin m) := univ.filter (fun i => i ∈ S j)
  have hbij :
      (∑ e ∈ univ.filter (fun e => rightEndpoint S e = j),
        F (leftEndpoint S e) (rightEndpoint S e)) = ∑ i ∈ A, F i j := by
    apply Finset.sum_bij (fun e _ => leftEndpoint S e)
    · intro e he
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hej : rightEndpoint S e = j := (Finset.mem_filter.mp he).2
      have hs : leftEndpoint S e ∈ S (rightEndpoint S e) := e.2
      rwa [hej] at hs
    · intro e₁ he₁ e₂ he₂ heq
      apply Subtype.ext
      apply Prod.ext
      · exact heq
      · have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        exact h1.trans h2.symm
    · intro i hi
      have hiS : i ∈ S j := (Finset.mem_filter.mp hi).2
      let e : Edge S := ⟨(i, j), hiS⟩
      refine ⟨e, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro e he
      have hej : rightEndpoint S e = j := (Finset.mem_filter.mp he).2
      rw [hej]
  rw [hbij]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  by_contra hne
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF i j hne⟩)

/-- A complementary matrix with arbitrary row sums exists when every left
vertex has an incident edge. -/
lemma exists_matrix_rowSums_of_leftCover (hS : LeftCover S) (τ : Fin m → ℕ) :
    ∃ W : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, W i j ≠ 0 → i ∈ S j) ∧ ∀ i, (∑ j, W i j) = τ i := by
  classical
  choose j hj using hS
  let W : Matrix (Fin m) (Fin n) ℕ := fun i k => if k = j i then τ i else 0
  refine ⟨W, ?_, ?_⟩
  · intro i k hW
    by_cases hkj : k = j i
    · subst k
      exact hj i
    · simp [W, hkj] at hW
  · intro i
    simp [W]


/-- The two edge weights, directed respectively to the left and right incident
vertices of each edge. -/
noncomputable def splitWeights (W W' : Matrix (Fin m) (Fin n) ℕ) :
    Edge S → (Fin m ⊕ Fin n) → ℕ := by
  classical
  intro e v
  cases v with
  | inl i => exact if leftEndpoint S e = i then W (leftEndpoint S e) (rightEndpoint S e) else 0
  | inr j => exact if rightEndpoint S e = j then W' (leftEndpoint S e) (rightEndpoint S e) else 0

lemma splitWeights_support {W W' : Matrix (Fin m) (Fin n) ℕ} :
    ∀ e v, splitWeights S W W' e v ≠ 0 → e ∈ incident S v := by
  classical
  intro e v h
  cases v with
  | inl i =>
      simp only [splitWeights] at h
      by_cases he : leftEndpoint S e = i
      · simp [he]
      · simp [he] at h
  | inr j =>
      simp only [splitWeights] at h
      by_cases he : rightEndpoint S e = j
      · simp [he]
      · simp [he] at h

lemma splitWeights_row (W W' : Matrix (Fin m) (Fin n) ℕ) (e : Edge S) :
    (∑ v, splitWeights S W W' e v) =
      W (leftEndpoint S e) (rightEndpoint S e) + W' (leftEndpoint S e) (rightEndpoint S e) := by
  classical
  rw [Fintype.sum_sum_type]
  simp [splitWeights]

lemma splitWeights_col_inl {W W' : Matrix (Fin m) (Fin n) ℕ}
    (hW : ∀ i j, W i j ≠ 0 → i ∈ S j) (i : Fin m) :
    (∑ e, splitWeights S W W' e (Sum.inl i)) = ∑ j, W i j := by
  classical
  simp only [splitWeights]
  rw [← sum_left_fiber_of_support S i hW]
  rw [fiber]
  convert (Finset.sum_filter (s := (univ : Finset (Edge S)))
    (fun e : Edge S => leftEndpoint S e = i)
    (fun e => W (leftEndpoint S e) (rightEndpoint S e))).symm using 1
  apply Finset.sum_congr (by ext e; simp)
  intro e he
  rfl

lemma splitWeights_col_inr {W W' : Matrix (Fin m) (Fin n) ℕ}
    (hW' : ∀ i j, W' i j ≠ 0 → i ∈ S j) (j : Fin n) :
    (∑ e, splitWeights S W W' e (Sum.inr j)) = ∑ i, W' i j := by
  classical
  simp only [splitWeights]
  rw [← sum_right_fiber_of_support S j hW']
  exact (Finset.sum_filter (fun e : Edge S => rightEndpoint S e = j)
    (fun e => W' (leftEndpoint S e) (rightEndpoint S e))).symm

/-- The degree vector `(κ - α, β)` on `[m] ⊔ [n]`. -/
def vertexDegree (κ α : Fin m → ℕ) (β : Fin n → ℕ) : Fin m ⊕ Fin n → ℕ
  | Sum.inl i => κ i - α i
  | Sum.inr j => β j

/-- The matrix of weights directed to the left endpoints in an `ℰ`-matching. -/
noncomputable def leftWeights (w : Edge S → (Fin m ⊕ Fin n) → ℕ) : Matrix (Fin m) (Fin n) ℕ := by
  classical
  intro i j
  exact if h : i ∈ S j then w ⟨(i, j), h⟩ (Sum.inl i) else 0

/-- The matrix of weights directed to the right endpoints in an `ℰ`-matching. -/
noncomputable def rightWeights (w : Edge S → (Fin m ⊕ Fin n) → ℕ) : Matrix (Fin m) (Fin n) ℕ := by
  classical
  intro i j
  exact if h : i ∈ S j then w ⟨(i, j), h⟩ (Sum.inr j) else 0

@[simp] lemma leftWeights_endpoints (w : Edge S → (Fin m ⊕ Fin n) → ℕ) (e : Edge S) :
    leftWeights S w (leftEndpoint S e) (rightEndpoint S e) = w e (Sum.inl (leftEndpoint S e)) := by
  classical
  rcases e with ⟨⟨i, j⟩, h⟩
  change (if h' : i ∈ S j then w ⟨(i, j), h'⟩ (Sum.inl i) else 0) =
    w ⟨(i, j), h⟩ (Sum.inl i)
  rw [dite_eq_left h]

@[simp] lemma rightWeights_endpoints (w : Edge S → (Fin m ⊕ Fin n) → ℕ) (e : Edge S) :
    rightWeights S w (leftEndpoint S e) (rightEndpoint S e) = w e (Sum.inr (rightEndpoint S e)) := by
  classical
  rcases e with ⟨⟨i, j⟩, h⟩
  change (if h' : i ∈ S j then w ⟨(i, j), h'⟩ (Sum.inr j) else 0) =
    w ⟨(i, j), h⟩ (Sum.inr j)
  rw [dite_eq_left h]

lemma leftWeights_support (w : Edge S → (Fin m ⊕ Fin n) → ℕ) :
    ∀ i j, leftWeights S w i j ≠ 0 → i ∈ S j := by
  classical
  intro i j h
  by_cases hij : i ∈ S j
  · exact hij
  · simp [leftWeights, hij] at h

lemma rightWeights_support (w : Edge S → (Fin m ⊕ Fin n) → ℕ) :
    ∀ i j, rightWeights S w i j ≠ 0 → i ∈ S j := by
  classical
  intro i j h
  by_cases hij : i ∈ S j
  · exact hij
  · simp [rightWeights, hij] at h

lemma ematching_row_eq {γ : Edge S → ℕ} {δ : Fin m ⊕ Fin n → ℕ}
    {w : Edge S → (Fin m ⊕ Fin n) → ℕ} (hw : EMatching (incident S) γ δ w)
    (e : Edge S) :
    w e (Sum.inl (leftEndpoint S e)) + w e (Sum.inr (rightEndpoint S e)) = γ e := by
  classical
  rw [← hw.2.1 e, Fintype.sum_sum_type]
  congr 1
  · apply Eq.symm
    apply Finset.sum_eq_single (leftEndpoint S e)
    · intro i _ hi
      by_contra hne
      have hmem := hw.1 e (Sum.inl i) hne
      exact hi (mem_incident_inl S |>.mp hmem).symm
    · simp
  · apply Eq.symm
    apply Finset.sum_eq_single (rightEndpoint S e)
    · intro j _ hj
      by_contra hne
      have hmem := hw.1 e (Sum.inr j) hne
      exact hj (mem_incident_inr S |>.mp hmem).symm
    · simp


lemma sum_left_fiber_ematching {γ : Edge S → ℕ} {δ : Fin m ⊕ Fin n → ℕ}
    {w : Edge S → (Fin m ⊕ Fin n) → ℕ} (hw : EMatching (incident S) γ δ w)
    (i : Fin m) :
    (∑ e ∈ fiber (leftEndpoint S) i, w e (Sum.inl i)) = δ (Sum.inl i) := by
  classical
  have hzero : ∀ e ∈ (univ : Finset (Edge S)), e ∉ fiber (leftEndpoint S) i →
      w e (Sum.inl i) = 0 := by
    intro e _ he
    by_contra hne
    have hi := hw.1 e (Sum.inl i) hne
    exact he (mem_fiber.mpr ((mem_incident_inl S).mp hi))
  rw [Finset.sum_subset (Finset.subset_univ _) hzero, hw.2.2]

lemma sum_right_fiber_ematching {γ : Edge S → ℕ} {δ : Fin m ⊕ Fin n → ℕ}
    {w : Edge S → (Fin m ⊕ Fin n) → ℕ} (hw : EMatching (incident S) γ δ w)
    (j : Fin n) :
    (∑ e ∈ univ.filter (fun e => rightEndpoint S e = j), w e (Sum.inr j)) = δ (Sum.inr j) := by
  classical
  have hzero : ∀ e ∈ (univ : Finset (Edge S)),
      e ∉ univ.filter (fun e => rightEndpoint S e = j) → w e (Sum.inr j) = 0 := by
    intro e _ he
    by_contra hne
    have hj := hw.1 e (Sum.inr j) hne
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_incident_inr S).mp hj⟩)
  rw [Finset.sum_subset (Finset.subset_univ _) hzero, hw.2.2]

lemma leftWeights_row_of_ematching {γ : Edge S → ℕ} {δ : Fin m ⊕ Fin n → ℕ}
    {w : Edge S → (Fin m ⊕ Fin n) → ℕ} (hw : EMatching (incident S) γ δ w)
    (i : Fin m) :
    (∑ j, leftWeights S w i j) = δ (Sum.inl i) := by
  classical
  rw [← sum_left_fiber_of_support S i (leftWeights_support S w)]
  calc
    (∑ e ∈ fiber (leftEndpoint S) i,
        leftWeights S w (leftEndpoint S e) (rightEndpoint S e)) =
        ∑ e ∈ fiber (leftEndpoint S) i, w e (Sum.inl i) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [leftWeights_endpoints, mem_fiber.mp he]
    _ = δ (Sum.inl i) := sum_left_fiber_ematching S hw i

lemma rightWeights_col_of_ematching {γ : Edge S → ℕ} {δ : Fin m ⊕ Fin n → ℕ}
    {w : Edge S → (Fin m ⊕ Fin n) → ℕ} (hw : EMatching (incident S) γ δ w)
    (j : Fin n) :
    (∑ i, rightWeights S w i j) = δ (Sum.inr j) := by
  classical
  rw [← sum_right_fiber_of_support S j (rightWeights_support S w)]
  calc
    (∑ e ∈ univ.filter (fun e => rightEndpoint S e = j),
        rightWeights S w (leftEndpoint S e) (rightEndpoint S e)) =
        ∑ e ∈ univ.filter (fun e => rightEndpoint S e = j), w e (Sum.inr j) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [rightWeights_endpoints, (Finset.mem_filter.mp he).2]
    _ = δ (Sum.inr j) := sum_right_fiber_ematching S hw j

/-- Forward double-weighting step in the proof of Theorem 2.2. -/
theorem exists_graph_base_ematching_of_smatching
    (hS : LeftCover S) {κ α : Fin m → ℕ} {β : Fin n → ℕ}
    (hα : ∀ i, α i ≤ κ i) (hmatch : SMatching S α β) :
    ∃ γ : Edge S → ℕ, InBase (graphRank S κ) γ ∧
      AdmitsEMatching (incident S) γ (vertexDegree κ α β) := by
  classical
  obtain ⟨W', hW'pos, hW'row, hW'col⟩ := hmatch
  have hW' : ∀ i j, W' i j ≠ 0 → i ∈ S j := fun i j h => hW'pos i j (Nat.pos_of_ne_zero h)
  obtain ⟨W, hW, hWrow⟩ := exists_matrix_rowSums_of_leftCover S hS (fun i => κ i - α i)
  let γ : Edge S → ℕ := fun e =>
    W (leftEndpoint S e) (rightEndpoint S e) + W' (leftEndpoint S e) (rightEndpoint S e)
  have hγ : InBase (graphRank S κ) γ := by
    apply (inBase_graphRank_iff_of_leftCover S hS κ γ).mpr
    intro i
    dsimp only [γ]
    rw [Finset.sum_add_distrib, sum_left_fiber_of_support S i hW,
      sum_left_fiber_of_support S i hW', hWrow i, hW'row i,
      Nat.sub_add_cancel (hα i)]
  refine ⟨γ, hγ, splitWeights S W W', splitWeights_support S,
    splitWeights_row S W W', ?_⟩
  intro v
  cases v with
  | inl i => simpa [vertexDegree] using (splitWeights_col_inl S (W' := W') hW i).trans (hWrow i)
  | inr j => simpa [vertexDegree] using (splitWeights_col_inr S (W := W) hW' j).trans (hW'col j)

/-- Reverse double-weighting step in the proof of Theorem 2.2. -/
theorem smatching_of_exists_graph_base_ematching
    (hS : LeftCover S) {κ α : Fin m → ℕ} {β : Fin n → ℕ}
    (hα : ∀ i, α i ≤ κ i)
    (h : ∃ γ : Edge S → ℕ, InBase (graphRank S κ) γ ∧
      AdmitsEMatching (incident S) γ (vertexDegree κ α β)) :
    SMatching S α β := by
  classical
  obtain ⟨γ, hγ, w, hw⟩ := h
  have hLrow : ∀ i, (∑ j, leftWeights S w i j) = κ i - α i := by
    intro i
    exact leftWeights_row_of_ematching S hw i
  have hRcol : ∀ j, (∑ i, rightWeights S w i j) = β j := by
    intro j
    exact rightWeights_col_of_ematching S hw j
  have hRrow : ∀ i, (∑ j, rightWeights S w i j) = α i := by
    intro i
    have hγi := (inBase_graphRank_iff_of_leftCover S hS κ γ).mp hγ i
    have hsum : κ i = (κ i - α i) + ∑ j, rightWeights S w i j := by
      calc
        κ i = ∑ e ∈ fiber (leftEndpoint S) i, γ e := hγi.symm
        _ = ∑ e ∈ fiber (leftEndpoint S) i,
            (w e (Sum.inl (leftEndpoint S e)) + w e (Sum.inr (rightEndpoint S e))) := by
          apply Finset.sum_congr rfl
          intro e _
          exact (ematching_row_eq S hw e).symm
        _ = (∑ e ∈ fiber (leftEndpoint S) i, w e (Sum.inl (leftEndpoint S e))) +
            ∑ e ∈ fiber (leftEndpoint S) i, w e (Sum.inr (rightEndpoint S e)) := by
          rw [Finset.sum_add_distrib]
        _ = (∑ e ∈ fiber (leftEndpoint S) i,
              leftWeights S w (leftEndpoint S e) (rightEndpoint S e)) +
            ∑ e ∈ fiber (leftEndpoint S) i,
              rightWeights S w (leftEndpoint S e) (rightEndpoint S e) := by
          congr 1 <;> apply Finset.sum_congr rfl <;> intro e he
          · rw [leftWeights_endpoints, mem_fiber.mp he]
          · rw [rightWeights_endpoints]
        _ = (∑ j, leftWeights S w i j) + ∑ j, rightWeights S w i j := by
          rw [sum_left_fiber_of_support S i (leftWeights_support S w),
            sum_left_fiber_of_support S i (rightWeights_support S w)]
        _ = (κ i - α i) + ∑ j, rightWeights S w i j := by rw [hLrow i]
    apply Nat.add_left_cancel (n := κ i - α i)
    calc
      (κ i - α i) + (∑ j, rightWeights S w i j) = κ i := hsum.symm
      _ = (κ i - α i) + α i := (Nat.sub_add_cancel (hα i)).symm
  refine ⟨rightWeights S w, ?_, hRrow, hRcol⟩
  intro i j hij
  exact rightWeights_support S w i j (Nat.ne_of_gt hij)

/-- The complete double-weighting equivalence from the proof of Theorem 2.2,
with the left-cover condition made explicit. -/
theorem smatching_iff_exists_graph_base_ematching
    (hS : LeftCover S) {κ α : Fin m → ℕ} {β : Fin n → ℕ}
    (hα : ∀ i, α i ≤ κ i) :
    SMatching S α β ↔ ∃ γ : Edge S → ℕ, InBase (graphRank S κ) γ ∧
      AdmitsEMatching (incident S) γ (vertexDegree κ α β) := by
  exact ⟨exists_graph_base_ematching_of_smatching S hS hα,
    smatching_of_exists_graph_base_ematching S hS hα⟩


/-- The forward half of the base-polytope equivalence, obtained using only the
proved easy direction of Proposition 2.3. -/
theorem inBase_induced_of_smatching
    (hS : LeftCover S) {κ α : Fin m → ℕ} {β : Fin n → ℕ}
    (hα : ∀ i, α i ≤ κ i) (hmatch : SMatching S α β) :
    InBase (inducedRank (graphRank S κ) (incident S)) (vertexDegree κ α β) := by
  obtain ⟨γ, hγ, w, hw⟩ := exists_graph_base_ematching_of_smatching S hS hα hmatch
  exact inBase_induced_of_admits (incident_cover S) hw hγ

/-- The easy reverse implication from an edge matching to a lattice point of the
induced base polytope. -/
theorem inBase_induced_of_exists_graph_base_ematching
    {κ α : Fin m → ℕ} {β : Fin n → ℕ}
    (h : ∃ γ : Edge S → ℕ, InBase (graphRank S κ) γ ∧
      AdmitsEMatching (incident S) γ (vertexDegree κ α β)) :
    InBase (inducedRank (graphRank S κ) (incident S)) (vertexDegree κ α β) := by
  obtain ⟨γ, hγ, w, hw⟩ := h
  exact inBase_induced_of_admits (incident_cover S) hw hγ

end Graph

end IndLorPoly.Theorem22Core
