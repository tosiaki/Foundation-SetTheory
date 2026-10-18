module

public import Foundation.FirstOrder.SetTheory.RealBoxFailureSplitting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem finite_function_range {I Y f : V} (hI : IsFinite I) (hf : f ∈ Y ^ I) :
    IsFinite (range f) := by
  have he : image f I = range f := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (mem_of_mem_functions hf hi).1, hi⟩⟩
  rw [← he]
  exact hI.image_of_mem_function hf (subset_refl I)

theorem realHalfOpenBox_difference_partition {n a b c d : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ IsFinite H ∧
      ⋃ˢ H = realHalfOpenBox n a b \ realHalfOpenBox n c d ∧
      ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅ := by
  classical
  by_cases hValid : ∀ i ∈ n, realLT (c ‘ i) (d ‘ i)
  · let L := fun i ↦ realBoxLowerFailure n a b c d i
    let U := fun i ↦ realBoxUpperFailure n a b c d i
    let P := fun i : V ↦ realCoordinateConstraint n i c d
    let Q := fun i : V ↦ realCoordinateConstraint n {i} a c
    let R := fun i : V ↦ realCoordinateConstraint n {i} d b
    letI hP : ℒₛₑₜ-function₁[V] P := Language.DefinableFunction₄.comp
      (F := realCoordinateConstraint) (.const n) (.projection 0) (.const c) (.const d)
    letI hQ : ℒₛₑₜ-function₁[V] Q := Language.DefinableFunction₄.comp
      (F := realCoordinateConstraint) (.const n) (by definability) (.const a) (.const c)
    letI hR : ℒₛₑₜ-function₁[V] R := Language.DefinableFunction₄.comp
      (F := realCoordinateConstraint) (.const n) (by definability) (.const d) (.const b)
    have hLd : ℒₛₑₜ-function₁[V] L := by
      change ℒₛₑₜ-function₁[V] (fun i ↦ (realHalfOpenBox n a b ∩ P i) ∩ Q i)
      definability
    have hUd : ℒₛₑₜ-function₁[V] U := by
      change ℒₛₑₜ-function₁[V] (fun i ↦ (realHalfOpenBox n a b ∩ P i) ∩ R i)
      definability
    obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction
      n (realHalfOpenBoxes n) L hLd (fun i hi ↦ (realBoxFailure_sides_mem hn hi ha hb hc hd).1)
    obtain ⟨h, hh, hhg⟩ := graph_exists_mem_function_of_definableFunction
      n (realHalfOpenBoxes n) U hUd (fun i hi ↦ (realBoxFailure_sides_mem hn hi ha hb hc hd).2)
    have hgv i hi : g ‘ i = L i := value_eq_of_kpair_mem hg ((hgg i hi _).mpr rfl)
    have hhv i hi : h ‘ i = U i := value_eq_of_kpair_mem hh ((hhg i hi _).mpr rfl)
    let H := range g ∪ range h
    have hIndex : ∀ D ∈ H, ∃ i ∈ n, D = L i ∨ D = U i := by
      intro D hD
      rcases mem_union_iff.mp hD with hD | hD
      · obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
        have hi := (mem_of_mem_functions hg hiD).1
        exact ⟨i, hi, Or.inl ((value_eq_of_kpair_mem hg hiD).symm.trans (hgv i hi))⟩
      · obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
        have hi := (mem_of_mem_functions hh hiD).1
        exact ⟨i, hi, Or.inr ((value_eq_of_kpair_mem hh hiD).symm.trans (hhv i hi))⟩
    have hInside {D i : V} (hi : i ∈ n) (hSide : D = L i ∨ D = U i) :
        D ⊆ realBoxFirstFailurePiece n a b c d i := by
      intro x hx
      rw [realBoxFirstFailurePiece_eq_sides hi hc hd]
      apply mem_union_iff.mpr
      rcases hSide with he | he
      · left
        change x ∈ L i
        rw [← he]
        exact hx
      · right
        change x ∈ U i
        rw [← he]
        exact hx
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro D hD
      exact (mem_union_iff.mp hD).elim
        (range_subset_of_mem_function hg D) (range_subset_of_mem_function hh D)
    · exact (finite_function_range (IsFinite.of_mem_ω hn) hg).union
        (finite_function_range (IsFinite.of_mem_ω hn) hh)
    · ext x
      constructor
      · intro hx
        obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
        obtain ⟨i, hi, hSide⟩ := hIndex D hD
        exact (mem_realBox_difference_iff_firstFailure hn).mpr
          ⟨i, hi, hInside hi hSide x hxD⟩
      · intro hx
        obtain ⟨i, hi, hxPiece⟩ := (mem_realBox_difference_iff_firstFailure hn).mp hx
        rw [realBoxFirstFailurePiece_eq_sides hi hc hd] at hxPiece
        rcases mem_union_iff.mp hxPiece with hxL | hxU
        · exact mem_sUnion_iff.mpr ⟨L i, mem_union_iff.mpr
            (Or.inl ((hgv i hi) ▸ value_mem_range hg hi)), hxL⟩
        · exact mem_sUnion_iff.mpr ⟨U i, mem_union_iff.mpr
            (Or.inr ((hhv i hi) ▸ value_mem_range hh hi)), hxU⟩
    · intro D hD E hE hne
      obtain ⟨i, hi, hDSide⟩ := hIndex D hD
      obtain ⟨j, hj, hESide⟩ := hIndex E hE
      by_cases hij : i = j
      · subst j
        rcases hDSide with rfl | rfl <;> rcases hESide with rfl | rfl
        · exact False.elim (hne rfl)
        · exact realBoxFailure_sides_disjoint hi (hValid i hi)
        · rw [inter_comm]; exact realBoxFailure_sides_disjoint hi (hValid i hi)
        · exact False.elim (hne rfl)
      · ext x
        constructor
        · intro hx
          obtain ⟨hxD, hxE⟩ := mem_inter_iff.mp hx
          have hz := mem_inter_iff.mpr ⟨hInside hi hDSide x hxD, hInside hj hESide x hxE⟩
          rw [realBoxFirstFailurePiece_disjoint hn hi hj hij] at hz
          exact False.elim (not_mem_empty hz)
        · intro hx; exact False.elim (not_mem_empty hx)
  · have hBad : ∃ i ∈ n, ¬ realLT (c ‘ i) (d ‘ i) := by
      by_contra h
      apply hValid
      intro i hi
      by_contra hBad
      exact h ⟨i, hi, hBad⟩
    obtain ⟨i, hi, hiBad⟩ := hBad
    rw [realHalfOpenBox_eq_empty_of_bad_coordinate hi hiBad, sdiff_empty]
    refine ⟨{realHalfOpenBox n a b}, ?_, IsFinite.singleton _, ?_, ?_⟩
    · intro D hD
      have he : D = realHalfOpenBox n a b := by simpa using hD
      rw [he]
      exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
    · ext x; simp
    · intro D hD E hE hne
      have hD' : D = realHalfOpenBox n a b := by simpa using hD
      have hE' : E = realHalfOpenBox n a b := by simpa using hE
      exact False.elim (hne (hD'.trans hE'.symm))

/-- Bounded half-open boxes in every finite dimension form a semiring,
including dimension zero. The construction is entirely in ZF. -/
theorem realHalfOpenBoxes_isSemiring {n : V} (hn : n ∈ (ω : V)) :
    IsSemiringOfSubsetsOn (realHalfOpenBoxes n) (realCoordinateSpace n) := by
  refine ⟨?_, realHalfOpenBoxes_empty_mem n, fun _ hK _ hL ↦
    realHalfOpenBoxes_inter_mem hK hL, ?_⟩
  · intro K hK
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, _, b, _, rfl⟩
    · exact empty_subset _
    · exact realHalfOpenBox_subset_space n a b
  · intro K hK M hM
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
    · refine ⟨∅, empty_subset _, IsFinite.of_mem_ω zero_mem_ω, ?_, ?_⟩
      · ext x; simp
      · intro D hD; exact False.elim (not_mem_empty hD)
    rcases mem_realHalfOpenBoxes.mp hM with rfl | ⟨c, hc, d, hd, rfl⟩
    · refine ⟨{realHalfOpenBox n a b}, ?_, IsFinite.singleton _, ?_, ?_⟩
      · intro D hD
        have he : D = realHalfOpenBox n a b := by simpa using hD
        rw [he]; exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
      · ext x; simp
      · intro D hD E hE hne
        have hD' : D = realHalfOpenBox n a b := by simpa using hD
        have hE' : E = realHalfOpenBox n a b := by simpa using hE
        exact False.elim (hne (hD'.trans hE'.symm))
    exact realHalfOpenBox_difference_partition hn ha hb hc hd

end LO.FirstOrder.SetTheory
