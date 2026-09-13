module

public import Foundation.FirstOrder.SetTheory.PPoint

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

lemma IsPartitionOn.eq_of_common_mem {P X B C x : V} (hP : IsPartitionOn P X)
    (hB : B ∈ P) (hC : C ∈ P) (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  by_contra hBC
  exact not_mem_empty (hP.2.2 B hB C hC hBC ▸ mem_inter_iff.mpr ⟨hxB, hxC⟩)

/-- At most one point in each block; missing blocks are allowed. -/
def IsPartialSelector (A P : V) : Prop :=
  ∀ B ∈ P, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x = y

instance IsPartialSelector.definable : ℒₛₑₜ-relation[V] IsPartialSelector := by
  unfold IsPartialSelector
  definability

/-- Fill every missed block with its least natural number. Taking the
intersection of a nonempty set of ordinals gives its least element. -/
noncomputable def completePartitionSelector (P A : V) : V :=
  A ∪ {x ∈ (ω : V) ; ∃ B ∈ P, A ∩ B = ∅ ∧ x = ⋂ˢ B}

@[simp] lemma mem_completePartitionSelector {P A x : V} :
    x ∈ completePartitionSelector P A ↔ x ∈ A ∨
      x ∈ (ω : V) ∧ ∃ B ∈ P, A ∩ B = ∅ ∧ x = ⋂ˢ B := by
  simp only [completePartitionSelector, mem_union_iff, mem_sep_iff]

instance completePartitionSelector.definable : ℒₛₑₜ-function₂[V] completePartitionSelector := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C P A ↦ ∀ x, x ∈ C ↔ x ∈ A ∨
      x ∈ (ω : V) ∧ ∃ B ∈ P, A ∩ B = ∅ ∧ x = ⋂ˢ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = completePartitionSelector (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_completePartitionSelector]

theorem completePartitionSelector_spec {P A : V} (hP : IsPartitionOn P ω)
    (hAω : A ⊆ (ω : V)) (hSel : IsPartialSelector A P) :
    A ⊆ completePartitionSelector P A ∧ completePartitionSelector P A ⊆ (ω : V) ∧
      ∀ B ∈ P, ∃ x : V, completePartitionSelector P A ∩ B = {x} := by
  have hMin : ∀ B ∈ P, ⋂ˢ B ∈ B := by
    intro B hB
    letI := (hP.1 B hB).2
    exact IsOrdinal.sInter_mem (fun n hn ↦ IsOrdinal.nat ((hP.1 B hB).1 n hn))
  refine ⟨fun x hx ↦ mem_completePartitionSelector.mpr (Or.inl hx), ?_, ?_⟩
  · intro x hx
    exact (mem_completePartitionSelector.mp hx).elim (hAω x) And.left
  · intro B hB
    rcases eq_empty_or_isNonempty (A ∩ B) with he | hNe
    · refine ⟨⋂ˢ B, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hxS, hxB⟩
        rcases mem_completePartitionSelector.mp hxS with hxA | ⟨_, C, hC, _, hxC⟩
        · exact (not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hxA, hxB⟩)).elim
        · have hxCin : x ∈ C := hxC.symm ▸ hMin C hC
          have hCB := hP.eq_of_common_mem hC hB hxCin hxB
          exact hxC.trans (congrArg sInter hCB)
      · intro hx
        subst x
        exact ⟨mem_completePartitionSelector.mpr (Or.inr
          ⟨(hP.1 B hB).1 _ (hMin B hB), B, hB, he, rfl⟩), hMin B hB⟩
    · obtain ⟨x, hx⟩ := hNe
      obtain ⟨hxA, hxB⟩ := mem_inter_iff.mp hx
      refine ⟨x, ?_⟩
      ext y
      simp only [mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hyS, hyB⟩
        rcases mem_completePartitionSelector.mp hyS with hyA | ⟨_, C, hC, heC, hyC⟩
        · exact hSel B hB y (mem_inter_iff.mpr ⟨hyA, hyB⟩) x (mem_inter_iff.mpr ⟨hxA, hxB⟩)
        · have hyCin : y ∈ C := hyC.symm ▸ hMin C hC
          have hCB := hP.eq_of_common_mem hC hB hyCin hyB
          have hxC : x ∈ C := hCB.symm ▸ hxB
          exact (not_mem_empty (heC ▸ mem_inter_iff.mpr ⟨hxA, hxC⟩)).elim
      · intro hy
        subst y
        exact ⟨mem_completePartitionSelector.mpr (Or.inl hxA), hxB⟩

/-- The exact-singleton definition agrees with the usual at-most-one
selector formulation, since filters are upward closed. -/
theorem isRamseyUltrafilter_iff_partial_selectors {U : V} :
    IsRamseyUltrafilter U ↔ IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧
      ∀ P : V, IsOmegaPartition P → (∀ B ∈ P, B ∉ U) →
        ∃ A ∈ U, IsPartialSelector A P := by
  constructor
  · rintro ⟨hU, hNP, hRam⟩
    refine ⟨hU, hNP, ?_⟩
    intro P hP hAvoid
    obtain ⟨A, hAU, hA⟩ := hRam P hP hAvoid
    refine ⟨A, hAU, ?_⟩
    intro B hB x hx y hy
    obtain ⟨z, he⟩ := hA B hB
    exact (mem_singleton_iff.mp (he ▸ hx)).trans (mem_singleton_iff.mp (he ▸ hy)).symm
  · rintro ⟨hU, hNP, hRam⟩
    refine ⟨hU, hNP, ?_⟩
    intro P hP hAvoid
    obtain ⟨A, hAU, hA⟩ := hRam P hP hAvoid
    obtain ⟨hSub, hω, hSel⟩ := completePartitionSelector_spec hP.1 (hU.1.subset_space A hAU) hA
    exact ⟨completePartitionSelector P A, hU.1.upward A hAU _ hSub hω, hSel⟩

end LO.FirstOrder.SetTheory
