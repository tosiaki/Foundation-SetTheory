module

public import Foundation.FirstOrder.SetTheory.IdealAtoms
public import Foundation.FirstOrder.SetTheory.MeasurableCardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def idealConullFilter (I X A : V) : V := {B ∈ ℘ X; A \ B ∈ I}

@[simp] theorem mem_idealConullFilter {I X A B : V} :
    B ∈ idealConullFilter I X A ↔ B ⊆ X ∧ A \ B ∈ I := by
  simp only [idealConullFilter, mem_sep_iff, mem_power_iff]

instance idealConullFilter.definable : ℒₛₑₜ-function₃[V] idealConullFilter := by
  have hh : ℒₛₑₜ-relation₄[V] (fun F I X A ↦ ∀ B, B ∈ F ↔ B ⊆ X ∧ A \ B ∈ I) := by definability
  apply hh.of_iff
  intro v
  change v 0 = idealConullFilter (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_idealConullFilter]

theorem IsIdealOn.conullFilter {I X A : V} (h : IsIdealOn I X)
    (hA : A ⊆ X) (hp : A ∉ I) : IsFilterOn (idealConullFilter I X A) X := by
  constructor
  · intro B hB; exact (mem_idealConullFilter.mp hB).1
  · apply mem_idealConullFilter.mpr
    have he : A \ X = ∅ := by
      ext x
      have hh := hA x
      simp only [mem_sdiff_iff, not_mem_empty]
      tauto
    exact ⟨subset_refl X, he.symm ▸ h.empty_mem⟩
  · intro hh
    have he : A \ (∅ : V) = A := by ext x; simp
    exact hp (he ▸ (mem_idealConullFilter.mp hh).2)
  · intro B hB C hC
    obtain ⟨hBX, hBI⟩ := mem_idealConullFilter.mp hB
    obtain ⟨hCX, hCI⟩ := mem_idealConullFilter.mp hC
    have he : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
      ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
    exact mem_idealConullFilter.mpr ⟨fun x hx ↦ hBX x (mem_inter_iff.mp hx).1,
      he.symm ▸ h.union_mem _ hBI _ hCI⟩
  · intro B hB C hBC hCX
    refine mem_idealConullFilter.mpr ⟨hCX, h.downward _ (mem_idealConullFilter.mp hB).2 _ ?_⟩
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxA, fun hxB ↦ hxC (hBC x hxB)⟩

theorem IsIdealAtom.conull_ultrafilter {I X A : V} (ha : IsIdealAtom I X A)
    (h : IsIdealOn I X) : IsUltrafilterOn (idealConullFilter I X A) X := by
  refine ⟨h.conullFilter ha.1 ha.2.1, ?_⟩
  intro B hBX
  have hiA : A ∩ B ⊆ A := fun x hx ↦ (mem_inter_iff.mp hx).1
  rcases ha.2.2 (A ∩ B) hiA with hi | hi
  · right
    have he : A \ (X \ B) = A ∩ B := by
      ext x
      have hxX := ha.1 x
      simp only [mem_sdiff_iff, mem_inter_iff]; tauto
    exact mem_idealConullFilter.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, he.symm ▸ hi⟩
  · left
    have he : A \ (A ∩ B) = A \ B := by
      ext x; simp only [mem_sdiff_iff, mem_inter_iff]; tauto
    exact mem_idealConullFilter.mpr ⟨hBX, he ▸ hi⟩

theorem IsCardinalCompleteIdealOn.conullFilter_cardinalComplete {I X A κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hκ : IsCardinal κ)
    (hA : A ⊆ X) (hpos : A ∉ I) : IsCardinalCompleteFilterOn (idealConullFilter I X A) X κ := by
  refine ⟨h.1.conullFilter hA hpos, ?_⟩
  intro H hH hsmall
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction H I
    (fun C ↦ A \ C) (by definability) (fun C hC ↦ (mem_idealConullFilter.mp (hH C hC)).2)
  have hv (C : V) (hC : C ∈ H) : f ‘ C = A \ C :=
    value_eq_of_kpair_mem hf ((hg C hC _).mpr rfl)
  have hrle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl
  have hrsmall : range f <# κ := ⟨hrle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hrle)⟩
  have hu : ⋃ˢ (range f) = A \ intersectionWithin X H := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hf hCD).1
      rw [← value_eq_of_kpair_mem hf hCD, hv C hC] at hxD
      obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hxD
      exact mem_sdiff_iff.mpr ⟨hxA, fun hh ↦ hxC ((mem_intersectionWithin.mp hh).2 C hC)⟩
    · intro hx
      obtain ⟨hxA, hxI⟩ := mem_sdiff_iff.mp hx
      have hn : ¬ ∀ C ∈ H, x ∈ C := fun hh ↦ hxI (mem_intersectionWithin.mpr ⟨hA x hxA, hh⟩)
      push_neg at hn
      obtain ⟨C, hC, hxC⟩ := hn
      refine mem_sUnion_iff.mpr ⟨f ‘ C, value_mem_range hf hC, ?_⟩
      rw [hv C hC]
      exact mem_sdiff_iff.mpr ⟨hxA, hxC⟩
  exact mem_idealConullFilter.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1,
    hu ▸ h.2 _ (range_subset_of_mem_function hf) hrsmall⟩

theorem IsCardinalCompleteIdealOn.measurable_of_atom {I κ A : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) (ha : IsIdealAtom I κ A) : IsMeasurableCardinal κ := by
  have hU := ha.conull_ultrafilter h.1
  refine ⟨hκ, hω, idealConullFilter I κ A, hU, ?_, h.conullFilter_cardinalComplete hκ ha.1 ha.2.1⟩
  intro hpr
  obtain ⟨x, hx, hsing⟩ := hU.isPrincipal_iff_singleton_mem.mp hpr
  have hdiff := (mem_idealConullFilter.mp hsing).2
  apply ha.2.1
  apply h.1.downward _ (h.1.union_mem _ hdiff _ (hs x hx)) A
  intro y hy
  by_cases hyx : y ∈ ({x} : V)
  · exact mem_union_iff.mpr (Or.inr hyx)
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hy, hyx⟩))

theorem IsCardinalCompleteIdealOn.measurable_or_atomless {I κ : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) : IsMeasurableCardinal κ ∨ IsAtomlessIdealOn I κ := by
  classical
  by_cases ha : ∃ A, IsIdealAtom I κ A
  · obtain ⟨A, hA⟩ := ha
    exact Or.inl (h.measurable_of_atom hκ hω hs hA)
  · exact Or.inr ⟨h.1, fun A _ hA ↦ ha ⟨A, hA⟩⟩

end LO.FirstOrder.SetTheory
