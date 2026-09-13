module

public import Foundation.FirstOrder.SetTheory.GeneratedFilter

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A proper filter deciding every subset of its underlying set. -/
def IsUltrafilterOn (F X : V) : Prop :=
  IsFilterOn F X ∧ ∀ A : V, A ⊆ X → A ∈ F ∨ X \ A ∈ F

/-- Maximality among proper filters on the same underlying set. -/
def IsMaximalFilterOn (F X : V) : Prop :=
  IsFilterOn F X ∧ ∀ G : V, IsFilterOn G X → F ⊆ G → G = F

instance IsUltrafilterOn.definable : ℒₛₑₜ-relation[V] IsUltrafilterOn := by
  unfold IsUltrafilterOn
  definability

instance IsMaximalFilterOn.definable : ℒₛₑₜ-relation[V] IsMaximalFilterOn := by
  unfold IsMaximalFilterOn
  definability

theorem IsUltrafilterOn.isFilter {F X : V} (h : IsUltrafilterOn F X) : IsFilterOn F X := h.1

theorem IsMaximalFilterOn.isFilter {F X : V} (h : IsMaximalFilterOn F X) : IsFilterOn F X := h.1

theorem IsFilterOn.complement_not_mem {F X A : V} (h : IsFilterOn F X) (hA : A ∈ F) :
    X \ A ∉ F := by
  intro hAc
  have he : A ∩ (X \ A) = ∅ := by
    apply mem_ext
    intro x
    simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]
    exact fun hx ↦ hx.2.2 hx.1
  exact h.empty_not_mem (he ▸ h.inter_mem A hA (X \ A) hAc)

theorem IsUltrafilterOn.complement_mem_iff {F X A : V} (h : IsUltrafilterOn F X)
    (hAX : A ⊆ X) : X \ A ∈ F ↔ A ∉ F := by
  constructor
  · intro hAc hA
    exact h.1.complement_not_mem hA hAc
  · intro hA
    exact (h.2 A hAX).resolve_left hA

theorem IsUltrafilterOn.isMaximal {F X : V} (h : IsUltrafilterOn F X) :
    IsMaximalFilterOn F X := by
  refine ⟨h.1, ?_⟩
  intro G hG hFG
  apply subset_antisymm _ hFG
  intro A hAG
  by_contra hAF
  have hAc := (h.2 A (hG.subset_space A hAG)).resolve_left hAF
  exact hG.complement_not_mem hAG (hFG _ hAc)

/-- If the complement is absent, every filter member meets A. -/
theorem IsFilterOn.inter_nonempty_of_complement_not_mem {F X A B : V}
    (h : IsFilterOn F X) (hAc : X \ A ∉ F) (hB : B ∈ F) : IsNonempty (B ∩ A) := by
  apply ne_empty_iff_isNonempty.mp
  intro he
  apply hAc
  apply h.upward B hB (X \ A)
  · intro x hx
    refine mem_sdiff_iff.mpr ⟨h.subset_space B hB x hx, ?_⟩
    intro hxA
    exact not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hx, hxA⟩)
  · intro x hx
    exact (mem_sdiff_iff.mp hx).1

variable [V ⊧ₘ* 𝗭𝗙]

/-- Adjoining A preserves FIP when its relative complement is absent.
A finite subfamily may consist only of A; the finite lower-bound lemma
handles its remaining empty subfamily using X. -/
theorem IsFilterOn.insert_hasFiniteIntersectionProperty {F X A : V}
    (h : IsFilterOn F X) (hAc : X \ A ∉ F) : HasFiniteIntersectionProperty (insert A F) := by
  intro H hH hFin hNe
  have hHF : H \ {A} ⊆ F := by
    intro B hB
    obtain ⟨hBH, hBA⟩ := mem_sdiff_iff.mp hB
    rcases mem_insert.mp (hH B hBH) with he | hBF
    · exact (hBA (by simp [he])).elim
    · exact hBF
  have hRestFin : IsFinite (H \ {A}) := hFin.sdiff
  have hBound : ∃ U ∈ F, ∀ B ∈ H \ {A}, U ⊆ B := h.finite_lower_bound hHF hRestFin
  obtain ⟨U, hUF, hU⟩ := hBound
  have hMeet : IsNonempty (U ∩ A) := h.inter_nonempty_of_complement_not_mem hAc hUF
  obtain ⟨x, hx⟩ := hMeet
  have hxU : x ∈ U := (mem_inter_iff.mp hx).1
  have hxA : x ∈ A := (mem_inter_iff.mp hx).2
  have hxAll : ∀ B ∈ H, x ∈ B := by
    intro B hBH
    by_cases he : B = A
    · exact he.symm ▸ hxA
    · have hRest : B ∈ H \ {A} := mem_sdiff_iff.mpr ⟨hBH, by simpa using he⟩
      exact hU B hRest x hxU
  exact ⟨x, mem_sInter_iff.mpr ⟨hNe, hxAll⟩⟩

theorem IsMaximalFilterOn.isUltrafilter {F X : V} (h : IsMaximalFilterOn F X) :
    IsUltrafilterOn F X := by
  refine ⟨h.1, ?_⟩
  intro A hAX
  by_cases hAc : X \ A ∈ F
  · exact Or.inr hAc
  · have hSub : ∀ B ∈ insert A F, B ⊆ X := by
      intro B hB
      rcases mem_insert.mp hB with rfl | hBF
      · exact hAX
      · exact h.1.subset_space B hBF
    have hGen := generatedFilter_isFilterOn h.1.space_nonempty hSub
      (h.1.insert_hasFiniteIntersectionProperty hAc)
    have hIncl := subset_generatedFilter hSub
    have hFG : F ⊆ generatedFilter (insert A F) X :=
      fun B hB ↦ hIncl B (mem_insert.mpr (Or.inr hB))
    have he := h.2 _ hGen hFG
    exact Or.inl (he ▸ hIncl A (by simp))

theorem isUltrafilterOn_iff_isMaximalFilterOn (F X : V) :
    IsUltrafilterOn F X ↔ IsMaximalFilterOn F X :=
  ⟨IsUltrafilterOn.isMaximal, IsMaximalFilterOn.isUltrafilter⟩

end LO.FirstOrder.SetTheory
