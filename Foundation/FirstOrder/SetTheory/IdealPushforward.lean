module

public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The countable bound concerns literally disjoint positive subsets of X. -/
def HasCountableDisjointPositiveSets (I X : V) : Prop :=
  ∀ H, H ⊆ ℘ X → (∀ A ∈ H, A ∉ I) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → A ∩ B = ∅) → H ≤# (ω : V)

instance HasCountableDisjointPositiveSets.definable :
    ℒₛₑₜ-relation[V] HasCountableDisjointPositiveSets := by
  unfold HasCountableDisjointPositiveSets
  definability

/-- Inverse-image transport, restricted to a possibly smaller source A. -/
noncomputable def idealPushforward (I f A Y : V) : V := filterPushforward I f A Y

@[simp] theorem mem_idealPushforward {I f A Y C : V} :
    C ∈ idealPushforward I f A Y ↔ C ⊆ Y ∧ filterPreimage f A C ∈ I := mem_filterPushforward

instance idealPushforward.definable : ℒₛₑₜ-function₄[V] idealPushforward := filterPushforward.definable

theorem IsIdealOn.pushforward {I X A Y f : V} (hI : IsIdealOn I X)
    (hA : A ⊆ X) (hpos : A ∉ I) (hf : f ∈ Y ^ A) :
    IsIdealOn (idealPushforward I f A Y) Y := by
  have hempty : filterPreimage f A (∅ : V) = ∅ := by ext x; simp
  have htop : filterPreimage f A Y = A := by
    ext x
    simp only [mem_filterPreimage]
    exact ⟨And.left, fun hx ↦ ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  constructor
  · intro C hC; exact (mem_idealPushforward.mp hC).1
  · exact mem_idealPushforward.mpr ⟨empty_subset _, hempty.symm ▸ hI.empty_mem⟩
  · intro hh; exact hpos (htop ▸ (mem_idealPushforward.mp hh).2)
  · intro C hC D hD
    obtain ⟨hCY, hCI⟩ := mem_idealPushforward.mp hC
    obtain ⟨hDY, hDI⟩ := mem_idealPushforward.mp hD
    have he : filterPreimage f A (C ∪ D) = filterPreimage f A C ∪ filterPreimage f A D := by
      ext x; simp only [mem_filterPreimage, mem_union_iff]; tauto
    exact mem_idealPushforward.mpr ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hCY x) (hDY x),
      he.symm ▸ hI.union_mem _ hCI _ hDI⟩
  · intro C hC D hDC
    obtain ⟨hCY, hCI⟩ := mem_idealPushforward.mp hC
    refine mem_idealPushforward.mpr ⟨subset_trans hDC hCY, hI.downward _ hCI _ ?_⟩
    intro x hx
    obtain ⟨hxA, hxf⟩ := mem_filterPreimage.mp hx
    exact mem_filterPreimage.mpr ⟨hxA, hDC _ hxf⟩

theorem IsSigmaCompleteIdealOn.pushforward {I X A Y f : V}
    (hI : IsSigmaCompleteIdealOn I X) (hA : A ⊆ X) (hpos : A ∉ I) (hf : f ∈ Y ^ A) :
    IsSigmaCompleteIdealOn (idealPushforward I f A Y) Y := by
  refine ⟨hI.1.pushforward hA hpos hf, ?_⟩
  intro H hH hsmall
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction H I
    (fun C ↦ filterPreimage f A C) (by definability)
    (fun C hC ↦ (mem_idealPushforward.mp (hH C hC)).2)
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f A C :=
    value_eq_of_kpair_mem hg ((hgraph C hC _).mpr rfl)
  have he : filterPreimage f A (⋃ˢ H) = ⋃ˢ (range g) := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxu⟩ := mem_filterPreimage.mp hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxu
      refine mem_sUnion_iff.mpr ⟨g ‘ C, value_mem_range hg hC, ?_⟩
      rw [hv C hC]
      exact mem_filterPreimage.mpr ⟨hxA, hxC⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hg hCD).1
      rw [← value_eq_of_kpair_mem hg hCD, hv C hC] at hxD
      obtain ⟨hxA, hxC⟩ := mem_filterPreimage.mp hxD
      exact mem_filterPreimage.mpr ⟨hxA, mem_sUnion_iff.mpr ⟨C, hC, hxC⟩⟩
  refine mem_idealPushforward.mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.mp hy
    exact (mem_idealPushforward.mp (hH C hC)).1 y hyC
  · rw [he]
    exact hI.2 (range g) (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hsmall hg)

theorem HasCountableDisjointPositiveSets.pushforward {I X A Y f : V}
    (hcc : HasCountableDisjointPositiveSets I X) (hI : IsIdealOn I X)
    (hA : A ⊆ X) : HasCountableDisjointPositiveSets (idealPushforward I f A Y) Y := by
  intro H hHY hpos hdisj
  have hpre (C : V) : filterPreimage f A C ⊆ X :=
    fun x hx ↦ hA x (mem_filterPreimage.mp hx).1
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction H (℘ X)
    (fun C ↦ filterPreimage f A C) (by definability) (fun C _ ↦ mem_power_iff.mpr (hpre C))
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f A C :=
    value_eq_of_kpair_mem hg ((hgraph C hC _).mpr rfl)
  have hnull (C : V) (hC : C ∈ H) : filterPreimage f A C ∉ I :=
    fun hh ↦ hpos C hC (mem_idealPushforward.mpr ⟨mem_power_iff.mp (hHY C hC), hh⟩)
  have hdp {C D : V} (hC : C ∈ H) (hD : D ∈ H) (hne : C ≠ D) :
      filterPreimage f A C ∩ filterPreimage f A D = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp hx
    have hh := mem_inter_iff.mpr ⟨(mem_filterPreimage.mp hxC).2, (mem_filterPreimage.mp hxD).2⟩
    exact not_mem_empty ((hdisj C hC D hD hne) ▸ hh)
  have hinj : Injective g := by
    intro C D E hCE hDE
    have hC := (mem_of_mem_functions hg hCE).1
    have hD := (mem_of_mem_functions hg hDE).1
    by_contra hne
    have he := ((hgraph C hC E).mp hCE).symm.trans ((hgraph D hD E).mp hDE)
    have hem : filterPreimage f A C = ∅ := by
      have hh := hdp hC hD hne
      rw [← he] at hh
      simpa using hh
    exact hnull C hC (hem.symm ▸ hI.empty_mem)
  have hr := hcc (range g) (range_subset_of_mem_function hg) (by
      intro E hE
      obtain ⟨C, hCE⟩ := mem_range_iff.mp hE
      have hC := (mem_of_mem_functions hg hCE).1
      rw [(hgraph C hC E).mp hCE]
      exact hnull C hC) (by
      intro E hE F hF hEF
      obtain ⟨C, hCE⟩ := mem_range_iff.mp hE
      obtain ⟨D, hDF⟩ := mem_range_iff.mp hF
      have hC := (mem_of_mem_functions hg hCE).1
      have hD := (mem_of_mem_functions hg hDF).1
      have hCEq := (hgraph C hC E).mp hCE
      have hDEq := (hgraph D hD F).mp hDF
      rw [hCEq, hDEq]
      exact hdp hC hD (fun he ↦ hEF (hCEq.trans ((congrArg (filterPreimage f A) he).trans hDEq.symm))))
  exact (show H ≤# range g from ⟨g, mem_function_range_of_mem_function hg, hinj⟩).trans hr

end LO.FirstOrder.SetTheory
