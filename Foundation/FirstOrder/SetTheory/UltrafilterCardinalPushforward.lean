module

public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pushforward preserves completeness for arbitrary cardinal bounds. -/
theorem IsUltrafilterOn.pushforward_cardinalComplete {U f X Y κ : V}
    (hU : IsUltrafilterOn U X) (hc : IsCardinalCompleteFilterOn U X κ)
    (hf : f ∈ Y ^ X) (hAC : HasChoice V) :
    IsCardinalCompleteFilterOn (filterPushforward U f X Y) Y κ := by
  refine ⟨(hU.pushforward hf).1, ?_⟩
  intro H hH hsmall
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction H U
    (fun C ↦ filterPreimage f X C) (by definability)
    (fun C hC ↦ (mem_filterPushforward.mp (hH C hC)).2)
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f X C :=
    value_eq_of_kpair_mem hg ((hgraph C hC _).mpr rfl)
  have hle := hAC.range_cardLE hg
  have hi := hc.2 (range g) (range_subset_of_mem_function hg)
    ⟨hle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hle)⟩
  have he : filterPreimage f X (intersectionWithin Y H) = intersectionWithin X (range g) := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxX, hxI⟩ := mem_filterPreimage.mp hx
      refine mem_intersectionWithin.mpr ⟨hxX, ?_⟩
      intro D hD
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hg hCD).1
      rw [← value_eq_of_kpair_mem hg hCD, hv C hC]
      exact mem_filterPreimage.mpr ⟨hxX, (mem_intersectionWithin.mp hxI).2 C hC⟩
    · intro hx
      obtain ⟨hxX, hxI⟩ := mem_intersectionWithin.mp hx
      refine mem_filterPreimage.mpr ⟨hxX, mem_intersectionWithin.mpr
        ⟨range_subset_of_mem_function hf _ (value_mem_range hf hxX), ?_⟩⟩
      intro C hC
      have hh := hxI _ (value_mem_range hg hC)
      rw [hv C hC] at hh
      exact (mem_filterPreimage.mp hh).2
  exact mem_filterPushforward.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1, he.symm ▸ hi⟩

/-- An injective pushforward preserves a lower cardinal bound on all members. -/
theorem IsUltrafilterOn.pushforward_member_cardLE {U f X Y κ : V}
    (hf : f ∈ Y ^ X) (hinj : Injective f)
    (hunif : ∀ A ∈ U, κ ≤# A) {B : V}
    (hB : B ∈ filterPushforward U f X Y) : κ ≤# B := by
  let A := filterPreimage f X B
  have hr := restrict_mem_function_of_subset hf (show A ⊆ X from sep_subset)
  have hsub : range (f ↾ A) ⊆ B := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    obtain ⟨hxf, hxA⟩ := kpair_mem_restrict_iff.mp hxy
    exact (value_eq_of_kpair_mem hf hxf) ▸ (mem_filterPreimage.mp hxA).2
  exact (hunif A (mem_filterPushforward.mp hB).2).trans ⟨f ↾ A,
    mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hr) hsub,
    fun x y z hx hy ↦ hinj x y z (kpair_mem_restrict_iff.mp hx).1 (kpair_mem_restrict_iff.mp hy).1⟩

end LO.FirstOrder.SetTheory
