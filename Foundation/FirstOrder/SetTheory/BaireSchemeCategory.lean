module

public import Foundation.FirstOrder.SetTheory.BaireSchemeDropouts
public import Foundation.FirstOrder.SetTheory.BaireProperty

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Immediate successors of a Baire-property scheme have a Baire-property
union. Their natural-number family is definable, not selected data. -/
theorem hasBaireProperty_baireSchemeChildUnion {T G p : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hEach : ∀ q ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ q))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    HasBaireProperty T (baireSchemeChildUnion (Topology.space T) G p) := by
  obtain ⟨c, hc, hValue, hUnion⟩ := exists_baireSchemeChild_family hG hp
  have hUnionBP : HasBaireProperty T (⋃ˢ range c) := by
    apply hasBaireProperty_sUnion hT hCC
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl (ω : V)) hc)
    intro C hC
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions hc hkC).1
    rw [← value_eq_of_kpair_mem hc hkC, hValue k hk]
    exact hEach _ (baireSchemeChild_mem hp hk)
  exact hUnion ▸ hUnionBP

/-- A Baire-property scheme has Baire-property dropouts under countable
choice, by the countable successor union and finite difference closure. -/
theorem hasBaireProperty_baireSchemeDropout {T G p : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hEach : ∀ q ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ q))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    HasBaireProperty T (baireSchemeDropout (Topology.space T) G p) := by
  exact (hEach p hp).diff hT (hasBaireProperty_baireSchemeChildUnion hT hCC hG hEach hp)

/-- A Baire-property countable-prefix scheme with meager dropouts has a
Baire-property Suslin operation. Least-child recursion bounds the operation
between the root minus a countable meager union and the root. No monotonicity,
Baire-space, Hausdorff, or nonemptiness assumption is required. -/
theorem hasBaireProperty_suslin_of_meager_dropouts {T G : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hEach : ∀ p ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ p))
    (hDrop : ∀ p ∈ (denseSequencePrefixParameters : V),
      IsMeager T (baireSchemeDropout (Topology.space T) G p)) :
    HasBaireProperty T (suslinOperation (Topology.space T) G) := by
  obtain ⟨D, hD, hValue, hUnion⟩ := exists_baireSchemeDropout_family hG
  have hUnionMeager : IsMeager T (⋃ˢ range D) := by
    apply isMeager_sUnion hCC
      (range_cardLE_omega_of_mem_function_of_cardLE_omega denseSequencePrefixParameters_cardLE_omega hD)
    intro C hC
    obtain ⟨p, hpC⟩ := mem_range_iff.mp hC
    have hp := (mem_of_mem_functions hD hpC).1
    rw [← value_eq_of_kpair_mem hD hpC, hValue p hp]
    exact hDrop p hp
  have hNMeager : IsMeager T (baireSchemeDropoutUnion (Topology.space T) G) :=
    hUnion ▸ hUnionMeager
  have hRoot := hEach _ baireSchemeRoot_mem
  have hLowerBP : HasBaireProperty T
      ((G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion (Topology.space T) G) :=
    hRoot.diff hT (hNMeager.hasBaireProperty hT)
  have hBelow : (G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion (Topology.space T) G ⊆
      suslinOperation (Topology.space T) G := by
    intro x hx
    obtain ⟨hxRoot, hxNot⟩ := mem_sdiff_iff.mp hx
    by_contra hxNotSuslin
    exact hxNot (baireScheme_root_sdiff_suslin_subset_dropouts hG x
      (mem_sdiff_iff.mpr ⟨hxRoot, hxNotSuslin⟩))
  have hAbove : suslinOperation (Topology.space T) G ⊆ G ‘ (baireSchemeRoot : V) := by
    intro x hx
    obtain ⟨_, c, _, hAlong⟩ := mem_sep_iff.mp hx
    have hZero : c ↾ (0 : V) = ∅ := by
      ext z
      simp only [mem_restrict_iff, zero_def, not_mem_empty, false_and, exists_false, and_false]
    simpa only [baireSchemeRoot, hZero] using hAlong 0 zero_mem_ω
  apply hLowerBP.of_meager_sandwich hT hRoot.1 hBelow hAbove
  apply hNMeager.of_subset
  intro x hx
  obtain ⟨hxRoot, hxNotLower⟩ := mem_sdiff_iff.mp hx
  by_contra hxNotN
  exact hxNotLower (mem_sdiff_iff.mpr ⟨hxRoot, hxNotN⟩)

end LO.FirstOrder.SetTheory
