module

public import Foundation.FirstOrder.SetTheory.BorelHierarchyExhaustion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Each additive level is closed under countable unions. Countable choice
selects the countable union witnesses, not a family of metatheoretic choices. -/
theorem IsTopologicalSpace.borelSigma_sUnion (hCC : HasCountableChoice V)
    {T α H : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hH : H ⊆ borelSigma T α) (hc : H ≤# (ω : V)) : ⋃ˢ H ∈ borelSigma T α := by
  by_cases hz : α = ∅
  · rw [hz, borelSigma_zero] at hH ⊢
    exact hT.sUnion_mem hH
  have hTotal : ∀ A ∈ H, ∃ K ∈ ℘ (℘ (Topology.space T)),
      K ≤# (ω : V) ∧ A = ⋃ˢ K ∧ ∀ B ∈ K, ∃ β ∈ α, B ∈ borelPi T β := by
    intro A hA
    obtain ⟨_, K, hKc, he, hK⟩ := (mem_borelSigma_of_nonzero hα hz).mp (hH A hA)
    refine ⟨K, mem_power_iff.mpr ?_, hKc, he, hK⟩
    intro B hB
    obtain ⟨β, _, hBβ⟩ := hK B hB
    exact mem_power_iff.mpr (mem_borelPi.mp hBβ).1
  obtain ⟨g, hg, hSpec⟩ := hCC.select_definable_relation hc
    (fun A K ↦ K ≤# (ω : V) ∧ A = ⋃ˢ K ∧ ∀ B ∈ K, ∃ β ∈ α, B ∈ borelPi T β)
    (by definability) hTotal
  have hRange : range g ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega hc hg
  have hFlatten : ⋃ˢ range g ≤# (ω : V) := hCC.sUnion_countable hRange (by
    intro K hK
    obtain ⟨A, hAK⟩ := mem_range_iff.mp hK
    have hA := (mem_of_mem_functions hg hAK).1
    exact value_eq_of_kpair_mem hg hAK ▸ (hSpec A hA).1)
  have hEq : ⋃ˢ H = ⋃ˢ (⋃ˢ range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      rw [(hSpec A hA).2.1] at hxA
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxA
      exact mem_sUnion_iff.mpr ⟨B,
        mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA, hB⟩, hxB⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨K, hK, hBK⟩ := mem_sUnion_iff.mp hB
      obtain ⟨A, hAK⟩ := mem_range_iff.mp hK
      have hA := (mem_of_mem_functions hg hAK).1
      have hv := value_eq_of_kpair_mem hg hAK
      apply mem_sUnion_iff.mpr
      refine ⟨A, hA, ?_⟩
      rw [(hSpec A hA).2.1, hv]
      exact mem_sUnion_iff.mpr ⟨B, hBK, hxB⟩
  apply (mem_borelSigma_of_nonzero hα hz).mpr
  refine ⟨?_, ⋃ˢ range g, hFlatten, hEq, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (borelSets_isSigmaAlgebra T).1.subset_space A
      (hT.borelSigma_subset_borelSets hα A (hH A hA)) x hxA
  · intro B hB
    obtain ⟨K, hK, hBK⟩ := mem_sUnion_iff.mp hB
    obtain ⟨A, hAK⟩ := mem_range_iff.mp hK
    have hA := (mem_of_mem_functions hg hAK).1
    exact (hSpec A hA).2.2 B ((value_eq_of_kpair_mem hg hAK).symm ▸ hBK)

/-- Multiplicative levels are closed under relative countable intersections,
including the empty intersection, whose value is the entire space. -/
theorem IsTopologicalSpace.borelPi_intersectionWithin (hCC : HasCountableChoice V)
    {T α H : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hH : H ⊆ borelPi T α) (hc : H ≤# (ω : V)) :
    intersectionWithin (Topology.space T) H ∈ borelPi T α := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction H
    (borelSigma T α) (fun A ↦ Topology.space T \ A)
    (Language.DefinableFunction₂.comp (F := SDiff.sdiff)
      (Language.DefinableFunction.const (Topology.space T))
      (Language.DefinableFunction.projection 0))
    (fun A hA ↦ (mem_borelPi.mp (hH A hA)).2)
  have hUnion := hT.borelSigma_sUnion hCC hα (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hc hg)
  have he : Topology.space T \ intersectionWithin (Topology.space T) H = ⋃ˢ range g := by
    ext x
    simp only [mem_sdiff_iff, mem_intersectionWithin]
    constructor
    · intro hx
      have hn : ¬ ∀ A ∈ H, x ∈ A := fun h ↦ hx.2 ⟨hx.1, h⟩
      obtain ⟨A, hA⟩ := not_forall.mp hn
      have hAx : A ∈ H ∧ x ∉ A := by tauto
      exact mem_sUnion_iff.mpr ⟨Topology.space T \ A,
        mem_range_of_kpair_mem ((hGraph A hAx.1 _).mpr rfl),
        mem_sdiff_iff.mpr ⟨hx.1, hAx.2⟩⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨A, hAB⟩ := mem_range_iff.mp hB
      have hA := (mem_of_mem_functions hg hAB).1
      have hb := (hGraph A hA B).mp hAB
      rw [hb] at hxB
      obtain ⟨hxX, hxA⟩ := mem_sdiff_iff.mp hxB
      exact ⟨hxX, fun h ↦ hxA (h.2 A hA)⟩
  exact mem_borelPi.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1, he.symm ▸ hUnion⟩

theorem IsTopologicalSpace.borelPi_sInter (hCC : HasCountableChoice V)
    {T α H : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hne : IsNonempty H) (hH : H ⊆ borelPi T α) (hc : H ≤# (ω : V)) :
    ⋂ˢ H ∈ borelPi T α := by
  have he := intersectionWithin_eq_sInter hne
    (fun A hA ↦ (mem_borelPi.mp (hH A hA)).1)
  exact he ▸ hT.borelPi_intersectionWithin hCC hα hH hc

end LO.FirstOrder.SetTheory
