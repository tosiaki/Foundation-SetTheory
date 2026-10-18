module

public import Foundation.FirstOrder.SetTheory.BaireImageKernel
public import Foundation.FirstOrder.SetTheory.BairePrefixAssembly
public import Foundation.FirstOrder.SetTheory.BaireImageCantorScheme
public import Foundation.FirstOrder.SetTheory.CantorSpaceCompactness
public import Foundation.FirstOrder.SetTheory.CompactHausdorff

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An uncountable continuous Baire image in a Hausdorff space contains
a compact, nonempty perfect subset embedded as Cantor space. Countable
choice is used only for the source image-condensation kernel; all binary
splittings and branch constructions are deterministic. The target need
not be second countable, metrizable, complete, or a Baire space. -/
theorem IsContinuousMap.exists_perfect_cantorSubset {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCC : HasCountableChoice V) (hUncount : ¬ range f ≤# (ω : V)) :
    ∃ g, IsTopologicalEmbedding g (cantorSpace : V) T ∧ range g ⊆ range f ∧
      IsCompactSubset T (range g) ∧ IsPerfect T (range g) ∧ IsNonempty (range g) := by
  have hSecond : IsSecondCountable (baireSpace : V) := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using
      (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable
  obtain ⟨B, hCount, hBasis⟩ := hSecond.exists_countable_basis
  obtain ⟨K, hK, hKUncount, hLocal⟩ :=
    exists_uncountable_image_kernel baireSpace_isTopologicalSpace hCC hBasis hCount hf.1 hUncount
  obtain ⟨x, hx, _⟩ := exists_two_of_not_cardLE_omega hKUncount
  obtain ⟨a, ha, _⟩ := mem_image_iff.mp hx
  have hThick : ∀ p ∈ baireKernelPrefixes K,
      ¬ image f (baireKernelCell K p) ≤# (ω : V) := by
    intro p hp
    obtain ⟨hp, hNe⟩ := mem_baireKernelPrefixes.mp hp
    obtain ⟨c, hc⟩ := hNe
    have hcP := (mem_inter_iff.mp hc).2
    obtain ⟨hcFun, hAgree⟩ := mem_bairePrefixNeighborhood.mp hcP
    have hn : kpair.π₁ p ∈ (ω : V) := by
      obtain ⟨n, hn, v, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
      simpa only [he, kpair.π₁_kpair] using hn
    have hOpen : bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p) ∈
        Topology.topology (baireSpace : V) := by
      rw [← bairePrefixNeighborhood_eq_of_values hAgree]
      exact bairePrefixNeighborhood_open hcFun hn
    exact hLocal _ hOpen ⟨c, hc⟩
  obtain ⟨g, hg, hInj, hRange⟩ :=
    hf.exists_cantor_injection_of_thick_kernel hHaus hK ⟨a, ha⟩ hThick
  have hCompact : IsCompactSubset (cantorSpace : V) (Topology.space (cantorSpace : V)) := by
    simpa only [cantorSpace_carrier_eq] using (cantorSpace_isCompact (V := V))
  have hPerfect := hg.perfect_range_of_compact cantorSpace_isTopologicalSpace hT hHaus
    hCompact hInj (fun _ hx ↦ cantorSpace_isLimitPoint hx)
  have hNonempty : IsNonempty (range g) := by
    obtain ⟨c, hc, _⟩ := graph_exists_mem_function_of_definableFunction
      (ω : V) (2 : V) (fun _ ↦ (0 : V)) (by definability)
      (fun _ _ ↦ (mem_two_iff _).mpr (Or.inl rfl))
    have hcS : c ∈ Topology.space (cantorSpace : V) := by rwa [cantorSpace_carrier_eq]
    exact ⟨g ‘ c, value_mem_range hg.1 hcS⟩
  exact ⟨g, hg.isTopologicalEmbedding_of_compact cantorSpace_isTopologicalSpace hT hHaus
    hCompact hInj, hRange, hg.range_compact hCompact, hPerfect, hNonempty⟩

/-- The set formulation of the perfect-set theorem for continuous Baire
images. In particular this applies to any second-countable Hausdorff
target, without requiring a stronger separation or completeness axiom. -/
theorem exists_perfectSubset_of_uncountable_baireImage {T A : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) (hCC : HasCountableChoice V)
    (hImage : ∃ f, IsContinuousMap f (baireSpace : V) T ∧ range f = A)
    (hUncount : ¬ A ≤# (ω : V)) :
    ∃ P, P ⊆ A ∧ IsNonempty P ∧ IsCompactSubset T P ∧ IsPerfect T P ∧
      ∃ g, IsTopologicalEmbedding g (cantorSpace : V) T ∧ range g = P := by
  obtain ⟨f, hf, rfl⟩ := hImage
  obtain ⟨g, hEmbed, hSub, hCompact, hPerfect, hNonempty⟩ :=
    hf.exists_perfect_cantorSubset hT hHaus hCC hUncount
  exact ⟨range g, hSub, hNonempty, hCompact, hPerfect, g, hEmbed, rfl⟩

end LO.FirstOrder.SetTheory

