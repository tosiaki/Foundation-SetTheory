module

public import Foundation.FirstOrder.SetTheory.BaireImagePrefixClosures

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The canonical closed scheme of a continuous function consists of the
closures of the images of finite-prefix cylinders. Its Suslin operation is
exactly the range, without any internal choice principle. -/
theorem IsContinuousMap.exists_closedSuslinScheme {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) :
    ∃ F, IsClosedSuslinScheme T F ∧ range f = suslinOperation (Topology.space T) F := by
  let C : V → V := fun p ↦ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)
  have hCdef : ℒₛₑₜ-function₁[V] C := by dsimp [C]; definability
  let G : V → V := fun p ↦ closure T (image f (C p))
  have hGdef : ℒₛₑₜ-function₁[V] G := by
    dsimp [G]
    exact Language.DefinableFunction₂.comp (F := closure) (by definability)
      (Language.DefinableFunction₂.comp (F := image) (by definability) hCdef)
  obtain ⟨F, hF, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (denseSequencePrefixParameters : V) (℘ (Topology.space T)) G hGdef
    (fun p hp ↦ mem_power_iff.mpr hT.closure_isClosed.subset_space)
  have hVal : ∀ p ∈ (denseSequencePrefixParameters : V), F ‘ p = G p :=
    fun p hp ↦ value_eq_of_kpair_mem hF ((hGraph p hp _).mpr rfl)
  have hBranchVal : ∀ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
      F ‘ ⟨n, c ↾ n⟩ₖ = closure T (image f (bairePrefixNeighborhood c n)) := by
    intro c hc n hn
    rw [hVal _ (kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn)⟩)]
    simp only [G, C, kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter hc hn]
  refine ⟨F, ⟨hF, ?_⟩, subset_antisymm ?_ ?_⟩
  · intro p hp
    rw [hVal p hp]
    exact hT.closure_isClosed
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    obtain ⟨hcS, hxT⟩ := mem_of_mem_functions hf.1 hcx
    have hc : c ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
    apply mem_sep_iff.mpr
    refine ⟨hxT, c, hc, fun n hn ↦ ?_⟩
    rw [hBranchVal c hc n hn]
    apply hT.subset_closure
    exact mem_inter_iff.mpr ⟨mem_image_iff.mpr
      ⟨c, mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩, hcx⟩, hxT⟩
  · intro x hx
    obtain ⟨_hxT, c, hc, hAlong⟩ := mem_sep_iff.mp hx
    have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [baireSpace_carrier_eq]
    have hEq : x = f ‘ c := hf.eq_value_of_mem_closure_prefix_images hT hHaus hc (by
      intro n hn
      simpa only [hBranchVal c hc n hn] using hAlong n hn)
    rw [hEq]
    exact value_mem_range hf.1 hcS

/-- The Suslin characterization of continuous Baire images in a Polish
space. Nonemptiness is necessary; all assertions are internal to ZF. -/
theorem IsPolishMetricOn.suslinScheme_iff_baireImage {d X A : V}
    (hd : IsPolishMetricOn d X) (hNe : IsNonempty A) :
    (∃ F, IsClosedSuslinScheme (metricTopologicalSpace d X) F ∧ A = suslinOperation X F) ↔
      ∃ f, IsContinuousMap f (baireSpace : V) (metricTopologicalSpace d X) ∧ range f = A := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact hd.suslinOperation_exists_continuous_baireMap hF hNe
  · rintro ⟨f, hf, hRange⟩
    obtain ⟨F, hF, hEq⟩ := hf.exists_closedSuslinScheme
      (metricTopologicalSpace_isTopologicalSpace hd.isMetricOn)
      (metricTopologicalSpace_isHausdorff hd.isMetricOn)
    exact ⟨F, hF, by simpa only [space_metricTopologicalSpace, hRange] using hEq⟩

theorem IsPolishMetricSpace.suslinScheme_iff_baireImage {M A : V}
    (hM : IsPolishMetricSpace M) (hNe : IsNonempty A) :
    (∃ F, IsClosedSuslinScheme (Metric.topologicalSpace M) F ∧
      A = suslinOperation (Metric.space M) F) ↔
        ∃ f, IsContinuousMap f (baireSpace : V) (Metric.topologicalSpace M) ∧ range f = A :=
  IsPolishMetricOn.suslinScheme_iff_baireImage hM hNe

end LO.FirstOrder.SetTheory
