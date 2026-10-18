module

public import Foundation.FirstOrder.SetTheory.CountableCoverSelector
public import Foundation.FirstOrder.SetTheory.BaireSchemeLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countably many small basis neighborhoods cover each active open set.
All their closures lie inside the parent. The construction is in ZF. -/
theorem exists_metricBaireCoverSelector {d X A B e ε : V}
    (hd : IsMetricOn d X) (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (he : e ∈ (ω : V) ^ B) (hei : Injective e)
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ f, (∀ n ∈ (ω : V),
      ∀ U ∈ perfectActiveBasis A (Topology.topology (metricTopologicalSpace d X)),
      ∀ k ∈ (ω : V),
        f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ ∈ perfectActiveBasis A (Topology.topology (metricTopologicalSpace d X)) ∧
        closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ) ⊆ U ∧
        HasSmallMetricDiameter d (ε ‘ n)
          (closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ))) ∧
      ∀ n ∈ (ω : V),
      ∀ U ∈ perfectActiveBasis A (Topology.topology (metricTopologicalSpace d X)),
      ∀ x ∈ U ∩ A, ∃ k ∈ (ω : V), x ∈ f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ := by
  let T := metricTopologicalSpace d X
  let H := perfectActiveBasis A (Topology.topology T)
  let R : V → V → Prop := fun p W ↦ IsNonempty (W ∩ A) ∧
    closure T W ⊆ kpair.π₂ p ∧ HasSmallMetricDiameter d (ε ‘ (kpair.π₁ p)) (closure T W)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hTotal : ∀ p ∈ (ω : V) ×ˢ H, ∃ W ∈ B, R p W := by
    intro p hp
    obtain ⟨n, hn, U, hU, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hUopen, x, hx⟩ := mem_perfectActiveBasis.mp hU
    obtain ⟨W, hWB, hxW, hSub, hSmall⟩ :=
      hd.exists_basis_refinement_closure_small hB hUopen (mem_inter_iff.mp hx).1 (hε n hn)
    refine ⟨W, hWB, ?_⟩
    simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using
      (show IsNonempty (W ∩ A) ∧ closure T W ⊆ U ∧ HasSmallMetricDiameter d (ε ‘ n) (closure T W)
        from ⟨⟨x, mem_inter_iff.mpr ⟨hxW, (mem_inter_iff.mp hx).2⟩⟩, hSub, hSmall⟩)
  obtain ⟨f, hf, hGood, hEnum⟩ := exists_countableCoverSelector he hei hR hTotal
  refine ⟨f, ?_, ?_⟩
  · intro n hn U hU k hk
    have hp := kpair_mem_iff.mpr ⟨hn, hU⟩
    have h := hGood _ hp k hk
    have hWB := range_subset_of_mem_function hf _ (value_mem_range hf (kpair_mem_iff.mpr ⟨hp, hk⟩))
    have h' : IsNonempty ((f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ) ∩ A) ∧
        closure T (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ) ⊆ U ∧
        HasSmallMetricDiameter d (ε ‘ n) (closure T (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ)) := by
      simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using h
    exact ⟨mem_perfectActiveBasis.mpr ⟨hB.mem_topology hWB, h'.1⟩, h'.2⟩
  · intro n hn U hU x hx
    obtain ⟨W, hWB, hxW, hSub, hSmall⟩ := hd.exists_basis_refinement_closure_small
      hB (mem_perfectActiveBasis.mp hU).1 (mem_inter_iff.mp hx).1 (hε n hn)
    have hRW : R ⟨n, U⟩ₖ W := by
      simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using
        (show IsNonempty (W ∩ A) ∧ closure T W ⊆ U ∧ HasSmallMetricDiameter d (ε ‘ n) (closure T W)
          from ⟨⟨x, mem_inter_iff.mpr ⟨hxW, (mem_inter_iff.mp hx).2⟩⟩, hSub, hSmall⟩)
    obtain ⟨k, hk, hEq⟩ := hEnum _ (kpair_mem_iff.mpr ⟨hn, hU⟩) W hWB hRW
    exact ⟨k, hk, by simpa only [hEq] using hxW⟩

end LO.FirstOrder.SetTheory
