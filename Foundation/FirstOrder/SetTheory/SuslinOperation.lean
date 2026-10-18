module

public import Foundation.FirstOrder.SetTheory.BorelBaireImage
public import Foundation.FirstOrder.SetTheory.BairePrefixNeighborhood
public import Foundation.FirstOrder.SetTheory.PrefixBranches

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The Suslin operation: union over branches of the intersection along
their finite prefixes. Prefixes are length-tagged internal functions. -/
noncomputable def suslinOperation (X F : V) : V :=
  {x ∈ X; ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), x ∈ F ‘ ⟨n, c ↾ n⟩ₖ}

def IsClosedSuslinScheme (T F : V) : Prop :=
  F ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) ∧
    ∀ p ∈ (denseSequencePrefixParameters : V), IsClosed T (F ‘ p)

/-- Keep the witnessing branch instead of projecting it away. -/
noncomputable def suslinWitnessSet (X F : V) : V :=
  {p ∈ X ×ˢ ((ω : V) ^ (ω : V));
    ∀ n ∈ (ω : V), kpair.π₁ p ∈ F ‘ ⟨n, (kpair.π₂ p) ↾ n⟩ₖ}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem pair_mem_suslinWitnessSet {X F x c : V} :
    ⟨x, c⟩ₖ ∈ suslinWitnessSet X F ↔ x ∈ X ∧ c ∈ (ω : V) ^ (ω : V) ∧
      ∀ n ∈ (ω : V), x ∈ F ‘ ⟨n, c ↾ n⟩ₖ := by
  simp only [suslinWitnessSet, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem baire_restrict_eq_of_prefix {b c n : V}
    (hb : b ∈ (ω : V) ^ (ω : V)) (hc : c ∈ (ω : V) ^ (ω : V))
    (hn : n ∈ (ω : V)) (hEq : ∀ i ∈ n, b ‘ i = c ‘ i) : b ↾ n = c ↾ n := by
  have hnω := IsOrdinal.ω.transitive _ hn
  apply function_ext (restrict_mem_function_of_subset hb hnω) (restrict_mem_function_of_subset hc hnω)
  intro i hi y hy hiy
  have hiyb : ⟨i, y⟩ₖ ∈ b := (kpair_mem_restrict_iff.mp hiy).1
  have hcy : c ‘ i = y := (hEq i hi).symm.trans (value_eq_of_kpair_mem hb hiyb)
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function hc i (hnω i hi)
  have hzy : z = y := (value_eq_of_kpair_mem hc hiz).symm.trans hcy
  subst z
  exact kpair_mem_restrict_iff.mpr ⟨hiz, hi⟩

theorem IsClosedSuslinScheme.witness_isClosed {T F : V}
    (hF : IsClosedSuslinScheme T F) (hT : IsTopologicalSpace T) :
    IsClosed (binaryProductSpace T (baireSpace : V)) (suslinWitnessSet (Topology.space T) F) := by
  refine ⟨by simpa only [space_binaryProductSpace, baireSpace_carrier_eq] using
    (sep_subset : suslinWitnessSet (Topology.space T) F ⊆ _), ?_⟩
  apply mem_binaryProductSpace_of_local_rectangles hT baireSpace_isTopologicalSpace
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
  · intro x hx c hc hxc
    have hcFun : c ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
    have hnot : ¬ ∀ n ∈ (ω : V), x ∈ F ‘ ⟨n, c ↾ n⟩ₖ :=
      fun h ↦ (mem_sdiff_iff.mp hxc).2 (pair_mem_suslinWitnessSet.mpr ⟨hx, hcFun, h⟩)
    obtain ⟨n, hn⟩ := not_forall.mp hnot
    obtain ⟨hn, hbad⟩ := Classical.not_imp.mp hn
    have hPrefix : ⟨n, c ↾ n⟩ₖ ∈ (denseSequencePrefixParameters : V) :=
      kpair_mem_denseSequencePrefixParameters_iff.mpr
        ⟨hn, restrict_mem_function_of_subset hcFun (IsOrdinal.ω.transitive _ hn)⟩
    have hClosed := hF.2 _ hPrefix
    refine ⟨Topology.space T \ F ‘ ⟨n, c ↾ n⟩ₖ, hClosed.2,
      bairePrefixNeighborhood c n, bairePrefixNeighborhood_open hcFun hn,
      mem_sdiff_iff.mpr ⟨hx, hbad⟩,
      mem_bairePrefixNeighborhood.mpr ⟨hcFun, fun _ _ ↦ rfl⟩, ?_⟩
    intro p hp
    obtain ⟨y, hy, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hyT, hyBad⟩ := mem_sdiff_iff.mp hy
    obtain ⟨hbFun, hbPrefix⟩ := mem_bairePrefixNeighborhood.mp hb
    refine mem_sdiff_iff.mpr ⟨?_, ?_⟩
    · rw [space_binaryProductSpace, baireSpace_carrier_eq]
      exact kpair_mem_iff.mpr ⟨hyT, hbFun⟩
    · intro hD
      have h := (pair_mem_suslinWitnessSet.mp hD).2.2 n hn
      rw [baire_restrict_eq_of_prefix hbFun hcFun hn hbPrefix] at h
      exact hyBad h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem firstProjection_suslinWitnessSet (X F : V) :
    firstProjection (suslinWitnessSet X F) X ((ω : V) ^ (ω : V)) = suslinOperation X F := by
  ext x
  simp only [mem_firstProjection, pair_mem_suslinWitnessSet, suslinOperation, mem_sep_iff]
  tauto

theorem IsClosedSuslinScheme.isClosedBaireProjection {T F : V}
    (hF : IsClosedSuslinScheme T F) (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T (suslinOperation (Topology.space T) F) := by
  refine ⟨suslinWitnessSet (Topology.space T) F, hF.witness_isClosed hT, ?_⟩
  rw [baireSpace_carrier_eq]
  exact firstProjection_suslinWitnessSet _ _

/-- This direction of the Suslin characterization is in ZF. -/
theorem IsPolishMetricOn.suslinOperation_exists_continuous_baireMap {d X F : V}
    (hd : IsPolishMetricOn d X) (hF : IsClosedSuslinScheme (metricTopologicalSpace d X) F)
    (hNe : IsNonempty (suslinOperation X F)) :
    ∃ g, IsContinuousMap g (baireSpace : V) (metricTopologicalSpace d X) ∧
      range g = suslinOperation X F := by
  apply hd.closedProjection_exists_continuous_baireMap
  · simpa only [space_metricTopologicalSpace] using
      hF.isClosedBaireProjection (metricTopologicalSpace_isTopologicalSpace hd.isMetricOn)
  · exact hNe

end LO.FirstOrder.SetTheory
