module

public import Foundation.FirstOrder.SetTheory.BaireNeighborhoodScheme
public import Foundation.FirstOrder.SetTheory.BairePrefixNeighborhood
public import Foundation.FirstOrder.SetTheory.BorelContinuousPreimage

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Completeness and shrinking closures give a unique point for each Baire
branch, even when the target is merely a closed subset of the ambient space. -/
theorem existsUnique_baireSchemePoint {d X A H f U ε D g c : V}
    (hd : IsCompleteMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hU : U ∈ H) (hc : c ∈ (ω : V) ^ (ω : V))
    (hH : ∀ W ∈ H, W ⊆ X ∧ IsNonempty (W ∩ A))
    (hD : D ⊆ X) (hg : g ∈ D ^ H) (hSelect : ∀ W ∈ H, g ‘ W ∈ W)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V),
      f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H ∧
      closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ) ⊆ W ∧
      HasSmallMetricDiameter d (ε ‘ n)
        (closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ)))
    (hScale : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ) :
    ∃! x : V, x ∈ A ∧ ∀ n ∈ (ω : V),
      x ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n) := by
  have hMem := fun n hn W hW k hk ↦ (hf n hn W hW k hk).1
  obtain ⟨b, hb, hVal⟩ := exists_baireSchemeBranch hU hc hMem
  obtain ⟨s, hs, hPoint⟩ := exists_points_in_neighborhoodSequence
    (T := metricTopologicalSpace d X)
    (by simpa only [space_metricTopologicalSpace] using hD) hg hSelect hb
  have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ H := fun n hn ↦
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hControl : ∀ n ∈ (ω : V),
      closure (metricTopologicalSpace d X) (b ‘ (succ n)) ⊆ b ‘ n ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (b ‘ (succ n))) := by
    intro n hn
    have h := (hf n hn _ (hbMem n hn) _
      (range_subset_of_mem_function hc _ (value_mem_range hc hn))).2
    rw [hVal (succ n) (ω_succ_closed hn), baireSchemeNode_succ f U c hn, ← hVal n hn]
    exact h
  have hT := metricTopologicalSpace_isTopologicalSpace hd.isMetricOn
  have hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n := by
    intro n hn x hx
    apply (hControl n hn).1
    apply hT.subset_closure
    exact mem_inter_iff.mpr ⟨hx, by simpa only [space_metricTopologicalSpace] using
      (hH _ (hbMem _ (ω_succ_closed hn))).1 x hx⟩
  have hSmall : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n)) := by
    intro δ hδ
    obtain ⟨n, hn, hlt⟩ := hScale δ hδ
    exact ⟨succ n, ω_succ_closed hn, fun x hx y hy ↦
      realLT_trans ((hControl n hn).2 x hx y hy) hlt⟩
  obtain ⟨x, hx, hUnique⟩ := existsUnique_point_in_nested_closures hd hA hs hPoint hStep
    (fun n hn ↦ (hH _ (hbMem n hn)).2) hSmall
  refine ⟨x, ⟨hx.1, fun n hn ↦ by simpa only [hVal n hn] using hx.2 n hn⟩, ?_⟩
  intro y hy
  apply hUnique y
  exact ⟨hy.1, fun n hn ↦ by simpa only [hVal n hn] using hy.2 n hn⟩

/-- A uniformly shrinking scheme makes its branch-limit function continuous.
This is a purely metric statement and uses no choice axiom. -/
theorem baireScheme_limitMap_continuous {d X f U F : V}
    (hd : IsMetricOn d X) (hF : F ∈ X ^ ((ω : V) ^ (ω : V)))
    (hPoints : ∀ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
      F ‘ c ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n))
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V),
      ∀ c ∈ (ω : V) ^ (ω : V), HasSmallMetricDiameter d δ
        (closure (metricTopologicalSpace d X) (baireSchemeNode f U c n))) :
    IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) := by
  refine ⟨by simpa only [space_metricTopologicalSpace, baireSpace_carrier_eq] using hF, ?_⟩
  intro O hO
  apply baireSpace_isTopologicalSpace.basisTopology_subset
    (B := Topology.topology (baireSpace : V)) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun c hc ↦ (mem_filterPreimage.mp hc).1, ?_⟩
  intro c hc
  obtain ⟨hcS, hcO⟩ := mem_filterPreimage.mp hc
  have hcFun : c ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
  have hcx := range_subset_of_mem_function hF _ (value_mem_range hF hcFun)
  have hO' : O ∈ basisTopology (metricBasis d X) X := by
    simpa only [topology_metricTopologicalSpace, metricTopology] using hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO'
  obtain ⟨B, hB, hcB, hBO⟩ := hLocal _ hcO
  obtain ⟨_, a, ha, R, hR, rfl⟩ := mem_metricBasis_iff.mp hB
  obtain ⟨_, hac⟩ := mem_metricBall_iff.mp hcB
  let δ := realAdd R (realNeg (d ‘ ⟨a, F ‘ c⟩ₖ))
  have hδ : realLT realZero δ :=
    (realLT_iff_realZero_LT_add_neg (hd.value_mem_reals ha hcx) hR.2.1).1 hac
  obtain ⟨n, hn, hDiam⟩ := hSmall δ hδ
  refine ⟨bairePrefixNeighborhood c n, bairePrefixNeighborhood_open hcFun hn,
    mem_bairePrefixNeighborhood.mpr ⟨hcFun, fun _ _ ↦ rfl⟩, ?_⟩
  intro b hb
  obtain ⟨hbFun, hPrefix⟩ := mem_bairePrefixNeighborhood.mp hb
  have hbx := range_subset_of_mem_function hF _ (value_mem_range hF hbFun)
  refine mem_filterPreimage.mpr ⟨by simpa only [baireSpace_carrier_eq] using hbFun, ?_⟩
  apply hBO
  apply hd.metricBall_subset_of_radius_le_sub ha hcx hac (realLE_refl hδ.2.1)
  apply mem_metricBall_iff.mpr
  refine ⟨hbx, (hDiam c hcFun) _ (hPoints c hcFun n hn) _ ?_⟩
  rw [← baireSchemeNode_eq_of_prefix f U hn hPrefix]
  exact hPoints b hbFun n hn

/-- Unique Replacement assembles all branch limits into a single continuous
function. No choice is used to select the limits. -/
theorem exists_baireSchemeLimitMap {d X A H f U ε D g : V}
    (hd : IsCompleteMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hU : U ∈ H) (hH : ∀ W ∈ H, W ⊆ X ∧ IsNonempty (W ∩ A))
    (hD : D ⊆ X) (hg : g ∈ D ^ H) (hSelect : ∀ W ∈ H, g ‘ W ∈ W)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V),
      f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H ∧
      closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ) ⊆ W ∧
      HasSmallMetricDiameter d (ε ‘ n)
        (closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ)))
    (hScale : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧
      (∀ c ∈ (ω : V) ^ (ω : V), F ‘ c ∈ A) ∧
      ∀ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
        F ‘ c ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n) := by
  let R : V → V → Prop := fun c x ↦ x ∈ A ∧ ∀ n ∈ (ω : V),
    x ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n)
  have hR : ℒₛₑₜ-relation[V] R := by
    letI := baireSchemeNode_definable (V := V) f U
    letI : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
    change ℒₛₑₜ-relation[V] (fun c x ↦ x ∈ A ∧ ∀ n ∈ (ω : V),
      x ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n))
    apply Language.Definable.and
    · definability
    · apply Language.Definable.all
      apply Language.Definable.imp
      · definability
      · apply Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
        · definability
        · exact Language.DefinableFunction₂.comp (F := closure) (by definability)
            (Language.DefinableFunction₂.comp (F := baireSchemeNode f U)
              (by definability) (by definability))
  have hUnique : ∀ c ∈ (ω : V) ^ (ω : V), ∃! x, R c x :=
    fun c hc ↦ existsUnique_baireSchemePoint hd hA hU hc hH hD hg hSelect hf hScale
  obtain ⟨F, hFunc, hDom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation
    ((ω : V) ^ (ω : V)) R hR hUnique
  have hFun : F ∈ X ^ ((ω : V) ^ (ω : V)) := by
    letI := hFunc
    apply mem_function.intro
    · intro p hp
      obtain ⟨c, hc, x, _, rfl⟩ := mem_prod_iff.mp
        (subset_prod_of_mem_function (IsFunction.mem_function F) p hp)
      have hcN : c ∈ (ω : V) ^ (ω : V) := by rwa [hDom] at hc
      have hxA := ((hGraph c hcN x).mp hp).1
      exact kpair_mem_iff.mpr ⟨hcN, by simpa only [space_metricTopologicalSpace] using hA.1 x hxA⟩
    · intro c hc
      obtain ⟨x, hx, huniq⟩ := hUnique c hc
      exact ⟨x, (hGraph c hc x).mpr hx, fun y hy ↦ huniq y ((hGraph c hc y).mp hy)⟩
  have hValues : ∀ c ∈ (ω : V) ^ (ω : V), R c (F ‘ c) := by
    intro c hc
    obtain ⟨x, _, hcx⟩ := exists_of_mem_function hFun c hc
    rw [value_eq_of_kpair_mem hFun hcx]
    exact (hGraph c hc x).mp hcx
  refine ⟨F, baireScheme_limitMap_continuous hd.isMetricOn hFun
    (fun c hc ↦ (hValues c hc).2) ?_,
    fun c hc ↦ (hValues c hc).1, fun c hc ↦ (hValues c hc).2⟩
  intro δ hδ
  obtain ⟨n, hn, hlt⟩ := hScale δ hδ
  refine ⟨succ n, ω_succ_closed hn, fun c hc ↦ ?_⟩
  have hNode := baireSchemeNode_mem hU hc
    (fun n hn W hW k hk ↦ (hf n hn W hW k hk).1) hn
  have h := (hf n hn _ hNode _
    (range_subset_of_mem_function hc _ (value_mem_range hc hn))).2.2
  rw [baireSchemeNode_succ f U c hn]
  exact fun x hx y hy ↦ realLT_trans (h x hx y hy) hlt

end LO.FirstOrder.SetTheory
