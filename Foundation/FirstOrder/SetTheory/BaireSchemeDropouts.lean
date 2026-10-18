module

public import Foundation.FirstOrder.SetTheory.BaireSchemeBranches
public import Foundation.FirstOrder.SetTheory.BaireImagePrefixClosures

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The union of all immediate successors of one finite-prefix node. -/
noncomputable def baireSchemeChildUnion (X G p : V) : V :=
  {x ∈ X; ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_baireSchemeChildUnion {X G p x : V} :
    x ∈ baireSchemeChildUnion X G p ↔
      x ∈ X ∧ ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k) := mem_sep_iff

instance baireSchemeChildUnion.definable : ℒₛₑₜ-function₃[V] baireSchemeChildUnion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U X G p ↦ ∀ x,
      x ∈ U ↔ x ∈ X ∧ ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeChildUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_baireSchemeChildUnion]

/-- Prefix images are covered by the scheme's child union whenever the
scheme contains all the prefix images. Each witness extends by its actual
next digit, so no choice of a child is required here. -/
theorem bairePrefixImage_subset_childUnion {X f G p : V}
    (hf : f ∈ X ^ ((ω : V) ^ (ω : V)))
    (hp : p ∈ (denseSequencePrefixParameters : V))
    (hLower : ∀ q ∈ (denseSequencePrefixParameters : V), bairePrefixImage f q ⊆ G ‘ q) :
    bairePrefixImage f p ⊆ baireSchemeChildUnion X G p := by
  have hc := (mem_denseSequencePrefixParameters_iff.mp hp).2
  have hn : kpair.π₁ p ∈ (ω : V) := by
    obtain ⟨n, hn, c, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
    simpa only [he, kpair.π₁_kpair] using hn
  intro x hx
  obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
  have hbFun := (mem_bairePrefixNeighborhood.mp hb).1
  have hk := range_subset_of_mem_function hbFun _ (value_mem_range hbFun hn)
  have hImageChild : x ∈ bairePrefixImage f (baireSchemeChild p (b ‘ (kpair.π₁ p))) := by
    simp only [bairePrefixImage, baireSchemeChild_fst, baireSchemeChild_snd,
      bairePrefixNeighborhood_append hc hk]
    exact mem_image_iff.mpr ⟨b, mem_bairePrefixChild.mpr ⟨hb, rfl⟩, hbx⟩
  exact mem_sep_iff.mpr ⟨(mem_of_mem_functions hf hbx).2,
    b ‘ (kpair.π₁ p), hk,
    hLower _ (baireSchemeChild_mem hp hk) x hImageChild⟩

/-- Points that disappear from a node before any immediate successor. -/
noncomputable def baireSchemeDropout (X G p : V) : V :=
  (G ‘ p) \ baireSchemeChildUnion X G p

instance baireSchemeDropout.definable : ℒₛₑₜ-function₃[V] baireSchemeDropout := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D X G p ↦ ∀ x,
      x ∈ D ↔ x ∈ G ‘ p ∧ x ∉ baireSchemeChildUnion X G p) := by definability
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeDropout (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, baireSchemeDropout, mem_sdiff_iff]

/-- The union of the dropouts over the countable finite-prefix carrier. -/
noncomputable def baireSchemeDropoutUnion (X G : V) : V :=
  {x ∈ X; ∃ p ∈ (denseSequencePrefixParameters : V), x ∈ baireSchemeDropout X G p}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_baireSchemeDropoutUnion {X G x : V} :
    x ∈ baireSchemeDropoutUnion X G ↔
      x ∈ X ∧ ∃ p ∈ (denseSequencePrefixParameters : V), x ∈ baireSchemeDropout X G p := mem_sep_iff

instance baireSchemeDropoutUnion.definable : ℒₛₑₜ-function₂[V] baireSchemeDropoutUnion := by
  have hd : ℒₛₑₜ-relation₃[V] (fun N X G ↦ ∀ x,
      x ∈ N ↔ x ∈ X ∧ ∃ p ∈ (denseSequencePrefixParameters : V), x ∈ baireSchemeDropout X G p) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeDropoutUnion (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_baireSchemeDropoutUnion]

/-- The child union has its canonical omega-indexed family. No child or
representative witnesses are selected. -/
theorem exists_baireSchemeChild_family {X G p : V}
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    ∃ c ∈ (℘ X) ^ (ω : V),
      (∀ k ∈ (ω : V), c ‘ k = G ‘ (baireSchemeChild p k)) ∧
      ⋃ˢ range c = baireSchemeChildUnion X G p := by
  obtain ⟨c, hc, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) (fun k ↦ G ‘ (baireSchemeChild p k)) (by definability)
    (fun k hk ↦ range_subset_of_mem_function hG _ (value_mem_range hG (baireSchemeChild_mem hp hk)))
  have hValue k hk : c ‘ k = G ‘ (baireSchemeChild p k) :=
    value_eq_of_kpair_mem hc ((hGraph k hk _).mpr rfl)
  refine ⟨c, hc, hValue, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨k, hk, rfl⟩ := function_range_preimage hc hC
    refine mem_baireSchemeChildUnion.mpr
      ⟨mem_power_iff.mp (range_subset_of_mem_function hc _ (value_mem_range hc hk)) x hxC,
        k, hk, ?_⟩
    exact hValue k hk ▸ hxC
  · intro hx
    obtain ⟨_, k, hk, hxChild⟩ := mem_baireSchemeChildUnion.mp hx
    exact mem_sUnion_iff.mpr ⟨c ‘ k, value_mem_range hc hk, (hValue k hk).symm ▸ hxChild⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- All dropouts form a definable family on the finite-prefix carrier. -/
theorem exists_baireSchemeDropout_family {X G : V}
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V)) :
    ∃ D ∈ (℘ X) ^ (denseSequencePrefixParameters : V),
      (∀ p ∈ (denseSequencePrefixParameters : V), D ‘ p = baireSchemeDropout X G p) ∧
      ⋃ˢ range D = baireSchemeDropoutUnion X G := by
  have hSubset p hp : baireSchemeDropout X G p ⊆ X := fun x hx ↦
    mem_power_iff.mp (range_subset_of_mem_function hG _ (value_mem_range hG hp)) x
      (mem_sdiff_iff.mp hx).1
  obtain ⟨D, hD, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (denseSequencePrefixParameters : V) (℘ X) (baireSchemeDropout X G)
    (by definability) (fun p hp ↦ mem_power_iff.mpr (hSubset p hp))
  have hValue p hp : D ‘ p = baireSchemeDropout X G p :=
    value_eq_of_kpair_mem hD ((hGraph p hp _).mpr rfl)
  refine ⟨D, hD, hValue, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨p, hp, rfl⟩ := function_range_preimage hD hC
    have hxDropout : x ∈ baireSchemeDropout X G p := hValue p hp ▸ hxC
    exact mem_baireSchemeDropoutUnion.mpr ⟨hSubset p hp x hxDropout, p, hp, hxDropout⟩
  · intro hx
    obtain ⟨_, p, hp, hxDropout⟩ := mem_baireSchemeDropoutUnion.mp hx
    exact mem_sUnion_iff.mpr ⟨D ‘ p, value_mem_range hD hp, (hValue p hp).symm ▸ hxDropout⟩

/-- Every point of the root outside the Suslin operation drops out at
some finite node. If it never dropped out, least-child recursion would
produce a witnessing branch. No monotonicity or choice is needed. -/
theorem baireScheme_root_sdiff_suslin_subset_dropouts {X G : V}
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V)) :
    (G ‘ (baireSchemeRoot : V)) \ suslinOperation X G ⊆ baireSchemeDropoutUnion X G := by
  classical
  intro x hx
  obtain ⟨hxRoot, hxNotSuslin⟩ := mem_sdiff_iff.mp hx
  have hxX : x ∈ X := mem_power_iff.mp
    (range_subset_of_mem_function hG _ (value_mem_range hG baireSchemeRoot_mem)) x hxRoot
  by_contra hxNotDropout
  have hChild : ∀ p ∈ (denseSequencePrefixParameters : V), x ∈ G ‘ p →
      ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k) := by
    intro p hp hxP
    have hxChildren : x ∈ baireSchemeChildUnion X G p := by
      by_contra hxNotChildren
      exact hxNotDropout (mem_baireSchemeDropoutUnion.mpr
        ⟨hxX, p, hp, mem_sdiff_iff.mpr ⟨hxP, hxNotChildren⟩⟩)
    exact (mem_baireSchemeChildUnion.mp hxChildren).2
  obtain ⟨c, hc, hAlong⟩ := exists_baireScheme_branch hG hxX hxRoot hChild
  exact hxNotSuslin (mem_sep_iff.mpr ⟨hxX, c, hc, hAlong⟩)

end LO.FirstOrder.SetTheory
