module

public import Foundation.FirstOrder.SetTheory.OrderedImageWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Every original code has a no-later representative in the retained
subset with exactly the same output. This is a fiberwise condition,
not merely equality of the two ranges. -/
def IsFiberDominatingSubset (R D f E : V) : Prop :=
  E ⊆ D ∧ ∀ c ∈ D, ∀ y, ⟨c,y⟩ₖ ∈ f →
    ∃ u ∈ E, ⟨u,y⟩ₖ ∈ f ∧ (u = c ∨ ⟨u,c⟩ₖ ∈ R)

instance IsFiberDominatingSubset.definable :
    ℒₛₑₜ-relation₄[V] (IsFiberDominatingSubset : V → V → V → V → Prop) := by
  unfold IsFiberDominatingSubset
  definability

/-- Retaining every least representative is forced by the no-later
replacement condition; no well-foundedness or functional graph is needed. -/
theorem IsLeastFiberCode.mem_of_fiberDominatingSubset {R D f E c y : V}
    (hc : IsLeastFiberCode R D f c y) (hR : IsStrictLinearOrderOn R D)
    (hE : IsFiberDominatingSubset R D f E) : c ∈ E := by
  obtain ⟨u,hu,huy,he | huc⟩ := hE.2 c hc.1 y hc.2.1
  · exact he ▸ hu
  · rcases hc.2.2 u (hE.1 u hu) huy with he | hcu
    · exact he ▸ hu
    · exact (hR.asymm hc.1 (hE.1 u hu) hcu huc).elim

/-- Restrict both the code order and the evaluation graph. Exact least
codes are preserved, not just an isomorphic order on the output range. -/
theorem isLeastFiberCode_restrict_iff_of_fiberDominatingSubset {R D f E c y : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E) :
    IsLeastFiberCode (R ∩ (E ×ˢ E)) E (f ↾ E) c y ↔
      IsLeastFiberCode R D f c y := by
  constructor
  · intro hc
    refine ⟨hE.1 c hc.1,(kpair_mem_restrict_iff.mp hc.2.1).1,?_⟩
    intro z hz hzy
    obtain ⟨u,hu,huy,huz⟩ := hE.2 z hz y hzy
    rcases hc.2.2 u hu (kpair_mem_restrict_iff.mpr ⟨huy,hu⟩) with he | hcu
    · rcases huz with huz | huz
      · exact Or.inl (huz.symm.trans he)
      · exact Or.inr (he ▸ huz)
    · have hcu' := (mem_inter_iff.mp hcu).1
      rcases huz with rfl | huz
      · exact Or.inr hcu'
      · exact Or.inr (hR.trans (hE.1 c hc.1) (hE.1 u hu) hz hcu' huz)
  · intro hc
    have hcE := hc.mem_of_fiberDominatingSubset hR hE
    refine ⟨hcE,kpair_mem_restrict_iff.mpr ⟨hc.2.1,hcE⟩,?_⟩
    intro z hz hzy
    rcases hc.2.2 z (hE.1 z hz) (kpair_mem_restrict_iff.mp hzy).1 with he | hcz
    · exact Or.inl he
    · exact Or.inr (mem_inter_iff.mpr ⟨hcz,kpair_mem_iff.mpr ⟨hcE,hz⟩⟩)

/-- Fiberwise replacement also preserves every comparison of outputs. -/
theorem orderedImageLt_restrict_iff_of_fiberDominatingSubset {R D f E x y : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E) :
    orderedImageLt (R ∩ (E ×ˢ E)) E (f ↾ E) x y ↔ orderedImageLt R D f x y := by
  constructor
  · rintro ⟨c,hc,d,hd,hcx,hdy,hcd⟩
    exact ⟨c,hE.1 c hc,d,hE.1 d hd,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mp hcx,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mp hdy,
      (mem_inter_iff.mp hcd).1⟩
  · rintro ⟨c,_hc,d,_hd,hcx,hdy,hcd⟩
    have hc := hcx.mem_of_fiberDominatingSubset hR hE
    have hd := hdy.mem_of_fiberDominatingSubset hR hE
    exact ⟨c,hc,d,hd,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mpr hcx,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mpr hdy,
      mem_inter_iff.mpr ⟨hcd,kpair_mem_iff.mpr ⟨hc,hd⟩⟩⟩

/-- Only the domain support of the raw graph is needed for range equality.
The graph need not be a function. -/
theorem IsFiberDominatingSubset.range_restrict {R D f E : V}
    (hE : IsFiberDominatingSubset R D f E) (hf : domain f ⊆ D) :
    range (f ↾ E) = range f := by
  ext y
  constructor
  · intro hy
    obtain ⟨c,hcy⟩ := mem_range_iff.mp hy
    exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mp hcy).1
  · intro hy
    obtain ⟨c,hcy⟩ := mem_range_iff.mp hy
    obtain ⟨u,hu,huy,_⟩ := hE.2 c (hf c (mem_domain_of_kpair_mem hcy)) y hcy
    exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨huy,hu⟩)

/-- The entire native least-code selector is literally unchanged. -/
theorem leastFiberCodeGraph_restrict_of_fiberDominatingSubset {R D f E : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E)
    (hf : domain f ⊆ D) :
    leastFiberCodeGraph (R ∩ (E ×ˢ E)) E (f ↾ E) = leastFiberCodeGraph R D f := by
  ext p
  constructor
  · intro hp
    have hp' := (mem_sep_iff.mp hp).1
    obtain ⟨y,hy,c,hc,rfl⟩ := mem_prod_iff.mp hp'
    apply kpair_mem_leastFiberCodeGraph.mpr
    have h := kpair_mem_leastFiberCodeGraph.mp hp
    exact ⟨hE.range_restrict hf ▸ h.1,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mp h.2⟩
  · intro hp
    have hp' := (mem_sep_iff.mp hp).1
    obtain ⟨y,hy,c,hc,rfl⟩ := mem_prod_iff.mp hp'
    apply kpair_mem_leastFiberCodeGraph.mpr
    have h := kpair_mem_leastFiberCodeGraph.mp hp
    exact ⟨(hE.range_restrict hf).symm ▸ h.1,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mpr h.2⟩

/-- The ordered image is literally equal after fiberwise no-later
restriction, including when different retained codes have equal outputs. -/
theorem orderedImageOrder_restrict_of_fiberDominatingSubset {R D f E : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E)
    (hf : domain f ⊆ D) :
    orderedImageOrder (R ∩ (E ×ˢ E)) E (f ↾ E) = orderedImageOrder R D f := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (orderedImageOrder_subset_prod _ _ _ p hp)
    rw [kpair_mem_orderedImageOrder] at hp ⊢
    exact ⟨hE.range_restrict hf ▸ hp.1,hE.range_restrict hf ▸ hp.2.1,
      (orderedImageLt_restrict_iff_of_fiberDominatingSubset hR hE).mp hp.2.2⟩
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (orderedImageOrder_subset_prod _ _ _ p hp)
    rw [kpair_mem_orderedImageOrder] at hp ⊢
    exact ⟨(hE.range_restrict hf).symm ▸ hp.1,(hE.range_restrict hf).symm ▸ hp.2.1,
      (orderedImageLt_restrict_iff_of_fiberDominatingSubset hR hE).mpr hp.2.2⟩

end LO.FirstOrder.SetTheory
