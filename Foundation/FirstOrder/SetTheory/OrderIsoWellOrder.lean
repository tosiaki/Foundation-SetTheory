module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Transport a well-order along an order isomorphism. The explicit support
condition is needed because `IsOrderIso` only tests pairs on its carriers. -/
theorem IsOrderIso.wellOrderOn {R X S Y f : V} (hf : IsOrderIso R X S Y f)
    (hR : IsWellOrderOn R X) (hS : S ⊆ Y ×ˢ Y) : IsWellOrderOn S Y := by
  have hi := hf.inv
  have hv (y : V) (hy : y ∈ Y) : (inverse f) ‘ y ∈ X :=
    range_subset_of_mem_function hi.mem_function _ (value_mem_range hi.mem_function hy)
  have hpair (y : V) (hy : y ∈ Y) : ⟨y,(inverse f) ‘ y⟩ₖ ∈ inverse f := by
    obtain ⟨x,_,hyx⟩ := exists_of_mem_function hi.mem_function y hy
    exact (value_eq_of_kpair_mem hi.mem_function hyx).symm ▸ hyx
  have hinj (u v : V) (hu : u ∈ Y) (hv : v ∈ Y)
      (he : (inverse f) ‘ u = (inverse f) ‘ v) : u = v :=
    hi.injective u v _ (hpair u hu) (he.symm ▸ hpair v hv)
  refine ⟨⟨hS,?_,?_,?_⟩,?_⟩
  · intro y hy hh
    exact hR.1.irrefl (hv y hy) ((hi.rel_iff hy hy).mp hh)
  · intro u hu v hv' w hw huv hvw
    exact (hi.rel_iff hu hw).mpr (hR.1.trans (hv u hu) (hv v hv') (hv w hw)
      ((hi.rel_iff hu hv').mp huv) ((hi.rel_iff hv' hw).mp hvw))
  · intro u hu v hv'
    rcases hR.1.trichotomy (hv u hu) (hv v hv') with hr | he | hr
    · exact Or.inl ((hi.rel_iff hu hv').mpr hr)
    · exact Or.inr (Or.inl (hinj u v hu hv' he))
    · exact Or.inr (Or.inr ((hi.rel_iff hv' hu).mpr hr))
  · intro A hA hn
    have hB : ((inverse f) “ A) ⊆ X := image_subset_of_mem_function hi.mem_function
    have hBn : ((inverse f) “ A) ≠ ∅ := by
      obtain ⟨a,ha⟩ := ne_empty_iff_isNonempty.mp hn
      exact ne_empty_iff_isNonempty.mpr ⟨(inverse f) ‘ a,
        mem_image_iff.mpr ⟨a,ha,hpair a (hA _ ha)⟩⟩
    obtain ⟨m,hm,hleast⟩ := hR.2 _ hB hBn
    obtain ⟨y,hy,hym⟩ := mem_image_iff.mp hm
    have he := value_eq_of_kpair_mem hi.mem_function hym
    refine ⟨y,hy,?_⟩
    intro a ha
    have haB : (inverse f) ‘ a ∈ ((inverse f) “ A) :=
      mem_image_iff.mpr ⟨a,ha,hpair a (hA _ ha)⟩
    rcases hleast _ haB with heq | hr
    · exact Or.inl (hinj a y (hA _ ha) (hA _ hy) (heq.trans he.symm))
    · exact Or.inr ((hi.rel_iff (hA _ hy) (hA _ ha)).mpr (he.symm ▸ hr))

end LO.FirstOrder.SetTheory
