module

public import Foundation.FirstOrder.SetTheory.RationalTreePredecessors

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A family of ordinal-domain functions closed under proper initial restrictions. -/
def IsPrefixClosedFunctionFamily (T C : V) : Prop :=
  ∀ f ∈ T, IsOrdinal (domain f) ∧ f ∈ C ^ domain f ∧ ∀ α ∈ domain f, f ↾ α ∈ T

instance IsPrefixClosedFunctionFamily.definable : ℒₛₑₜ-relation[V] IsPrefixClosedFunctionFamily := by
  unfold IsPrefixClosedFunctionFamily
  definability

theorem IsPrefixClosedFunctionFamily.predecessor_iff {T C f g : V}
    (h : IsPrefixClosedFunctionFamily T C) (hf : f ∈ T) :
    g ∈ treePredecessors (inclusionOrder T) T f ↔ ∃ α ∈ domain f, g = f ↾ α := by
  have hn := h f hf
  constructor
  · intro hg
    obtain ⟨hg, hr, hne⟩ := mem_treePredecessors.mp hg
    have hgn := h g hg
    have hs := (mem_inclusionOrder.mp hr).2.2
    have hd := domain_subset_of_relation_subset hs
    letI := hn.1
    letI := hgn.1
    have hlt : domain g ∈ domain f := by
      rcases IsOrdinal.subset_iff.mp hd with he | hm
      · exact (hne (function_eq_of_subset (he ▸ hgn.2.1) hn.2.1 hs)).elim
      · exact hm
    refine ⟨domain g, hlt, ?_⟩
    apply function_eq_of_subset hgn.2.1 (restrict_mem_function_of_subset hn.2.1 hd)
    intro p hp
    obtain ⟨i, hi, a, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hgn.2.1 p hp)
    exact kpair_mem_restrict_iff.mpr ⟨hs _ hp, hi⟩
  · rintro ⟨α, hα, rfl⟩
    have hm := hn.2.2 α hα
    refine mem_treePredecessors.mpr ⟨hm, mem_inclusionOrder.mpr ⟨hm, hf, restrict_subset _ _⟩, ?_⟩
    intro he
    have hd := congrArg domain he
    rw [domain_eq_of_mem_function (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hα))] at hd
    exact mem_irrefl _ (hd ▸ hα)

theorem IsPrefixClosedFunctionFamily.predecessor_orderIso {T C f : V}
    (h : IsPrefixClosedFunctionFamily T C) (hf : f ∈ T) :
    ∃ e, IsOrderIso (IsOrdinal.memRelOn (domain f)) (domain f)
      (treePredecessorOrder (inclusionOrder T) T f) (treePredecessors (inclusionOrder T) T f) e := by
  let P := treePredecessors (inclusionOrder T) T f
  have hn := h f hf
  have hm α (hα : α ∈ domain f) : f ↾ α ∈ P := (h.predecessor_iff hf).mpr ⟨α, hα, rfl⟩
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction (domain f) P
    (fun α ↦ f ↾ α) (by definability) hm
  have hv α (hα : α ∈ domain f) : e ‘ α = f ↾ α :=
    value_eq_of_kpair_mem he ((heg α hα _).mpr rfl)
  have hd α (hα : α ∈ domain f) : domain (f ↾ α) = α :=
    domain_eq_of_mem_function (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hα))
  have hi : Injective e := by
    intro α β g hag hbg
    have ha := (mem_of_mem_functions he hag).1
    have hb := (mem_of_mem_functions he hbg).1
    have hh := congrArg domain (((heg α ha g).mp hag).symm.trans ((heg β hb g).mp hbg))
    simpa only [hd α ha, hd β hb] using hh
  have hr : range e = P := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro g hg
    obtain ⟨α, hα, hh⟩ := (h.predecessor_iff hf).mp hg
    exact mem_range_of_kpair_mem ((heg α hα g).mpr hh)
  refine ⟨e, he, hi, hr, ?_⟩
  intro α hα β hβ
  rw [hv α hα, hv β hβ, IsOrdinal.kpair_mem_memRelOn_iff, kpair_mem_treePredecessorOrder]
  constructor
  · rintro ⟨_, _, hab⟩
    have hs : (f ↾ α) ⊆ f ↾ β := by
      intro p hp
      obtain ⟨i, hi, a, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function
        (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hα)) p hp)
      exact kpair_mem_restrict_iff.mpr ⟨(kpair_mem_restrict_iff.mp hp).1,
        (hn.1.of_mem hβ).transitive _ hab _ hi⟩
    refine ⟨hm α hα, hm β hβ, mem_inclusionOrder.mpr ⟨hn.2.2 α hα, hn.2.2 β hβ, hs⟩, ?_⟩
    intro hh
    have heq := congrArg domain hh
    rw [hd α hα, hd β hβ] at heq
    exact mem_irrefl β (heq ▸ hab)
  · rintro ⟨_, _, hr, hn⟩
    have hs := domain_subset_of_relation_subset (mem_inclusionOrder.mp hr).2.2
    rw [hd α hα, hd β hβ] at hs
    letI := (h f hf).1.of_mem hα
    letI := (h f hf).1.of_mem hβ
    refine ⟨hα, hβ, ?_⟩
    rcases IsOrdinal.subset_iff.mp hs with hh | hh
    · exact (hn (hh ▸ rfl)).elim
    · exact hh

theorem IsPrefixClosedFunctionFamily.isSetTree {T C : V} (h : IsPrefixClosedFunctionFamily T C) :
    IsSetTree (inclusionOrder T) T := by
  refine ⟨inclusionOrder_isPartialOrderOn T, ?_⟩
  intro f hf
  obtain ⟨e, he⟩ := h.predecessor_orderIso hf
  letI := (h f hf).1
  exact he.wellOrderOn (IsOrdinal.wellOrderOn_memRelOn_subset (subset_refl _))
    (fun _ hp ↦ (mem_inter_iff.mp hp).2)

theorem IsPrefixClosedFunctionFamily.nodeHeight_eq {T C f : V}
    (h : IsPrefixClosedFunctionFamily T C) (hf : f ∈ T) :
    treeNodeHeight (inclusionOrder T) T f = domain f := by
  obtain ⟨e, he⟩ := h.predecessor_orderIso hf
  have hw := h.isSetTree.2 f hf
  have hh := (Ordinal.wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨(h f hf).1, e, he⟩
  simpa only [treeNodeHeight, Ordinal.wellOrderTypeValTotal_of_wellOrderOn hw] using hh.symm

end LO.FirstOrder.SetTheory
