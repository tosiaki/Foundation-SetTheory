module

public import Foundation.FirstOrder.SetTheory.RationalLevelRecursion
public import Foundation.FirstOrder.SetTheory.TreeHeights
public import Foundation.FirstOrder.SetTheory.OrderIsoWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem domain_subset_of_relation_subset {f g : V} (h : f ⊆ g) : domain f ⊆ domain g := by
  intro i hi
  obtain ⟨q, hq⟩ := mem_domain_iff.mp hi
  exact mem_domain_of_kpair_mem (h _ hq)

theorem IsIncreasingRationalSequence.eq_restrict_of_subset {f g α β : V}
    (hf : IsIncreasingRationalSequence f α) (hg : IsIncreasingRationalSequence g β)
    (hfg : f ⊆ g) : f = g ↾ α := by
  have hab : α ⊆ β := by
    simpa only [domain_eq_of_mem_function hf.2.1, domain_eq_of_mem_function hg.2.1]
      using domain_subset_of_relation_subset hfg
  apply function_eq_of_subset hf.2.1 (restrict_mem_function_of_subset hg.2.1 hab)
  intro p hp
  obtain ⟨i, hi, q, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf.2.1 p hp)
  exact kpair_mem_restrict_iff.mpr ⟨hfg _ hp, hi⟩

theorem IsIncreasingRationalSequence.restrict_domain {f α β : V}
    (hf : IsIncreasingRationalSequence f α) (hβ : β ⊆ α) : domain (f ↾ β) = β :=
  domain_eq_of_mem_function (restrict_mem_function_of_subset hf.2.1 hβ)

theorem IsRationalLevelSystem.predecessor_iff {F θ f g : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) :
    g ∈ treePredecessors (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) f ↔
      ∃ β ∈ domain f, g = f ↾ β := by
  have hn := (h.union_node hf).1
  constructor
  · intro hg
    obtain ⟨hgT, hgf, hne⟩ := mem_treePredecessors.mp hg
    have hgn := (h.union_node hgT).1
    have hsub := (mem_inclusionOrder.mp hgf).2.2
    have hd := domain_subset_of_relation_subset hsub
    letI := hn.1
    letI := hgn.1
    have hm : domain g ∈ domain f := by
      rcases IsOrdinal.subset_iff.mp hd with he | hm
      · exact (hne (function_eq_of_subset (he ▸ hgn.2.1) hn.2.1 hsub)).elim
      · exact hm
    exact ⟨domain g, hm, hgn.eq_restrict_of_subset hn hsub⟩
  · rintro ⟨β, hβ, rfl⟩
    have hr := h.union_restrict hf hβ
    refine mem_treePredecessors.mpr ⟨hr, mem_inclusionOrder.mpr ⟨hr, hf, restrict_subset _ _⟩, ?_⟩
    intro he
    have hd := congrArg domain he
    rw [hn.restrict_domain (hn.1.transitive _ hβ)] at hd
    exact mem_irrefl (domain f) (hd ▸ hβ)

/-- Restrictions enumerate the strict predecessors in their exact ordinal order. -/
theorem IsRationalLevelSystem.predecessor_orderIso {F θ f : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) :
    ∃ e, IsOrderIso (IsOrdinal.memRelOn (domain f)) (domain f)
      (treePredecessorOrder (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) f)
      (treePredecessors (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) f) e := by
  let T := ⋃ˢ range F
  let P := treePredecessors (inclusionOrder T) T f
  have hn := (h.union_node hf).1
  have hm β (hβ : β ∈ domain f) : (f ↾ β) ∈ P :=
    h.predecessor_iff hf |>.mpr ⟨β, hβ, rfl⟩
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction (domain f) P
    (fun β ↦ f ↾ β) (by definability) hm
  have hv β (hβ : β ∈ domain f) : e ‘ β = f ↾ β :=
    value_eq_of_kpair_mem he ((heg β hβ _).mpr rfl)
  have hrd β (hβ : β ∈ domain f) : domain (f ↾ β) = β :=
    hn.restrict_domain (hn.1.transitive _ hβ)
  have hi : Injective e := by
    intro β γ g hβg hγg
    have hβ := (mem_of_mem_functions he hβg).1
    have hγ := (mem_of_mem_functions he hγg).1
    have hb := (heg β hβ g).mp hβg
    have hc := (heg γ hγ g).mp hγg
    have hh := congrArg domain (hb.symm.trans hc)
    simpa only [hrd β hβ, hrd γ hγ] using hh
  have hr : range e = P := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro g hg
    obtain ⟨β, hβ, hgf⟩ := (h.predecessor_iff hf).mp hg
    exact mem_range_of_kpair_mem ((heg β hβ g).mpr hgf)
  refine ⟨e, he, hi, hr, ?_⟩
  intro β hβ γ hγ
  rw [hv β hβ, hv γ hγ, IsOrdinal.kpair_mem_memRelOn_iff, kpair_mem_treePredecessorOrder]
  constructor
  · rintro ⟨_, _, hβγ⟩
    have hsub : (f ↾ β) ⊆ f ↾ γ := by
      intro p hp
      obtain ⟨i, hii, q, _, rfl⟩ := mem_prod_iff.mp
        (subset_prod_of_mem_function (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hβ)) p hp)
      exact kpair_mem_restrict_iff.mpr ⟨(kpair_mem_restrict_iff.mp hp).1,
        (hn.1.of_mem hγ).transitive _ hβγ _ hii⟩
    refine ⟨hm β hβ, hm γ hγ, mem_inclusionOrder.mpr
      ⟨h.union_restrict hf hβ, h.union_restrict hf hγ, hsub⟩, ?_⟩
    intro heq
    have hh := congrArg domain heq
    rw [hrd β hβ, hrd γ hγ] at hh
    exact mem_irrefl γ (hh ▸ hβγ)
  · rintro ⟨_, _, hrel, hne⟩
    have hsub := domain_subset_of_relation_subset (mem_inclusionOrder.mp hrel).2.2
    rw [hrd β hβ, hrd γ hγ] at hsub
    letI := hn.1.of_mem hβ
    letI := hn.1.of_mem hγ
    refine ⟨hβ, hγ, ?_⟩
    rcases IsOrdinal.subset_iff.mp hsub with heq | hlt
    · exact (hne (heq ▸ rfl)).elim
    · exact hlt

theorem IsRationalLevelSystem.isSetTree {F θ : V} (h : IsRationalLevelSystem F θ) :
    IsSetTree (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) := by
  refine ⟨inclusionOrder_isPartialOrderOn _, ?_⟩
  intro f hf
  obtain ⟨e, he⟩ := h.predecessor_orderIso hf
  letI := (h.union_node hf).1.1
  exact he.wellOrderOn (IsOrdinal.wellOrderOn_memRelOn_subset (subset_refl _))
    (fun p hp ↦ (mem_inter_iff.mp hp).2)

theorem IsRationalLevelSystem.nodeHeight_eq {F θ f : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) :
    treeNodeHeight (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) f = domain f := by
  obtain ⟨e, he⟩ := h.predecessor_orderIso hf
  have hw := h.isSetTree.2 f hf
  have hh := (Ordinal.wellOrderTypeVal_eq_iff_isOrderIso hw).mpr
    ⟨(h.union_node hf).1.1, e, he⟩
  simpa only [treeNodeHeight, Ordinal.wellOrderTypeValTotal_of_wellOrderOn hw] using hh.symm

end LO.FirstOrder.SetTheory
