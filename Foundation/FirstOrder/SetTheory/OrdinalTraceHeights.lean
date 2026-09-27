module

public import Foundation.FirstOrder.SetTheory.KurepaTraceBounds
public import Foundation.FirstOrder.SetTheory.OrderIsoWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem ordinalTrace_predecessor_iff {F θ α a p : V} (hθ : IsOrdinal θ)
    (hα : α ∈ θ) (ha : a ∈ ordinalTraces F α) :
    p ∈ treePredecessors (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α,a⟩ₖ ↔
      ∃ β ∈ α, p = ⟨β,a ∩ β⟩ₖ := by
  letI := hθ.of_mem hα
  constructor
  · intro hp
    obtain ⟨hpT, hr, hn⟩ := mem_treePredecessors.mp hp
    obtain ⟨β, hβ, b, hb, rfl⟩ := ordinalTraceNode_components hpT
    have hh := (kpair_mem_ordinalTraceOrder.mp hr).2.2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hh
    letI := hθ.of_mem hβ
    have hlt : β ∈ α := by
      rcases IsOrdinal.subset_iff.mp hh.1 with he | hlt
      · exact (hn (ordinalTraceOrder_eq_of_same_height hr (by simpa using he))).elim
      · exact hlt
    exact ⟨β, hlt, by rw [hh.2]⟩
  · rintro ⟨β, hβ, rfl⟩
    have hbθ := hθ.transitive _ hα _ hβ
    have hab : β ⊆ α := (hθ.of_mem hα).transitive _ hβ
    have hb : a ∩ β ∈ ordinalTraces F β := by
      obtain ⟨A, hA, rfl⟩ := mem_ordinalTraces.mp ha
      exact mem_ordinalTraces.mpr ⟨A, hA, trace_inter_restrict hab⟩
    have hp := (kpair_mem_ordinalTraceNodes hθ).mpr ⟨hbθ, hb⟩
    have hq := (kpair_mem_ordinalTraceNodes hθ).mpr ⟨hα, ha⟩
    refine mem_treePredecessors.mpr ⟨hp, ?_, ?_⟩
    · apply kpair_mem_ordinalTraceOrder.mpr
      exact ⟨hp, hq, by simpa only [kpair.π₁_kpair] using hab, by simp⟩
    · intro he
      have ht := congrArg kpair.π₁ he
      simp only [kpair.π₁_kpair] at ht
      exact mem_irrefl α (ht ▸ hβ)

theorem ordinalTrace_predecessor_orderIso {F θ α a : V} (hθ : IsOrdinal θ)
    (hα : α ∈ θ) (ha : a ∈ ordinalTraces F α) :
    ∃ e, IsOrderIso (IsOrdinal.memRelOn α) α
      (treePredecessorOrder (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α,a⟩ₖ)
      (treePredecessors (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α,a⟩ₖ) e := by
  let P := treePredecessors (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α,a⟩ₖ
  letI := hθ.of_mem hα
  have hm β (hβ : β ∈ α) : ⟨β,a ∩ β⟩ₖ ∈ P :=
    (ordinalTrace_predecessor_iff hθ hα ha).mpr ⟨β, hβ, rfl⟩
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction α P
    (fun β ↦ ⟨β,a ∩ β⟩ₖ) (by definability) hm
  have hv β (hβ : β ∈ α) : e ‘ β = ⟨β,a ∩ β⟩ₖ :=
    value_eq_of_kpair_mem he ((heg β hβ _).mpr rfl)
  have hi : Injective e := by
    intro β γ p hβp hγp
    have hb := (heg β (mem_of_mem_functions he hβp).1 p).mp hβp
    have hc := (heg γ (mem_of_mem_functions he hγp).1 p).mp hγp
    have hh := congrArg kpair.π₁ (hb.symm.trans hc)
    simpa only [kpair.π₁_kpair] using hh
  have hr : range e = P := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨β, hβ, hh⟩ := (ordinalTrace_predecessor_iff hθ hα ha).mp hp
    exact mem_range_of_kpair_mem ((heg β hβ p).mpr hh)
  refine ⟨e, he, hi, hr, ?_⟩
  intro β hβ γ hγ
  rw [hv β hβ, hv γ hγ, IsOrdinal.kpair_mem_memRelOn_iff, kpair_mem_treePredecessorOrder]
  letI := (hθ.of_mem hα).of_mem hβ
  letI := (hθ.of_mem hα).of_mem hγ
  constructor
  · rintro ⟨_, _, hlt⟩
    have hs : β ⊆ γ := ((hθ.of_mem hα).of_mem hγ).transitive _ hlt
    refine ⟨hm β hβ, hm γ hγ, ?_, ?_⟩
    · apply kpair_mem_ordinalTraceOrder.mpr
      refine ⟨(mem_treePredecessors.mp (hm β hβ)).1,
        (mem_treePredecessors.mp (hm γ hγ)).1, ?_⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro hs (trace_inter_restrict (A := a) hs).symm
    · intro hh
      have ht := congrArg kpair.π₁ hh
      simp only [kpair.π₁_kpair] at ht
      exact mem_irrefl γ (ht ▸ hlt)
  · rintro ⟨_, _, hrel, hne⟩
    have hs := (kpair_mem_ordinalTraceOrder.mp hrel).2.2.1
    simp only [kpair.π₁_kpair] at hs
    refine ⟨hβ, hγ, ?_⟩
    rcases IsOrdinal.subset_iff.mp hs with heq | hlt
    · exact (hne (heq ▸ rfl)).elim
    · exact hlt

theorem ordinalTrace_isSetTree {F θ : V} (hθ : IsOrdinal θ) :
    IsSetTree (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) := by
  refine ⟨ordinalTraceOrder_isPartialOrderOn F θ, ?_⟩
  intro p hp
  obtain ⟨α, hα, a, ha, rfl⟩ := ordinalTraceNode_components hp
  obtain ⟨e, he⟩ := ordinalTrace_predecessor_orderIso hθ hα ha
  letI := hθ.of_mem hα
  exact he.wellOrderOn (IsOrdinal.wellOrderOn_memRelOn_subset (subset_refl _))
    (fun p hp ↦ (mem_inter_iff.mp hp).2)

theorem ordinalTrace_nodeHeight {F θ p : V} (hθ : IsOrdinal θ)
    (hp : p ∈ ordinalTraceNodes F θ) :
    treeNodeHeight (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) p = kpair.π₁ p := by
  obtain ⟨α, hα, a, ha, rfl⟩ := ordinalTraceNode_components hp
  obtain ⟨e, he⟩ := ordinalTrace_predecessor_orderIso hθ hα ha
  have hw := (ordinalTrace_isSetTree hθ).2 _ hp
  have hh := (Ordinal.wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨hθ.of_mem hα, e, he⟩
  simpa only [treeNodeHeight, Ordinal.wellOrderTypeValTotal_of_wellOrderOn hw,
    kpair.π₁_kpair] using hh.symm

end LO.FirstOrder.SetTheory
