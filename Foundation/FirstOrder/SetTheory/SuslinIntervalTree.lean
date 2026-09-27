module

public import Foundation.FirstOrder.SetTheory.SuslinIntervalNesting
public import Foundation.FirstOrder.SetTheory.OrdinalIndexedTrees

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Reverse inclusion of the intervals, with their ordinal indices as nodes. -/
noncomputable def intervalSequenceOrder (R X F θ : V) : V :=
  {p ∈ θ ×ˢ θ; endpointInterval R X (F ‘ (kpair.π₂ p)) ⊆
    endpointInterval R X (F ‘ (kpair.π₁ p))}

instance intervalSequenceOrder.definable : ℒₛₑₜ-function₄[V] intervalSequenceOrder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S R X F θ ↦ ∀ p, p ∈ S ↔
    p ∈ θ ×ˢ θ ∧ endpointInterval R X (F ‘ (kpair.π₂ p)) ⊆
      endpointInterval R X (F ‘ (kpair.π₁ p))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = intervalSequenceOrder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, intervalSequenceOrder, mem_sep_iff]

@[simp] theorem kpair_mem_intervalSequenceOrder {R X F θ i j : V} :
    ⟨i,j⟩ₖ ∈ intervalSequenceOrder R X F θ ↔ i ∈ θ ∧ j ∈ θ ∧
      endpointInterval R X (F ‘ j) ⊆ endpointInterval R X (F ‘ i) := by
  simp only [intervalSequenceOrder, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem HasEndpointAvoidance.intervalOrder_advances {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hij : ⟨i,j⟩ₖ ∈ intervalSequenceOrder R X F θ) (hne : i ≠ j) : i ∈ j := by
  have hh := kpair_mem_intervalSequenceOrder.mp hij
  exact (h.subset_index_le hR hθ hF hh.1 hh.2.1 hh.2.2).resolve_left hne

theorem HasEndpointAvoidance.intervalOrder_isPartialOrder {R X F θ : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) :
    IsPartialOrderOn (intervalSequenceOrder R X F θ) θ := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro i hi
    exact kpair_mem_intervalSequenceOrder.mpr ⟨hi, hi, subset_refl _⟩
  · intro i hi j hj hij hji
    by_contra hne
    have hlt := h.intervalOrder_advances hR hθ hF hij hne
    have hgt := h.intervalOrder_advances hR hθ hF hji (Ne.symm hne)
    exact mem_irrefl j ((hθ.of_mem hj).transitive _ hlt _ hgt)
  · intro i hi j _hj k hk hij hjk
    exact kpair_mem_intervalSequenceOrder.mpr ⟨hi, hk,
      subset_trans (kpair_mem_intervalSequenceOrder.mp hjk).2.2
        (kpair_mem_intervalSequenceOrder.mp hij).2.2⟩

theorem HasEndpointAvoidance.intervalOrder_predecessors_chain {R X F θ : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) {k : V} (hk : k ∈ θ) :
    IsChainOn (intervalSequenceOrder R X F θ) θ
      (treePredecessors (intervalSequenceOrder R X F θ) θ k) := by
  refine ⟨fun _ hi ↦ (mem_treePredecessors.mp hi).1, ?_⟩
  intro i hi j hj
  have hi' := mem_treePredecessors.mp hi
  have hj' := mem_treePredecessors.mp hj
  have hx := (hR.endpointInterval_endpoints
    (range_subset_of_mem_function hF _ (value_mem_range hF hk))).1
  have hxi := (kpair_mem_intervalSequenceOrder.mp hi'.2.1).2.2 _ hx
  have hxj := (kpair_mem_intervalSequenceOrder.mp hj'.2.1).2.2 _ hx
  rcases hθ.trichotomy i hi'.1 j hj'.1 with hij | he | hji
  · exact Or.inl (kpair_mem_intervalSequenceOrder.mpr ⟨hi'.1, hj'.1,
      subset_trans (h.meeting_nested hR hF hi'.1 hj'.1 hij hxi hxj)
        (orderOpenInterval_subset_closed _ _ _ _)⟩)
  · subst j
    exact Or.inl (kpair_mem_intervalSequenceOrder.mpr ⟨hi'.1, hi'.1, subset_refl _⟩)
  · exact Or.inr (kpair_mem_intervalSequenceOrder.mpr ⟨hj'.1, hi'.1,
      subset_trans (h.meeting_nested hR hF hj'.1 hi'.1 hji hxj hxi)
        (orderOpenInterval_subset_closed _ _ _ _)⟩)

/-- Endpoint avoidance alone ensures the reverse-inclusion order is a tree. -/
theorem HasEndpointAvoidance.intervalOrder_isSetTree {R X F θ : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) :
    IsSetTree (intervalSequenceOrder R X F θ) θ := by
  apply (h.intervalOrder_isPartialOrder hR hθ hF).isSetTree_of_ordinal_indices hθ
  · intro i _hi j _hj hij hne
    exact h.intervalOrder_advances hR hθ hF hij hne
  · intro k hk
    exact h.intervalOrder_predecessors_chain hR hθ hF hk

end LO.FirstOrder.SetTheory
