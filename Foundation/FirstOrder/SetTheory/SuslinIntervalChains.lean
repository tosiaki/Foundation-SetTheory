module

public import Foundation.FirstOrder.SetTheory.SuslinIntervalTree
public import Foundation.FirstOrder.SetTheory.CountableIncreasingFamilies

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasEndpointAvoidance.intervalOrder_left_endpoint_lt {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hij : ⟨i,j⟩ₖ ∈ intervalSequenceOrder R X F θ) (hne : i ≠ j) :
    ⟨kpair.π₁ (F ‘ i), kpair.π₁ (F ‘ j)⟩ₖ ∈ R := by
  have hh := kpair_mem_intervalSequenceOrder.mp hij
  have hlt := h.intervalOrder_advances hR hθ hF hij hne
  have hxj := (hR.endpointInterval_endpoints
    (range_subset_of_mem_function hF _ (value_mem_range hF hh.2.1))).1
  have hxi := hh.2.2 _ hxj
  exact (mem_orderOpenInterval.mp
    (h.meeting_nested hR hF hh.1 hh.2.1 hlt hxi hxj _ hxj)).2.1

theorem IsSuslinLine.intervalOrder_chains_countable {R X F θ : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hAvoid : HasEndpointAvoidance R X F θ) {C : V}
    (hC : IsChainOn (intervalSequenceOrder R X F θ) θ C) : C ≤# (ω : V) := by
  obtain ⟨e, he, hs⟩ := graph_exists_mem_function_of_definableFunction C X
    (fun i ↦ kpair.π₁ (F ‘ i)) (by definability) (by
      intro i hi
      exact (h.1.1.endpoint_spec
        (range_subset_of_mem_function hF _ (value_mem_range hF (hC.1 _ hi)))).1)
  have hv i (hi : i ∈ C) : e ‘ i = kpair.π₁ (F ‘ i) :=
    value_eq_of_kpair_mem he ((hs i hi _).mpr rfl)
  apply h.1.countable_increasing_family h.2.1 hAC hθ hC.1 he
  intro i hi j hj hij
  rw [hv i hi, hv j hj]
  have hne : i ≠ j := fun heq ↦ mem_irrefl j (heq ▸ hij)
  rcases hC.2 i hi j hj with hOrder | hOrder
  · exact hAvoid.intervalOrder_left_endpoint_lt h.1.1 hθ hF hOrder hne
  · have hji := hAvoid.intervalOrder_advances h.1.1 hθ hF hOrder (Ne.symm hne)
    exact (mem_irrefl j ((hθ.of_mem (hC.1 _ hj)).transitive _ hij _ hji)).elim

end LO.FirstOrder.SetTheory
