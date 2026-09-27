module

public import Foundation.FirstOrder.SetTheory.SuslinIntervalTree
public import Foundation.FirstOrder.SetTheory.CountableIntervalFamilies

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasEndpointAvoidance.antichain_interiors_disjoint {R X F θ A : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hA : IsTreeAntichain (intervalSequenceOrder R X F θ) θ A)
    {i j : V} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    endpointInterior R X (F ‘ i) ∩ endpointInterior R X (F ‘ j) = ∅ := by
  ext x
  constructor
  · intro hx
    have hxi := endpointInterior_subset_interval R X (F ‘ i) x (mem_inter_iff.mp hx).1
    have hxj := endpointInterior_subset_interval R X (F ‘ j) x (mem_inter_iff.mp hx).2
    have hn := hA.2 i hi j hj hne
    rcases hθ.trichotomy i (hA.1 _ hi) j (hA.1 _ hj) with hij | he | hji
    · exact (hn.1 (kpair_mem_intervalSequenceOrder.mpr ⟨hA.1 _ hi, hA.1 _ hj,
        subset_trans (h.meeting_nested hR hF (hA.1 _ hi) (hA.1 _ hj) hij hxi hxj)
          (orderOpenInterval_subset_closed _ _ _ _)⟩)).elim
    · exact (hne he).elim
    · exact (hn.2 (kpair_mem_intervalSequenceOrder.mpr ⟨hA.1 _ hj, hA.1 _ hi,
        subset_trans (h.meeting_nested hR hF (hA.1 _ hj) (hA.1 _ hi) hji hxj hxi)
          (orderOpenInterval_subset_closed _ _ _ _)⟩)).elim
  · intro hx
    exact (not_mem_empty hx).elim

theorem IsSuslinLine.intervalOrder_antichains_countable {R X F θ : V}
    (h : IsSuslinLine R X) (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hAvoid : HasEndpointAvoidance R X F θ) {A : V}
    (hA : IsTreeAntichain (intervalSequenceOrder R X F θ) θ A) : A ≤# (ω : V) := by
  obtain ⟨g, hg, hs⟩ := graph_exists_mem_function_of_definableFunction A (℘ X)
    (fun i ↦ endpointInterior R X (F ‘ i)) (by definability)
    (fun i _hi ↦ mem_power_iff.mpr (endpointInterior_subset R X (F ‘ i)))
  have hv i (hi : i ∈ A) : g ‘ i = endpointInterior R X (F ‘ i) :=
    value_eq_of_kpair_mem hg ((hs i hi _).mpr rfl)
  apply h.2.1.countable_index_set hg
  · intro i hi
    rw [hv i hi]
    exact h.1.endpointInterior_isOpenInterval
      (range_subset_of_mem_function hF _ (value_mem_range hF (hA.1 _ hi)))
  · intro i hi j hj hne
    rw [hv i hi, hv j hj]
    exact hAvoid.antichain_interiors_disjoint h.1.1 hθ hF hA hi hj hne

/-- The interval construction already gives an uncountable tree with
countable antichains. Chain countability and the height calculation are separate. -/
theorem IsSuslinLine.exists_omegaOne_interval_tree {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ F ∈ R ^ hartogs (ω : V), Injective F ∧
      HasEndpointAvoidance R X F (hartogs (ω : V)) ∧
      IsSetTree (intervalSequenceOrder R X F (hartogs (ω : V))) (hartogs (ω : V)) ∧
      ∀ A, IsTreeAntichain (intervalSequenceOrder R X F (hartogs (ω : V)))
        (hartogs (ω : V)) A → A ≤# (ω : V) := by
  obtain ⟨F, hF, hInj, hAvoid⟩ := h.exists_endpoint_avoiding_sequence hAC
  exact ⟨F, hF, hInj, hAvoid,
    hAvoid.intervalOrder_isSetTree h.1.1 (hartogs_isOrdinal _) hF,
    fun _ hA ↦ h.intervalOrder_antichains_countable (hartogs_isOrdinal _) hF hAvoid hA⟩

end LO.FirstOrder.SetTheory
