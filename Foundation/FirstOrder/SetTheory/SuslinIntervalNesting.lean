module

public import Foundation.FirstOrder.SetTheory.SuslinIntervalSequence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsStrictLinearOrderOn.endpoint_spec {R X p : V}
    (hR : IsStrictLinearOrderOn R X) (hp : p ∈ R) :
    kpair.π₁ p ∈ X ∧ kpair.π₂ p ∈ X ∧
      ⟨kpair.π₁ p,kpair.π₂ p⟩ₖ ∈ R ∧ p = ⟨kpair.π₁ p,kpair.π₂ p⟩ₖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (hR.1 _ hp)
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
    (show a ∈ X ∧ b ∈ X ∧ ⟨a,b⟩ₖ ∈ R ∧ ⟨a,b⟩ₖ = ⟨a,b⟩ₖ from ⟨ha, hb, hp, rfl⟩)

theorem IsStrictLinearOrderOn.endpointInterval_endpoints {R X p : V}
    (hR : IsStrictLinearOrderOn R X) (hp : p ∈ R) :
    kpair.π₁ p ∈ endpointInterval R X p ∧ kpair.π₂ p ∈ endpointInterval R X p := by
  have hs := hR.endpoint_spec hp
  exact orderClosedInterval_endpoints hs.1 hs.2.1 hs.2.2.1

theorem HasEndpointAvoidance.earlier_endpoints {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ) (hij : i ∈ j) :
    kpair.π₁ (F ‘ i) ∉ endpointInterval R X (F ‘ j) ∧
      kpair.π₂ (F ‘ i) ∉ endpointInterval R X (F ‘ j) := by
  obtain ⟨p, hp, hip⟩ := exists_of_mem_function hF i hi
  have hv := value_eq_of_kpair_mem hF hip
  have hpI : F ‘ i ∈ (F “ j) := hv.symm ▸ mem_image_iff.mpr ⟨i, hij, hip⟩
  have hs := hR.endpoint_spec (hv.symm ▸ hp)
  have hpI' : ⟨kpair.π₁ (F ‘ i), kpair.π₂ (F ‘ i)⟩ₖ ∈ (F “ j) := hs.2.2.2 ▸ hpI
  exact ⟨fun hx ↦ h j hj _ hx (mem_union_iff.mpr
      (Or.inl (mem_domain_iff.mpr ⟨_, hpI'⟩))),
    fun hx ↦ h j hj _ hx (mem_union_iff.mpr
      (Or.inr (mem_range_iff.mpr ⟨_, hpI'⟩)))⟩

theorem HasEndpointAvoidance.not_earlier_subset {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ) (hij : i ∈ j) :
    ¬ endpointInterval R X (F ‘ i) ⊆ endpointInterval R X (F ‘ j) := by
  intro hs
  exact (h.earlier_endpoints hR hF hi hj hij).1
    (hs _ (hR.endpointInterval_endpoints
      (range_subset_of_mem_function hF _ (value_mem_range hF hi))).1)

theorem HasEndpointAvoidance.meeting_nested {R X F θ i j x : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ) (hij : i ∈ j)
    (hxi : x ∈ endpointInterval R X (F ‘ i))
    (hxj : x ∈ endpointInterval R X (F ‘ j)) :
    endpointInterval R X (F ‘ j) ⊆
      orderOpenInterval R X (kpair.π₁ (F ‘ i)) (kpair.π₂ (F ‘ i)) := by
  have hiS := hR.endpoint_spec (range_subset_of_mem_function hF _ (value_mem_range hF hi))
  have hjS := hR.endpoint_spec (range_subset_of_mem_function hF _ (value_mem_range hF hj))
  have hn := h.earlier_endpoints hR hF hi hj hij
  exact orderClosedInterval_inside_of_meets_of_avoids_endpoints hR
    hiS.1 hiS.2.1 hjS.1 hjS.2.1 hxi hxj hn.1 hn.2

theorem orderOpenInterval_subset_closed (R X a b : V) :
    orderOpenInterval R X a b ⊆ orderClosedInterval R X a b := by
  intro x hx
  have hh := mem_orderOpenInterval.mp hx
  exact mem_orderClosedInterval.mpr ⟨hh.1, Or.inr hh.2.1, Or.inr hh.2.2⟩

/-- Inclusion of distinct intervals can only point backwards in the enumeration. -/
theorem HasEndpointAvoidance.subset_index_le {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ)
    (hs : endpointInterval R X (F ‘ j) ⊆ endpointInterval R X (F ‘ i)) :
    i = j ∨ i ∈ j := by
  rcases hθ.trichotomy i hi j hj with hij | he | hji
  · exact Or.inr hij
  · exact Or.inl he
  · exact (h.not_earlier_subset hR hF hj hi hji hs).elim

end LO.FirstOrder.SetTheory
