module

public import Foundation.FirstOrder.SetTheory.SuslinIntervals
public import Foundation.FirstOrder.SetTheory.RelationCardinality
public import Foundation.FirstOrder.SetTheory.FreshOrdinalSequence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The closed interval encoded by an endpoint pair. -/
noncomputable def endpointInterval (R X p : V) : V :=
  orderClosedInterval R X (kpair.π₁ p) (kpair.π₂ p)

instance endpointInterval.definable : ℒₛₑₜ-function₃[V] endpointInterval := by
  have hd : ℒₛₑₜ-relation₄[V] (fun I R X p ↦ ∀ x, x ∈ I ↔
    x ∈ X ∧ (x = kpair.π₁ p ∨ ⟨kpair.π₁ p,x⟩ₖ ∈ R) ∧
      (x = kpair.π₂ p ∨ ⟨x,kpair.π₂ p⟩ₖ ∈ R)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = endpointInterval (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, endpointInterval, mem_orderClosedInterval]

@[simp] theorem endpointInterval_pair (R X a b : V) :
    endpointInterval R X ⟨a,b⟩ₖ = orderClosedInterval R X a b := by
  simp only [endpointInterval, kpair.π₁_kpair, kpair.π₂_kpair]

/-- Later intervals avoid every endpoint used at an earlier stage. -/
def HasEndpointAvoidance (R X F θ : V) : Prop :=
  ∀ i ∈ θ, ∀ x ∈ endpointInterval R X (F ‘ i),
    x ∉ domain (F “ i) ∪ range (F “ i)

instance HasEndpointAvoidance.definable : ℒₛₑₜ-relation₄[V] HasEndpointAvoidance := by
  unfold HasEndpointAvoidance
  definability

/-- A Suslin line supplies omega-one distinct intervals by fresh recursion.
The codomain R consists of ordered endpoint pairs, not arbitrary subsets. -/
theorem IsSuslinLine.exists_endpoint_avoiding_sequence {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ F ∈ R ^ hartogs (ω : V), Injective F ∧
      HasEndpointAvoidance R X F (hartogs (ω : V)) := by
  let D := subsetsBelowCardinality R (hartogs (ω : V))
  let Next : V → V → Prop := fun A p ↦ p ∉ A ∧
    ∀ x ∈ endpointInterval R X p, x ∉ domain A ∪ range A
  have hd : ℒₛₑₜ-relation[V] Next := by unfold Next; definability
  have ht : ∀ A ∈ D, ∃ p ∈ R, Next A p := by
    intro A hA
    obtain ⟨hAR, μ, hμ, _, he⟩ := mem_subsetsBelowCardinality.mp hA
    have hCount : A ≤# (ω : V) := he.le.trans (cardLE_of_mem_hartogs hμ)
    have hProd : A ⊆ X ×ˢ X := subset_trans hAR h.1.1.1
    have hDX : domain A ∪ range A ⊆ X := by
      intro x hx
      exact (mem_union_iff.mp hx).elim
        (domain_subset_of_subset_prod hProd x) (range_subset_of_subset_prod hProd x)
    obtain ⟨a, ha, b, hb, hab, hgap⟩ := h.exists_closed_gap hDX
      (hAC.relation_endpoints_cardLE isCardinal_ω (subset_refl _) hCount)
    refine ⟨⟨a,b⟩ₖ, hab, ?_, ?_⟩
    · intro hp
      exact hgap a (orderClosedInterval_endpoints ha hb hab).1
        (mem_union_iff.mpr (Or.inl (mem_domain_iff.mpr ⟨b, hp⟩)))
    · simpa only [endpointInterval_pair] using hgap
  obtain ⟨g, hg, hs⟩ := hAC.select_definable_relation D R Next hd ht
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_ordinal_sequence hAC isCardinal_ω hg
    (fun A hA ↦ (hs A hA).1)
  refine ⟨F, hF, hInj, ?_⟩
  intro i hi
  rw [(hStep i hi).2]
  exact (hs _ (hStep i hi).1).2

end LO.FirstOrder.SetTheory
