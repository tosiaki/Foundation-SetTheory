module

public import Foundation.FirstOrder.SetTheory.SuslinIntervalNesting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The indexed form of the countable interval condition. Nonempty disjoint
values force injectivity, so the index set itself is countable. -/
theorem HasCountableIntervalCondition.countable_index_set {R X f A : V}
    (h : HasCountableIntervalCondition R X) (hf : f ∈ (℘ X) ^ A)
    (hOpen : ∀ a ∈ A, IsOrderOpenInterval R X (f ‘ a))
    (hDisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (f ‘ a) ∩ (f ‘ b) = ∅) :
    A ≤# (ω : V) := by
  have hRange : range f ≤# (ω : V) := by
    apply h (range f)
    · intro U hU
      obtain ⟨a, haU⟩ := mem_range_iff.mp hU
      exact (value_eq_of_kpair_mem hf haU) ▸ hOpen a (mem_of_mem_functions hf haU).1
    · intro U hU W hW hne
      obtain ⟨a, haU⟩ := mem_range_iff.mp hU
      obtain ⟨b, hbW⟩ := mem_range_iff.mp hW
      have ha := (mem_of_mem_functions hf haU).1
      have hb := (mem_of_mem_functions hf hbW).1
      have hvU := value_eq_of_kpair_mem hf haU
      have hvW := value_eq_of_kpair_mem hf hbW
      have hab : a ≠ b := by
        intro he
        subst b
        exact hne (hvU.symm.trans hvW)
      simpa only [hvU, hvW] using hDisj a ha b hb hab
  apply (show A ≤# range f from ⟨f, mem_function_range_of_mem_function hf, ?_⟩).trans hRange
  intro a b U haU hbU
  by_contra hne
  have ha := (mem_of_mem_functions hf haU).1
  have hb := (mem_of_mem_functions hf hbU).1
  have hvU := value_eq_of_kpair_mem hf haU
  have hvW := value_eq_of_kpair_mem hf hbU
  obtain ⟨x, hx⟩ := (hOpen a ha).1
  have hxb : x ∈ f ‘ b := hvW.symm ▸ (hvU ▸ hx)
  have hxI := mem_inter_iff.mpr ⟨hx, hxb⟩
  rw [hDisj a ha b hb hne] at hxI
  exact not_mem_empty hxI

noncomputable def endpointInterior (R X p : V) : V :=
  orderOpenInterval R X (kpair.π₁ p) (kpair.π₂ p)

instance endpointInterior.definable : ℒₛₑₜ-function₃[V] endpointInterior := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U R X p ↦ ∀ x, x ∈ U ↔
    x ∈ X ∧ ⟨kpair.π₁ p,x⟩ₖ ∈ R ∧ ⟨x,kpair.π₂ p⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = endpointInterior (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, endpointInterior, mem_orderOpenInterval]

theorem endpointInterior_subset (R X p : V) : endpointInterior R X p ⊆ X :=
  fun _ hx ↦ (mem_orderOpenInterval.mp hx).1

theorem endpointInterior_subset_interval (R X p : V) :
    endpointInterior R X p ⊆ endpointInterval R X p :=
  orderOpenInterval_subset_closed _ _ _ _

theorem IsDenselyOrderedOn.endpointInterior_isOpenInterval {R X p : V}
    (h : IsDenselyOrderedOn R X) (hp : p ∈ R) :
    IsOrderOpenInterval R X (endpointInterior R X p) := by
  have hs := h.1.endpoint_spec hp
  obtain ⟨x, hx, hax, hxb⟩ := h.2 _ hs.1 _ hs.2.1 hs.2.2.1
  exact ⟨⟨x, mem_orderOpenInterval.mpr ⟨hx, hax, hxb⟩⟩,
    _, hs.1, _, hs.2.1, rfl⟩

end LO.FirstOrder.SetTheory
