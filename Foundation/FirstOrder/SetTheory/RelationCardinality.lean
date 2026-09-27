module

public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.SmallSubsets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Choosing one pair above each first coordinate bounds the domain by the relation. -/
theorem HasChoice.domain_cardLE (hAC : HasChoice V) (A : V) : domain A ≤# A := by
  obtain ⟨f, hf, hs⟩ := hAC.select_definable_relation (domain A) A
    (fun x p ↦ kpair.π₁ p = x) (by definability) (by
      intro x hx
      obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
      exact ⟨⟨x,y⟩ₖ, hxy, by simp⟩)
  refine ⟨f, hf, ?_⟩
  intro x y p hxp hyp
  have hx := hs x (mem_of_mem_functions hf hxp).1
  have hy := hs y (mem_of_mem_functions hf hyp).1
  rw [value_eq_of_kpair_mem hf hxp] at hx
  rw [value_eq_of_kpair_mem hf hyp] at hy
  exact hx.symm.trans hy

/-- Unlike `range_cardLE`, this does not require the relation to be a function. -/
theorem HasChoice.relation_range_cardLE (hAC : HasChoice V) (A : V) : range A ≤# A := by
  obtain ⟨f, hf, hs⟩ := hAC.select_definable_relation (range A) A
    (fun x p ↦ kpair.π₂ p = x) (by definability) (by
      intro x hx
      obtain ⟨y, hyx⟩ := mem_range_iff.mp hx
      exact ⟨⟨y,x⟩ₖ, hyx, by simp⟩)
  refine ⟨f, hf, ?_⟩
  intro x y p hxp hyp
  have hx := hs x (mem_of_mem_functions hf hxp).1
  have hy := hs y (mem_of_mem_functions hf hyp).1
  rw [value_eq_of_kpair_mem hf hxp] at hx
  rw [value_eq_of_kpair_mem hf hyp] at hy
  exact hx.symm.trans hy

theorem HasChoice.relation_endpoints_cardLE (hAC : HasChoice V) {A κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hA : A ≤# κ) :
    domain A ∪ range A ≤# κ :=
  hAC.union_cardLE_of_bound hκ hωκ ((hAC.domain_cardLE A).trans hA)
    ((hAC.relation_range_cardLE A).trans hA)

end LO.FirstOrder.SetTheory
