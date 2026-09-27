module

public import Foundation.FirstOrder.SetTheory.KurepaFamilyToTree
public import Foundation.FirstOrder.SetTheory.KurepaTreeToFamily

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Under AC, Kurepa trees exist exactly when Kurepa trace families exist. -/
theorem exists_kurepaTree_iff_exists_kurepaFamily (hAC : HasChoice V) :
    (∃ R T : V, IsKurepaTree R T) ↔ ∃ F : V, IsKurepaFamily F := by
  constructor
  · rintro ⟨R, T, h⟩
    exact h.exists_kurepaFamily hAC
  · exact exists_kurepaTree_of_exists_kurepaFamily

/-- The equivalent tree can have all node heights strictly below omega-one,
so the usual omega-one-tree convention gives the same existence statement. -/
theorem exists_strict_kurepaTree_iff_exists_kurepaFamily (hAC : HasChoice V) :
    (∃ R T : V, IsKurepaTree R T ∧
      ∀ x ∈ T, treeNodeHeight R T x ∈ hartogs (ω : V)) ↔
      ∃ F : V, IsKurepaFamily F := by
  constructor
  · rintro ⟨R, T, h, _⟩
    exact h.exists_kurepaFamily hAC
  · rintro ⟨F, hF⟩
    refine ⟨ordinalTraceOrder F (hartogs (ω : V)), ordinalTraceNodes F (hartogs (ω : V)),
      hF.isKurepaTree, ?_⟩
    intro x hx
    rw [ordinalTrace_nodeHeight (hartogs_isOrdinal _) hx]
    obtain ⟨α, hα, a, _, rfl⟩ := ordinalTraceNode_components hx
    simpa only [kpair.π₁_kpair] using hα

end LO.FirstOrder.SetTheory
