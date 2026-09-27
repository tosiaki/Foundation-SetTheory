module

public import Foundation.FirstOrder.SetTheory.OrdinalTraceBranches

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ordinalTraceSlice (F θ α : V) : V :=
  {p ∈ ordinalTraceNodes F θ; kpair.π₁ p = α}

/-- Each tagged slice has precisely as many nodes as there are traces at its index. -/
theorem ordinalTraceSlice_cardEQ {F θ α : V} (hθ : IsOrdinal θ) (hα : α ∈ θ) :
    ordinalTraceSlice F θ α ≋ ordinalTraces F α := by
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction
    (ordinalTraces F α) (ordinalTraceSlice F θ α) (fun a ↦ ⟨α,a⟩ₖ) (by definability) (by
      intro a ha
      exact mem_sep_iff.mpr ⟨(kpair_mem_ordinalTraceNodes hθ).mpr ⟨hα, ha⟩, by simp⟩)
  have hi : Injective e := by
    intro a b p hap hbp
    have ha := (mem_of_mem_functions he hap).1
    have hb := (mem_of_mem_functions he hbp).1
    have hh := congrArg kpair.π₂ (((heg a ha p).mp hap).symm.trans ((heg b hb p).mp hbp))
    simpa only [kpair.π₂_kpair] using hh
  have hr : range e = ordinalTraceSlice F θ α := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨hp, ht⟩ := mem_sep_iff.mp hp
    obtain ⟨β, hβ, a, ha, rfl⟩ := ordinalTraceNode_components hp
    simp only [kpair.π₁_kpair] at ht
    subst β
    exact mem_range_of_kpair_mem ((heg a ha _).mpr rfl)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

theorem IsKurepaFamily.traceSlices_countable {F : V} (h : IsKurepaFamily F)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ordinalTraceSlice F (hartogs (ω : V)) α ≤# (ω : V) :=
  (ordinalTraceSlice_cardEQ (hartogs_isCardinal _).1 hα).le.trans (h.2.2 α hα)

/-- The family already injects into the uncountable maximal chains of the trace order. -/
theorem IsKurepaFamily.many_traceBranches {F : V} (h : IsKurepaFamily F) :
    hartogs (hartogs (ω : V)) ≤#
      uncountableTreeBranches (ordinalTraceOrder F (hartogs (ω : V)))
        (ordinalTraceNodes F (hartogs (ω : V))) := by
  let θ := hartogs (ω : V)
  have hθ : IsCardinal θ := hartogs_isCardinal _
  have hω : (ω : V) ∈ θ := (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hθ (hθ.1.transitive _ hω)
  let B := uncountableTreeBranches (ordinalTraceOrder F θ) (ordinalTraceNodes F θ)
  have hm A (hA : A ∈ F) : ordinalTraceBranch F θ A ∈ B :=
    mem_uncountableTreeBranches.mpr ⟨ordinalTraceBranch_isMaximalChain hθ.1 hA,
      fun hc ↦ hartogs_not_cardLE (ω : V) ((ordinalTraceBranch_cardEQ hθ.1 hA).ge.trans hc)⟩
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction F B
    (ordinalTraceBranch F θ) (by definability) hm
  have hi : Injective e := by
    intro A C b hAb hCb
    have hA := (mem_of_mem_functions he hAb).1
    have hC := (mem_of_mem_functions he hCb).1
    exact ordinalTraceBranch_injective hl hA hC (mem_power_iff.mp (h.1 A hA))
      (mem_power_iff.mp (h.1 C hC))
      (((heg A hA b).mp hAb).symm.trans ((heg C hC b).mp hCb))
  exact h.2.1.trans ⟨e, he, hi⟩

end LO.FirstOrder.SetTheory
