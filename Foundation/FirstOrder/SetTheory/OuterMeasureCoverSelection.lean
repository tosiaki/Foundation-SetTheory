module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverApproximation
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable choice selects the complete data of near-optimal covers:
the covers, their term sequences, and their finite total costs. The
upper bounds may be any prescribed strict bounds on the infima. -/
theorem exists_countable_nearOptimalCovers (hCC : HasCountableChoice V)
    {μ B t u : V}
    (hUpper : ∀ n ∈ (ω : V), realLT (coverOuterMeasureValue μ B (t ‘ n)) (u ‘ n)) :
    ∃ c ∈ (extendedNonnegativeReals : V) ^ (ω : V),
    ∃ F ∈ (B ^ (ω : V)) ^ (ω : V),
    ∃ a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V),
      ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)) ∧
        (∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k)) ∧
        HasExtendedNonnegativeSum (a ‘ n) (c ‘ n) ∧ realLT (c ‘ n) (u ‘ n) := by
  obtain ⟨c, hc, hCosts⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (fun n s ↦ IsCountableCoverCost μ B (t ‘ n) s ∧ realLT s (u ‘ n))
    (by definability) (Y := extendedNonnegativeReals) (by
      intro n hn
      obtain ⟨s, hs, hsu⟩ := exists_countableCoverCost_lt (hUpper n hn)
      have hsE : s ∈ (extendedNonnegativeReals : V) := by
        obtain ⟨f, hf, hCov, b, hb, hTerms, hSum⟩ := hs
        exact hSum.mem_extendedNonnegativeReals
      exact ⟨s, hsE, hs, hsu⟩)
  obtain ⟨F, hF, hCovers⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (fun n f ↦ (t ‘ n) ⊆ ⋃ˢ (range f) ∧
      ∃ b, b ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
        (∀ k ∈ (ω : V), b ‘ k = μ ‘ (f ‘ k)) ∧
        HasExtendedNonnegativeSum b (c ‘ n))
    (by definability) (Y := B ^ (ω : V)) (by
      intro n hn
      obtain ⟨f, hf, hCov, b, hb, hTerms, hSum⟩ := (hCosts n hn).1
      exact ⟨f, hf, hCov, b, hb, hTerms, hSum⟩)
  obtain ⟨a, ha, hSums⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (fun n b ↦ (∀ k ∈ (ω : V), b ‘ k = μ ‘ ((F ‘ n) ‘ k)) ∧
      HasExtendedNonnegativeSum b (c ‘ n))
    (by definability) (Y := (extendedNonnegativeReals : V) ^ (ω : V))
    (fun n hn ↦ (hCovers n hn).2)
  exact ⟨c, hc, F, hF, a, ha, fun n hn ↦
    ⟨(hCovers n hn).1, (hSums n hn).1, (hSums n hn).2, (hCosts n hn).2⟩⟩

/-- A prescribed positive error at each index gives simultaneous
epsilon-optimal covers. No choice beyond countable choice is used. -/
theorem exists_countable_epsilonOptimalCovers (hCC : HasCountableChoice V)
    {μ B t ε : V}
    (hFinite : ∀ n ∈ (ω : V), coverOuterMeasureValue μ B (t ‘ n) ∈ (reals : V))
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ c ∈ (extendedNonnegativeReals : V) ^ (ω : V),
    ∃ F ∈ (B ^ (ω : V)) ^ (ω : V),
    ∃ a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V),
      ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)) ∧
        (∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k)) ∧
        HasExtendedNonnegativeSum (a ‘ n) (c ‘ n) ∧
        realLT (c ‘ n) (realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n)) := by
  obtain ⟨u, hu, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals (fun n ↦ realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n))
    (by definability)
    (fun n hn ↦ realAdd_mem_reals (hFinite n hn) (hε n hn).2.1)
  have hVal : ∀ n ∈ (ω : V), u ‘ n =
      realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n) :=
    fun n hn ↦ value_eq_of_kpair_mem hu ((hGraph n hn _).mpr rfl)
  obtain ⟨c, hc, F, hF, a, ha, hChosen⟩ :=
    exists_countable_nearOptimalCovers hCC (μ := μ) (B := B) (t := t) (u := u) (by
      intro n hn
      rw [hVal n hn]
      simpa only [realAdd_zero_right (hFinite n hn)] using
        realLT_add_left (hFinite n hn) (hε n hn))
  refine ⟨c, hc, F, hF, a, ha, ?_⟩
  intro n hn
  simpa only [hVal n hn] using hChosen n hn

end LO.FirstOrder.SetTheory
