module

public import Foundation.FirstOrder.SetTheory.BairePrefixAppend

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A coherent sequence of finite prefixes determines a Baire point.
This is a graph construction and induction in ZF. -/
theorem exists_bairePoint_of_prefixes {a : V}
    (hPrefixes : ∀ n ∈ (ω : V), a ‘ n ∈ (ω : V) ^ n)
    (hStep : ∀ n ∈ (ω : V), ∃ k ∈ (ω : V),
      a ‘ (succ n) = bairePrefixAppend (a ‘ n) n k) :
    ∃ c ∈ (ω : V) ^ (ω : V),
      ∀ n ∈ (ω : V), ∀ i ∈ n, c ‘ i = (a ‘ n) ‘ i := by
  obtain ⟨c, hc, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (ω : V) (fun i ↦ (a ‘ (succ i)) ‘ i) (by definability) (by
      intro i hi
      exact range_subset_of_mem_function (hPrefixes _ (ω_succ_closed hi)) _
        (value_mem_range (hPrefixes _ (ω_succ_closed hi)) (mem_succ_self i)))
  have hVal : ∀ i ∈ (ω : V), c ‘ i = (a ‘ (succ i)) ‘ i := by
    intro i hi
    exact value_eq_of_kpair_mem hc ((hGraph i hi _).mpr rfl)
  refine ⟨c, hc, ?_⟩
  let P : V → Prop := fun n ↦ ∀ i ∈ n, c ‘ i = (a ‘ n) ‘ i
  have hDef : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hDef ?_ ?_
  · intro i hi
    simp only [zero_def] at hi
    simp at hi
  · intro n hn ih i hi
    obtain ⟨k, hk, he⟩ := hStep n hn
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact hVal i hn
    · rw [he, bairePrefixAppend_value_old (hPrefixes n hn) hk hi]
      exact ih i hi

/-- Matching finite prefixes give equal Baire cylinders. -/
theorem bairePrefixNeighborhood_eq_of_values {c d n : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    bairePrefixNeighborhood c n = bairePrefixNeighborhood d n := by
  ext b
  simp only [mem_bairePrefixNeighborhood]
  constructor
  · rintro ⟨hb, hv⟩
    exact ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi)⟩
  · rintro ⟨hb, hv⟩
    exact ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi).symm⟩

end LO.FirstOrder.SetTheory
