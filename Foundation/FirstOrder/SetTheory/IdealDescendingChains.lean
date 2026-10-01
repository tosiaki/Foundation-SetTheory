module

public import Foundation.FirstOrder.SetTheory.IdealPushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Positive disjoint values are distinct, so the chain condition bounds
the index set as well as the range. -/
theorem HasCountableDisjointPositiveSets.countable_indices {I X g D : V}
    (hcc : HasCountableDisjointPositiveSets I X) (hI : IsIdealOn I X)
    (hg : g ∈ (℘ X) ^ D) (hp : ∀ i ∈ D, g ‘ i ∉ I)
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) : D ≤# (ω : V) := by
  have hc : range g ≤# (ω : V) := by
    apply hcc (range g) (range_subset_of_mem_function hg)
    · intro A hA
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      exact (value_eq_of_kpair_mem hg hiA) ▸ hp i (mem_of_mem_functions hg hiA).1
    · intro A hA B hB hne
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      obtain ⟨j, hjB⟩ := mem_range_iff.mp hB
      have hi := (mem_of_mem_functions hg hiA).1
      have hj := (mem_of_mem_functions hg hjB).1
      have hi' := value_eq_of_kpair_mem hg hiA
      have hj' := value_eq_of_kpair_mem hg hjB
      have hij : i ≠ j := fun he ↦ hne (hi'.symm.trans (he ▸ hj'))
      simpa only [hi', hj'] using hd i hi j hj hij
  apply (show D ≤# range g from ⟨g, mem_function_range_of_mem_function hg, ?_⟩).trans hc
  intro i j A hiA hjA
  have hi := (mem_of_mem_functions hg hiA).1
  have hj := (mem_of_mem_functions hg hjA).1
  by_contra hij
  have hEq := (value_eq_of_kpair_mem hg hiA).trans (value_eq_of_kpair_mem hg hjA).symm
  have hem := hd i hi j hj hij
  rw [← hEq] at hem
  have hz : g ‘ i = ∅ := by simpa using hem
  exact hp i hi (hz.symm ▸ hI.empty_mem)

/-- A decreasing limit-length sequence which loses positive mass at every
successor step has countable length. No choice is needed for this bound. -/
theorem HasCountableDisjointPositiveSets.decreasing_length_countable {I X f θ : V}
    (hcc : HasCountableDisjointPositiveSets I X) (hI : IsIdealOn I X)
    (hθ : IsLimitOrdinal θ) (hf : f ∈ (℘ X) ^ θ)
    (hdec : ∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → f ‘ j ⊆ f ‘ i)
    (hpos : ∀ i ∈ θ, (f ‘ i) \ (f ‘ (succ i)) ∉ I) : θ ≤# (ω : V) := by
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction θ (℘ X)
    (fun i ↦ (f ‘ i) \ (f ‘ (succ i))) (by definability) (by
      intro i hi
      exact mem_power_iff.mpr (fun x hx ↦ mem_power_iff.mp
        (range_subset_of_mem_function hf _ (value_mem_range hf hi)) x (mem_sdiff_iff.mp hx).1))
  have hv (i : V) (hi : i ∈ θ) : g ‘ i = (f ‘ i) \ (f ‘ (succ i)) :=
    value_eq_of_kpair_mem hg ((hgraph i hi _).mpr rfl)
  apply hcc.countable_indices hI hg (fun i hi ↦ (hv i hi).symm ▸ hpos i hi)
  intro i hi j hj hij
  have hsep (a : V) (ha : a ∈ θ) (b : V) (hb : b ∈ θ) (hab : a ∈ b) :
      ∀ x, x ∈ g ‘ a → x ∈ g ‘ b → False := by
    intro x hxa hxb
    rw [hv a ha] at hxa
    rw [hv b hb] at hxb
    letI := hθ.1.of_mem ha
    letI := hθ.1.of_mem hb
    exact (mem_sdiff_iff.mp hxa).2
      (hdec (succ a) (hθ.succ_mem ha) b hb (IsOrdinal.succ_subset_of_mem hab) x (mem_sdiff_iff.mp hxb).1)
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    letI := hθ.1.of_mem hi
    letI := hθ.1.of_mem hj
    rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hlt | heq | hgt
    · exact (hsep i hi j hj hlt x hxi hxj).elim
    · exact (hij heq).elim
    · exact (hsep j hj i hi hgt x hxj hxi).elim
  · intro hx; exact (not_mem_empty hx).elim

end LO.FirstOrder.SetTheory
