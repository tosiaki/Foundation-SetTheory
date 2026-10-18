module

public import Foundation.FirstOrder.SetTheory.ExtendedSeriesComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A two-term series padded with zeros sums to the extended sum of its
two terms, also when either term is infinite. -/
theorem HasExtendedNonnegativeSum.eq_add_of_two_terms {a s x y : V}
    (h : HasExtendedNonnegativeSum a s) (h0 : a ‘ (0 : V) = x)
    (h1 : a ‘ (1 : V) = y)
    (ht : ∀ n ∈ (ω : V), n ≠ 0 → n ≠ 1 → a ‘ n = realZero) :
    s = extendedNonnegativeRealAdd x y := by
  obtain ⟨p, hp, hs⟩ := h
  have hx : x ∈ (extendedNonnegativeReals : V) :=
    h0 ▸ range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hy : y ∈ (extendedNonnegativeReals : V) :=
    h1 ▸ range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 one_mem_ω)
  have hp1 : p ‘ (1 : V) = x := by
    simpa [hp.2.2.1, h0, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hx,
      extendedNonnegativeRealAdd_zero_right hx] using hp.2.2.2 0 zero_mem_ω
  have hp2 : p ‘ (succ (1 : V)) = extendedNonnegativeRealAdd x y := by
    rw [hp.2.2.2 1 one_mem_ω, hp1, h1]
  have hcases : ∀ n ∈ (ω : V), p ‘ n = realZero ∨ p ‘ n = x ∨
      p ‘ n = extendedNonnegativeRealAdd x y := by
    apply naturalNumber_induction (fun n ↦ p ‘ n = realZero ∨ p ‘ n = x ∨
      p ‘ n = extendedNonnegativeRealAdd x y) (by unfold realZero; definability)
    · exact Or.inl hp.2.2.1
    · intro n hn ih
      by_cases hn0 : n = 0
      · subst n; exact Or.inr (Or.inl (by simpa using hp1))
      by_cases hn1 : n = 1
      · subst n; exact Or.inr (Or.inr hp2)
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      simpa only [hp.2.2.2 n hn, ht n hn hn0 hn1,
        extendedNonnegativeRealAdd_zero_right hpR] using ih
  have hxy := extendedNonnegativeRealAdd_mem hx hy
  have hxle : extendedNonnegativeRealLE x (extendedNonnegativeRealAdd x y) := by
    simpa only [extendedNonnegativeRealAdd_zero_right hx] using
      extendedNonnegativeRealLE_add_left hx (zero_extendedNonnegativeRealLE hy)
  apply extendedNonnegativeRealLE_antisymm (hs.2 _ ⟨hxy, ?_⟩)
  · have hh := hs.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed one_mem_ω))
    simpa only [hp2] using hh
  · intro z hz
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    have hv := value_eq_of_kpair_mem hp.2.1 hnz
    rcases hcases n hn with hh | hh | hh
    · rw [← hv, hh]; exact zero_extendedNonnegativeRealLE hxy
    · rw [← hv, hh]; exact hxle
    · rw [← hv, hh]; exact extendedNonnegativeRealLE_refl hxy

end LO.FirstOrder.SetTheory
