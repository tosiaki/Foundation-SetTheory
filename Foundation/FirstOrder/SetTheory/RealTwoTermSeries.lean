module

public import Foundation.FirstOrder.SetTheory.RealSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasNonnegativeRealSum.eq_add_of_two_terms {a s x y : V}
    (h : HasNonnegativeRealSum a s) (h0 : a ‘ (0 : V) = x)
    (h1 : a ‘ (1 : V) = y)
    (ht : ∀ n ∈ (ω : V), n ≠ 0 → n ≠ 1 → a ‘ n = realZero) :
    s = realAdd x y := by
  have hx : realLE realZero x := h0 ▸ h.1 0 zero_mem_ω
  have hy : realLE realZero y := h1 ▸ h.1 1 one_mem_ω
  obtain ⟨p, hp, hs⟩ := h.2
  have hp1 : p ‘ (1 : V) = x := by
    simpa [hp.2.2.1, h0, realAdd_zero_left hx.2.1] using hp.2.2.2 0 zero_mem_ω
  have hp2 : p ‘ (succ (1 : V)) = realAdd x y := by
    rw [hp.2.2.2 1 one_mem_ω, hp1, h1]
  have hcases : ∀ n ∈ (ω : V),
      p ‘ n = realZero ∨ p ‘ n = x ∨ p ‘ n = realAdd x y := by
    apply naturalNumber_induction (fun n ↦
      p ‘ n = realZero ∨ p ‘ n = x ∨ p ‘ n = realAdd x y) (by
        unfold realZero; definability)
    · exact Or.inl hp.2.2.1
    · intro n hn ih
      by_cases hn0 : n = 0
      · subst n
        exact Or.inr (Or.inl (by simpa using hp1))
      by_cases hn1 : n = 1
      · subst n
        exact Or.inr (Or.inr hp2)
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      simpa only [hp.2.2.2 n hn, ht n hn hn0 hn1, realAdd_zero_right hpR] using ih
  have hxle : realLE x (realAdd x y) := by
    simpa only [realAdd_zero_right hx.2.1] using realLE_add_left hx.2.1 hy
  have hub : IsUpperBound (range p) (realAdd x y) := by
    refine ⟨realAdd_mem_reals hx.2.1 hy.2.1, ?_⟩
    intro z hz
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    have hv := value_eq_of_kpair_mem hp.2.1 hnz
    rcases hcases n hn with hh | hh | hh
    · rw [← hv, hh]; exact realZero_le_realAdd hx hy
    · rw [← hv, hh]; exact hxle
    · rw [← hv, hh]; exact realLE_refl (realAdd_mem_reals hx.2.1 hy.2.1)
  apply realLE_antisymm (hs.2 _ hub)
  have hh := hs.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed one_mem_ω))
  simpa only [hp2] using hh

end LO.FirstOrder.SetTheory
