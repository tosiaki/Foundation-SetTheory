module

public import Foundation.FirstOrder.SetTheory.MeasureNullIdeal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A singleton-null probability space on its full power set is uncountable. -/
theorem HasNontrivialProbabilityMeasure.not_countable {X : V}
    (h : HasNontrivialProbabilityMeasure X) : ¬ X ≤# (ω : V) := by
  obtain ⟨μ, hp, hn⟩ := h
  intro hsmall
  have hX : ∃ x, x ∈ X := by
    by_contra hh
    have he : X = ∅ := mem_ext_iff.mpr (fun x ↦ by simp only [not_exists.mp hh x, not_mem_empty])
    exact realOne_ne_realZero (hp.2.symm.trans (he ▸ hp.1.2.2.1))
  obtain ⟨e, he, hr⟩ := exists_surjection_of_cardLE ⟨hX⟩ hsmall
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ X :=
    range_subset_of_mem_function he _ (value_mem_range he hn)
  obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ X)
    (fun n ↦ {e ‘ n}) (by definability) (by
      intro n hn
      exact mem_power_iff.mpr (fun x hx ↦ (mem_singleton_iff.mp hx) ▸ hev n hn))
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = {e ‘ n} :=
    value_eq_of_kpair_mem hf ((hgraph n hn _).mpr rfl)
  have hu : ⋃ˢ (range f) = X := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
    · intro x hx
      obtain ⟨n, hnx⟩ := mem_range_iff.mp (hr.symm ▸ hx)
      have hn := (mem_of_mem_functions he hnx).1
      refine mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, ?_⟩
      rw [hv n hn, value_eq_of_kpair_mem he hnx]
      simp
  have hz := hp.1.null_sequence_union hf (by
    intro n hno
    rw [hv n hno]
    exact (hn.2 _ (hev n hno)).2)
  rw [hu, hp.2] at hz
  exact realOne_ne_realZero hz

theorem HasNontrivialProbabilityMeasure.uncountable {κ : V}
    (h : HasNontrivialProbabilityMeasure κ) (hκ : IsCardinal κ) : (ω : V) ∈ κ := by
  have hn : ¬ κ ⊆ (ω : V) := fun hh ↦ h.not_countable (cardLE_of_subset hh)
  letI := hκ.1
  rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := κ) with hh | hh | hh
  · exact hh
  · exact (hn (hh ▸ subset_refl (ω : V))).elim
  · exact (hn (IsOrdinal.ω.transitive _ hh)).elim

theorem IsLeastProbabilityMeasureCardinal.uncountable {κ : V}
    (h : IsLeastProbabilityMeasureCardinal κ) : (ω : V) ∈ κ := h.2.1.uncountable h.1

end LO.FirstOrder.SetTheory
