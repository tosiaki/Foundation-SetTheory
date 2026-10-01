module

public import Foundation.FirstOrder.SetTheory.FilterCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsUltrafilterOn.mem_sequence_union_iff {U X f : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X)
    (hf : f ∈ (℘ X) ^ (ω : V)) :
    ⋃ˢ (range f) ∈ U ↔ ∃ n ∈ (ω : V), f ‘ n ∈ U := by
  have hfX (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ X :=
    mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))
  have huX : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
  constructor
  · intro hu
    by_contra hn
    push_neg at hn
    have hc (n : V) (hnω : n ∈ (ω : V)) : X \ (f ‘ n) ∈ U :=
      (hU.complement_mem_iff (hfX n hnω)).mpr (hn n hnω)
    obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) U
      (fun n ↦ X \ (f ‘ n)) (by definability) hc
    have hv (n : V) (hnω : n ∈ (ω : V)) : g ‘ n = X \ (f ‘ n) :=
      value_eq_of_kpair_mem hg ((hgraph n hnω _).mpr rfl)
    have hi := hσ.2 (range g) (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl (ω : V)) hg)
    have hd : (⋃ˢ (range f)) ∩ intersectionWithin X (range g) = ∅ := by
      apply mem_ext_iff.mpr
      intro x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨hxu, hxi⟩ := mem_inter_iff.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxu
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hnω := (mem_of_mem_functions hf hnA).1
      have hh := (mem_intersectionWithin.mp hxi).2 _ (value_mem_range hg hnω)
      rw [hv n hnω] at hh
      exact (mem_sdiff_iff.mp hh).2 ((value_eq_of_kpair_mem hf hnA).symm ▸ hxA)
    exact hU.1.empty_not_mem (hd ▸ hU.1.inter_mem _ hu _ hi)
  · rintro ⟨n, hn, hnu⟩
    exact hU.1.upward _ hnu _ (subset_sUnion_of_mem (value_mem_range hf hn)) huX

end LO.FirstOrder.SetTheory
