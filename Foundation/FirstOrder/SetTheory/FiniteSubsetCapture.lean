module

public import Foundation.FirstOrder.SetTheory.InclusionDirected
public import Foundation.FirstOrder.SetTheory.BinarySubsetHull

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem finiteSubsets_mono {A B : V} (hAB : A ⊆ B) : finiteSubsets A ⊆ finiteSubsets B :=
  fun s hs ↦ mem_finiteSubsets.mpr ⟨subset_trans (mem_finiteSubsets.mp hs).1 hAB,
    (mem_finiteSubsets.mp hs).2⟩

/-- A finite subset of a directed union is contained in one member. -/
theorem IsInclusionDirected.captures_finite {H s : V} (hH : IsInclusionDirected H)
    (hs : IsFinite s) (hsU : s ⊆ ⋃ˢ H) : ∃ a ∈ H, s ⊆ a := by
  have h := finiteSet_induction (P := fun s : V ↦ s ⊆ ⋃ˢ H → ∃ a ∈ H, s ⊆ a)
    (by definability) (by
      intro _
      obtain ⟨a, ha⟩ := hH.1
      exact ⟨a, ha, empty_subset a⟩) (by
      intro x s ih hsub
      obtain ⟨a, ha, hsa⟩ := ih (fun y hy ↦ hsub y (mem_insert.mpr (Or.inr hy)))
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp (hsub x (mem_insert.mpr (Or.inl rfl)))
      obtain ⟨c, hc, hac, hbc⟩ := hH.2 a ha b hb
      refine ⟨c, hc, fun y hy ↦ ?_⟩
      rcases mem_insert.mp hy with he | hy
      · exact he.symm ▸ hbc x hxb
      · exact hac y (hsa y hy)) hs
  exact h hsU

theorem IsSubsetIncreasingFunction.range_directed {g α Y : V}
    (hg : IsSubsetIncreasingFunction g α Y) (hα : IsOrdinal α) (hne : α ≠ ∅) :
    IsInclusionDirected (range g) := by
  obtain ⟨n, hn⟩ := ne_empty_iff_isNonempty.mp hne
  refine ⟨⟨g ‘ n, value_mem_range hg.1 hn⟩, fun a ha b hb ↦ ?_⟩
  obtain ⟨i, hia⟩ := mem_range_iff.mp ha
  obtain ⟨j, hjb⟩ := mem_range_iff.mp hb
  have hi := (mem_of_mem_functions hg.1 hia).1
  have hj := (mem_of_mem_functions hg.1 hjb).1
  have hia' := value_eq_of_kpair_mem hg.1 hia
  have hjb' := value_eq_of_kpair_mem hg.1 hjb
  letI := hα.of_mem hi
  letI := hα.of_mem hj
  rcases IsOrdinal.subset_or_supset (α := i) (β := j) with h | h
  · exact ⟨b, hb, by simpa only [hia', hjb'] using hg.mono hα hi hj h, subset_refl b⟩
  · exact ⟨a, ha, subset_refl a, by simpa only [hia', hjb'] using hg.mono hα hj hi h⟩

theorem HasChoice.finiteSubsets_cardLT (hAC : HasChoice V) {a κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (ha : a <# κ) : finiteSubsets a <# κ := by
  by_cases hFin : IsFinite a
  · have hFin' : IsFinite (finiteSubsets a) := IsFinite.of_subset
      (fun s hs ↦ mem_power_iff.mpr (mem_finiteSubsets.mp hs).1) hFin.power
    exact ⟨hFin'.cardLE_of_omega_subset (hκ.1.transitive _ hω),
      hFin'.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  · have hc := hAC.card_spec a
    have he := (hAC.finiteSubsets_cardEQ_of_cardEQ hc.1
      (hAC.omega_subset_card_of_infinite hFin) hc.2.symm).trans hc.2
    exact ⟨he.le.trans ha.1, fun h ↦ ha.2 (h.trans he.le)⟩

end LO.FirstOrder.SetTheory
