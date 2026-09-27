module

public import Foundation.FirstOrder.SetTheory.DeltaSystems

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem exists_disjoint_fresh_member (hAC : HasChoice V) {A H : V}
    (hA : ¬ A ≤# (ω : V)) (hFin : ∀ a ∈ A, IsFinite a)
    (hPoints : ∀ x, pointFamily A x ≤# (ω : V)) (hHA : H ⊆ A) (hH : H ≤# (ω : V)) :
    ∃ a ∈ A, a ∉ H ∧ ∀ b ∈ H, a ∩ b = ∅ := by
  have hU := hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _) hH
    (fun a ha ↦ (hFin a (hHA a ha)).cardLE_of_omega_subset (subset_refl _))
  let B := {a ∈ A; ∃ x ∈ ⋃ˢ H, x ∈ a}
  have hB : B ≤# (ω : V) := countable_meeting_family hAC hU hPoints
  have hBad := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _) hH hB
  have hex : ∃ a ∈ A, a ∉ H ∪ B := by
    by_contra hh
    push_neg at hh
    exact hA ((cardLE_of_subset hh).trans hBad)
  obtain ⟨a, ha, hn⟩ := hex
  refine ⟨a, ha, fun hh ↦ hn (mem_union_iff.mpr (Or.inl hh)), ?_⟩
  intro b hb
  apply subset_empty_iff_eq_empty.mp
  intro x hx
  obtain ⟨hxa, hxb⟩ := mem_inter_iff.mp hx
  exact (hn (mem_union_iff.mpr (Or.inr (mem_sep_iff.mpr
    ⟨ha, x, mem_sUnion_iff.mpr ⟨b, hb, hxb⟩, hxa⟩)))).elim

/-- The sparse case of the delta-system lemma, by fresh recursion through omega one. -/
theorem exists_uncountable_disjoint_subfamily (hAC : HasChoice V) {A : V}
    (hA : ¬ A ≤# (ω : V)) (hFin : ∀ a ∈ A, IsFinite a)
    (hPoints : ∀ x, pointFamily A x ≤# (ω : V)) :
    ∃ H, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H ∅ := by
  let κ := hartogs (ω : V)
  have hκ : IsCardinal κ := hartogs_isCardinal _
  let D := subsetsBelowCardinality A κ
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation D A
    (fun H a ↦ a ∉ H ∧ ∀ b ∈ H, a ∩ b = ∅) (by definability) (by
      intro H hH
      have hh := (mem_subsetsBelowCardinality_iff_of_isCardinal hκ).mp hH
      exact exists_disjoint_fresh_member hAC hA hFin hPoints hh.1
        (hAC.cardLE_of_cardLT_hartogs hh.2))
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_cardinal_sequence hAC hκ hg
    (fun H hH ↦ (hgs H hH).1)
  have hPairs i (hi : i ∈ κ) j (hj : j ∈ κ) (hij : i ∈ j) :
      (F ‘ j) ∩ (F ‘ i) = ∅ := by
    obtain ⟨a, _, hia⟩ := exists_of_mem_function hF i hi
    have hm : F ‘ i ∈ (F “ j) := (value_eq_of_kpair_mem hF hia).symm ▸
      mem_image_iff.mpr ⟨i, hij, hia⟩
    rw [(hStep j hj).2]
    exact (hgs _ (hStep j hj).1).2 _ hm
  refine ⟨range F, range_subset_of_mem_function hF, ?_, ?_⟩
  · intro hc
    exact hartogs_not_cardLE (ω : V)
      ((show κ ≤# range F from ⟨F, mem_function_range_of_mem_function hF, hInj⟩).trans hc)
  · intro a ha b hb hab
    obtain ⟨i, hia⟩ := mem_range_iff.mp ha
    obtain ⟨j, hjb⟩ := mem_range_iff.mp hb
    have hi := (mem_of_mem_functions hF hia).1
    have hj := (mem_of_mem_functions hF hjb).1
    have hva := value_eq_of_kpair_mem hF hia
    have hvb := value_eq_of_kpair_mem hF hjb
    rcases hκ.1.trichotomy i hi j hj with hij | he | hji
    · have hh := hPairs i hi j hj hij
      rw [hva, hvb] at hh
      simpa only [inter_comm] using hh
    · exact (hab (hva.symm.trans (he ▸ hvb))).elim
    · have hh := hPairs j hj i hi hji
      simpa only [hva, hvb] using hh

end LO.FirstOrder.SetTheory
