module

public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Successive disjoint increments of a finite increasing sequence form a finite
disjoint partition of its final value. Repeated empty increments cause no problem. -/
theorem finite_disjoint_increment_partition {C D N Y : V}
    (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hZero : C ‘ (0 : V) = ∅)
    (hStep : ∀ i ∈ N, C ‘ i ∪ D ‘ i = C ‘ (succ i) ∧ C ‘ i ∩ D ‘ i = ∅) :
    (D “ N) ⊆ Y ∧ IsFinite (D “ N) ∧ ⋃ˢ (D “ N) = C ‘ N ∧
      ∀ A ∈ D “ N, ∀ B ∈ D “ N, A ≠ B → A ∩ B = ∅ := by
  have hPrefix : ∀ j ∈ (ω : V), j ⊆ N → ∀ x,
      x ∈ C ‘ j ↔ ∃ i ∈ j, x ∈ D ‘ i := by
    apply naturalNumber_induction (fun j ↦ j ⊆ N → ∀ x,
      x ∈ C ‘ j ↔ ∃ i ∈ j, x ∈ D ‘ i) (by definability)
    · intro _ x
      rw [hZero]
      constructor
      · intro hx; exact False.elim (not_mem_empty hx)
      · rintro ⟨i, hi, _⟩; exact False.elim (not_mem_empty hi)
    · intro j hj ih hs x
      have hjN := hs j (mem_succ_self j)
      have hsub : j ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [← (hStep j hjN).1, mem_union_iff, ih hsub x]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, mem_succ_iff.mpr (Or.inr hi), hx⟩
        · exact ⟨j, mem_succ_self j, hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases mem_succ_iff.mp hi with he | hi
        · subst i; exact Or.inr hx
        · exact Or.inl ⟨i, hi, hx⟩
  have hIndex : ∀ A ∈ D “ N, ∃ i ∈ N, A = D ‘ i := by
    intro A hA
    obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
    exact ⟨i, hi, (value_eq_of_kpair_mem hD hiA).symm⟩
  refine ⟨image_subset_of_mem_function hD,
    (IsFinite.of_mem_ω hN).image_of_mem_function hD
      (fun i hi ↦ IsOrdinal.ω.transitive _ hN _ hi), ?_, ?_⟩
  · ext x
    rw [hPrefix N hN (subset_refl N) x]
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, rfl⟩ := hIndex A hA
      exact ⟨i, hi, hxA⟩
    · rintro ⟨i, hi, hxi⟩
      obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
      have he := value_eq_of_kpair_mem hD hiy
      exact mem_sUnion_iff.mpr ⟨y, mem_image_iff.mpr ⟨i, hi, hiy⟩, he ▸ hxi⟩
  · intro A hA B hB hne
    obtain ⟨i, hi, rfl⟩ := hIndex A hA
    obtain ⟨j, hj, rfl⟩ := hIndex B hB
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    have hjω := IsOrdinal.ω.transitive _ hN _ hj
    ext x
    constructor
    · intro hx
      obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
      rcases IsOrdinal.ω.trichotomy i hiω j hjω with hij | he | hji
      · have hxC := (hPrefix j hjω ((IsOrdinal.nat hN).transitive _ hj) x).mpr ⟨i, hij, hxi⟩
        have hbad := mem_inter_iff.mpr ⟨hxC, hxj⟩
        rw [(hStep j hj).2] at hbad
        exact False.elim (not_mem_empty hbad)
      · exact False.elim (hne (he ▸ rfl))
      · have hxC := (hPrefix i hiω ((IsOrdinal.nat hN).transitive _ hi) x).mpr ⟨j, hji, hxj⟩
        have hbad := mem_inter_iff.mpr ⟨hxC, hxi⟩
        rw [(hStep i hi).2] at hbad
        exact False.elim (not_mem_empty hbad)
    · intro hx; exact False.elim (not_mem_empty hx)

/-- Distinct increment positions are disjoint, even when both values are empty.
This is stronger than disjointness of distinct members of the image family. -/
theorem finite_disjoint_increment_positions {C D N Y : V}
    (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hZero : C ‘ (0 : V) = ∅)
    (hStep : ∀ i ∈ N, C ‘ i ∪ D ‘ i = C ‘ (succ i) ∧ C ‘ i ∩ D ‘ i = ∅) :
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅ := by
  have hEarlier : ∀ i ∈ N, ∀ j ∈ N, i ∈ j → D ‘ i ⊆ C ‘ j := by
    intro i hi j hj hij
    have hjω := IsOrdinal.ω.transitive _ hN _ hj
    obtain ⟨_, _, hUnion, _⟩ := finite_disjoint_increment_partition hD hjω hZero
      (fun k hk ↦ hStep k ((IsOrdinal.nat hN).transitive _ hj _ hk))
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    have hImage : D ‘ i ∈ D “ j :=
      (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hij, hiy⟩
    intro x hx
    exact hUnion ▸ mem_sUnion_iff.mpr ⟨D ‘ i, hImage, hx⟩
  intro i hi j hj hne
  ext x
  constructor
  · intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rcases IsOrdinal.ω.trichotomy i (IsOrdinal.ω.transitive _ hN _ hi)
      j (IsOrdinal.ω.transitive _ hN _ hj) with hij | he | hji
    · have hbad := mem_inter_iff.mpr ⟨hEarlier i hi j hj hij x hxi, hxj⟩
      rw [(hStep j hj).2] at hbad
      exact False.elim (not_mem_empty hbad)
    · exact False.elim (hne he)
    · have hbad := mem_inter_iff.mpr ⟨hEarlier j hj i hi hji x hxj, hxi⟩
      rw [(hStep i hi).2] at hbad
      exact False.elim (not_mem_empty hbad)
  · intro hx; exact False.elim (not_mem_empty hx)

end LO.FirstOrder.SetTheory
