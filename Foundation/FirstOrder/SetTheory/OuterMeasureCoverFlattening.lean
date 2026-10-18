module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Flatten a sequence of sequences along a specified enumeration of
natural-number pairs. This construction is independent of choice. -/
theorem exists_flattenedSequence {Y F e : V}
    (hF : F ∈ (Y ^ (ω : V)) ^ (ω : V))
    (he : Bijective e (ω : V) ((ω : V) ×ˢ (ω : V))) :
    ∃ f ∈ Y ^ (ω : V), ∀ j ∈ (ω : V),
      f ‘ j = (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)) := by
  have hInto : ∀ j ∈ (ω : V),
      (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)) ∈ Y := by
    intro j hj
    obtain ⟨n, hn, k, hk, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hj))
    rw [hPair, kpair.π₁_kpair, kpair.π₂_kpair]
    have hFn := range_subset_of_mem_function hF _ (value_mem_range hF hn)
    exact range_subset_of_mem_function hFn _ (value_mem_range hFn hk)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) Y (fun j ↦ (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    (by definability) hInto
  exact ⟨f, hf, fun j hj ↦ value_eq_of_kpair_mem hf ((hGraph j hj _).mpr rfl)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Every member of every row occurs in the flattened sequence. -/
theorem flattenedSequence_contains_rows {Y F e f : V}
    (he : Bijective e (ω : V) ((ω : V) ×ˢ (ω : V)))
    (hf : f ∈ Y ^ (ω : V))
    (hVal : ∀ j ∈ (ω : V),
      f ‘ j = (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    {n k : V} (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    (F ‘ n) ‘ k ∈ range f := by
  have hp : ⟨n, k⟩ₖ ∈ range e := he.range_eq.symm ▸ kpair_mem_iff.mpr ⟨hn, hk⟩
  obtain ⟨j, hj⟩ := mem_range_iff.mp hp
  have hjω := (mem_of_mem_functions he.mem_function hj).1
  have hPair := value_eq_of_kpair_mem he.mem_function hj
  have hEq := hVal j hjω
  rw [hPair, kpair.π₁_kpair, kpair.π₂_kpair] at hEq
  exact hEq ▸ value_mem_range hf hjω

theorem flattenedSequence_covers_union {B t F T e f : V}
    (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (ht : t ∈ T ^ (ω : V))
    (he : Bijective e (ω : V) ((ω : V) ×ˢ (ω : V))) (hf : f ∈ B ^ (ω : V))
    (hVal : ∀ j ∈ (ω : V), f ‘ j =
      (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j))) :
    ⋃ˢ (range t) ⊆ ⋃ˢ (range f) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
  have hn : n ∈ (ω : V) := (mem_of_mem_functions ht hnA).1
  have hEq := value_eq_of_kpair_mem ht hnA
  obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCover n hn x (hEq ▸ hxA))
  obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
  have hFn := range_subset_of_mem_function hF _ (value_mem_range hF hn)
  have hk := (mem_of_mem_functions hFn hkC).1
  have hCeq := value_eq_of_kpair_mem hFn hkC
  exact mem_sUnion_iff.mpr ⟨(F ‘ n) ‘ k,
    flattenedSequence_contains_rows he hf hVal hn hk, hCeq ▸ hxC⟩

/-- A countable family of countable covers yields one cover and its full
extended cost. A bound on that cost is deliberately not assumed here. -/
theorem exists_flattenedCountableCoverCost {μ B t F T : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (ht : t ∈ T ^ (ω : V)) :
    ∃ s, IsCountableCoverCost μ B (⋃ˢ (range t)) s := by
  obtain ⟨e, he⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl (ω : V))).symm.exists_bijective
  obtain ⟨f, hf, hVal⟩ := exists_flattenedSequence hF he
  have hUnion := flattenedSequence_covers_union hF hCover ht he hf hVal
  obtain ⟨a, ha, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun k ↦ μ ‘ (f ‘ k))
    (by definability) (fun k hk ↦ range_subset_of_mem_function hμ _
      (value_mem_range hμ (range_subset_of_mem_function hf _ (value_mem_range hf hk))))
  obtain ⟨s, hSum⟩ := exists_extendedNonnegativeSum ha
  exact ⟨s, f, hf, hUnion, a, ha,
    fun k hk ↦ value_eq_of_kpair_mem ha ((hGraph k hk _).mpr rfl), hSum⟩

end LO.FirstOrder.SetTheory
