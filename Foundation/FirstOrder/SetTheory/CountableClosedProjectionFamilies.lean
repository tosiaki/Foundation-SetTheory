module

public import Foundation.FirstOrder.SetTheory.ClosedProjectionUnion
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem isClosedBaireProjection_definable (T : V) :
    ℒₛₑₜ-predicate[V] (IsClosedBaireProjection T) := by
  change ℒₛₑₜ-predicate[V] (fun A ↦ ∃ C,
    IsClosed (binaryProductSpace T (baireSpace : V)) C ∧
    firstProjection C (Topology.space T) (Topology.space (baireSpace : V)) = A)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsClosedBaireProjection.subset_space {T A : V}
    (hA : IsClosedBaireProjection T A) : A ⊆ Topology.space T := by
  obtain ⟨C, _, rfl⟩ := hA
  exact sep_subset

theorem isClosedBaireProjection_empty {T : V} (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T (∅ : V) := by
  apply IsClosed.isClosedBaireProjection (hT := hT)
  refine ⟨empty_subset _, ?_⟩
  have heq : Topology.space T \ (∅ : V) = Topology.space T := by ext x; simp
  rw [heq]
  exact hT.space_mem_topology

theorem isClosedBaireProjection_space {T : V} (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T (Topology.space T) := by
  apply IsClosed.isClosedBaireProjection (hT := hT)
  refine ⟨subset_refl _, ?_⟩
  have heq : Topology.space T \ Topology.space T = (∅ : V) := by ext x; simp [mem_sdiff_iff]
  rw [heq]
  exact hT.empty_mem_topology

/-- Closure for arbitrary countable families, including the empty family. -/
theorem isClosedBaireProjection_sUnion (hCC : HasCountableChoice V) {T H : V}
    (hT : IsTopologicalSpace T) (hc : H ≤# (ω : V))
    (hH : ∀ A ∈ H, IsClosedBaireProjection T A) :
    IsClosedBaireProjection T (⋃ˢ H) := by
  classical
  by_cases hNe : IsNonempty H
  · obtain ⟨e, he, hRange⟩ := exists_surjection_of_cardLE hNe hc
    have hUnion := isClosedBaireProjection_countable_union hCC hT
      (fun n hn ↦ hH _ (range_subset_of_mem_function he _ (value_mem_range he hn)))
    have hEq : {x ∈ Topology.space T; ∃ n ∈ (ω : V), x ∈ e ‘ n} = ⋃ˢ H := by
      ext x
      constructor
      · intro hx
        obtain ⟨_, n, hn, hx⟩ := mem_sep_iff.mp hx
        exact mem_sUnion_iff.mpr ⟨e ‘ n, range_subset_of_mem_function he _ (value_mem_range he hn), hx⟩
      · intro hx
        obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
        have hAr : A ∈ range e := by rwa [hRange]
        obtain ⟨n, hnA⟩ := mem_range_iff.mp hAr
        have hn := (mem_of_mem_functions he hnA).1
        exact mem_sep_iff.mpr ⟨(hH A hA).subset_space x hxA, n, hn,
          by simpa only [value_eq_of_kpair_mem he hnA] using hxA⟩
    exact hEq ▸ hUnion
  · have hEmpty : H = ∅ := by ext x; simp; exact fun hx ↦ hNe ⟨x, hx⟩
    rw [hEmpty]
    simpa using isClosedBaireProjection_empty hT

theorem isClosedBaireProjection_complement_sUnion (hCC : HasCountableChoice V) {T H : V}
    (hT : IsTopologicalSpace T) (hc : H ≤# (ω : V))
    (hH : ∀ A ∈ H, IsClosedBaireProjection T (Topology.space T \ A)) :
    IsClosedBaireProjection T (Topology.space T \ ⋃ˢ H) := by
  classical
  by_cases hNe : IsNonempty H
  · obtain ⟨e, he, hRange⟩ := exists_surjection_of_cardLE hNe hc
    obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
      (ω : V) (℘ (Topology.space T)) (fun n ↦ Topology.space T \ e ‘ n)
      (by definability) (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_sdiff_iff.mp hx).1))
    have hVal : ∀ n ∈ (ω : V), g ‘ n = Topology.space T \ e ‘ n :=
      fun n hn ↦ value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
    have hInter := isClosedBaireProjection_countable_intersection hCC hT (A := g) (by
      intro n hn
      rw [hVal n hn]
      exact hH _ (range_subset_of_mem_function he _ (value_mem_range he hn)))
    have hEq : {x ∈ Topology.space T; ∀ n ∈ (ω : V), x ∈ g ‘ n} =
        Topology.space T \ ⋃ˢ H := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxT, hall⟩ := mem_sep_iff.mp hx
        refine mem_sdiff_iff.mpr ⟨hxT, ?_⟩
        intro hxH
        obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
        have hAr : A ∈ range e := by rwa [hRange]
        obtain ⟨n, hnA⟩ := mem_range_iff.mp hAr
        have hn := (mem_of_mem_functions he hnA).1
        have h := hall n hn
        rw [hVal n hn, value_eq_of_kpair_mem he hnA] at h
        exact (mem_sdiff_iff.mp h).2 hxA
      · intro hx
        obtain ⟨hxT, hxH⟩ := mem_sdiff_iff.mp hx
        refine mem_sep_iff.mpr ⟨hxT, fun n hn ↦ ?_⟩
        rw [hVal n hn]
        exact mem_sdiff_iff.mpr ⟨hxT, fun h ↦ hxH (mem_sUnion_iff.mpr
          ⟨e ‘ n, range_subset_of_mem_function he _ (value_mem_range he hn), h⟩)⟩
    exact hEq ▸ hInter
  · have hEmpty : H = ∅ := by ext x; simp; exact fun hx ↦ hNe ⟨x, hx⟩
    rw [hEmpty]
    have hEq : Topology.space T \ ⋃ˢ (∅ : V) = Topology.space T := by ext x; simp
    rw [hEq]
    exact isClosedBaireProjection_space hT

end LO.FirstOrder.SetTheory
