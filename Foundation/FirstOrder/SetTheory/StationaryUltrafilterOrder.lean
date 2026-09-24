module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointFunctions
public import Foundation.FirstOrder.SetTheory.NormalFilters
public import Foundation.FirstOrder.SetTheory.UltrafilterExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem exists_stationary_ultrafilter (hAC : HasChoice V) {S μ : V}
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hω : (ω : V) ∈ μ)
    (hS : IsStationaryInOrdinal S μ) :
    ∃ U, IsUltrafilterOn U μ ∧ clubFilter μ ⊆ U ∧ S ∈ U ∧
      ∀ A ∈ U, IsStationaryInOrdinal A μ := by
  letI : V ⊧ₘ* 𝗔𝗖 := models_AC_iff.mpr hAC
  have hF := clubFilter_isFilter hμ hreg hω
  have hn : μ \ S ∉ clubFilter μ := by
    intro h
    obtain ⟨_, C, hC, hSub⟩ := mem_clubFilter.mp h
    obtain ⟨i, hi⟩ := hS.2.2 C hC
    obtain ⟨hiS, hiC⟩ := mem_inter_iff.mp hi
    exact (mem_sdiff_iff.mp (hSub i hiC)).2 hiS
  obtain ⟨U, hU, hSub⟩ := exists_ultrafilter_of_finiteIntersectionProperty
    (show IsNonempty μ from ⟨ω, hω⟩) (S := insert S (clubFilter μ))
    (by
      intro A hA
      rcases mem_insert.mp hA with he | h
      · exact he ▸ hS.2.1
      · exact hF.subset_space A h)
    (hF.insert_hasFiniteIntersectionProperty hn)
  have hClub : clubFilter μ ⊆ U := fun A hA ↦ hSub A (mem_insert.mpr (Or.inr hA))
  refine ⟨U, hU, hClub, hSub S (mem_insert.mpr (Or.inl rfl)), ?_⟩
  intro A hA
  refine ⟨hμ.1, hU.1.subset_space A hA, fun C hC ↦ ?_⟩
  exact hU.1.member_nonempty (hU.1.inter_mem A hA C (hClub C hC.mem_clubFilter))

noncomputable def ordinalComparisonSet (f g S : V) : V :=
  sep S (fun i ↦ f ‘ i ∈ g ‘ i) (by definability)

@[simp] theorem mem_ordinalComparisonSet {f g S i : V} :
    i ∈ ordinalComparisonSet f g S ↔ i ∈ S ∧ f ‘ i ∈ g ‘ i := mem_sep_iff

instance ordinalComparisonSet.definable : ℒₛₑₜ-function₃[V] ordinalComparisonSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f g S ↦ ∀ i, i ∈ A ↔ i ∈ S ∧ f ‘ i ∈ g ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalComparisonSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_ordinalComparisonSet]

theorem ordinalComparisonSet_irrefl {U S μ f : V} (hU : IsFilterOn U μ) :
    ordinalComparisonSet f f S ∉ U := by
  have he : ordinalComparisonSet f f S = ∅ := by
    apply mem_ext
    intro i
    simp only [mem_ordinalComparisonSet, not_mem_empty, iff_false]
    exact fun h ↦ mem_irrefl (f ‘ i) h.2
  exact he.symm ▸ hU.empty_not_mem

theorem ordinalComparisonSet_trans {U S μ f g h : V} (hU : IsFilterOn U μ)
    (hS : S ⊆ μ) (hh : ∀ i ∈ S, IsOrdinal (h ‘ i))
    (hfg : ordinalComparisonSet f g S ∈ U) (hgh : ordinalComparisonSet g h S ∈ U) :
    ordinalComparisonSet f h S ∈ U := by
  apply hU.upward _ (hU.inter_mem _ hfg _ hgh) _ _
    (fun i hi ↦ hS i (mem_ordinalComparisonSet.mp hi).1)
  intro i hi
  obtain ⟨hi1, hi2⟩ := mem_inter_iff.mp hi
  obtain ⟨hiS, hfi⟩ := mem_ordinalComparisonSet.mp hi1
  have hgi := (mem_ordinalComparisonSet.mp hi2).2
  exact mem_ordinalComparisonSet.mpr ⟨hiS, (hh i hiS).transitive _ hgi _ hfi⟩

theorem ordinalComparisonSet_total {U S μ f g : V} (hU : IsUltrafilterOn U μ)
    (ht : ContainsFinalSegments U μ) (hS : S ∈ U)
    (hf : ∀ i ∈ S, IsOrdinal (f ‘ i)) (hg : ∀ i ∈ S, IsOrdinal (g ‘ i))
    (had : AreAlmostDisjointOn f g μ) :
    ordinalComparisonSet f g S ∈ U ∨ ordinalComparisonSet g f S ∈ U := by
  rcases hU.2 (ordinalComparisonSet f g S)
    (fun i hi ↦ hU.1.subset_space S hS i (mem_ordinalComparisonSet.mp hi).1) with h | h
  · exact Or.inl h
  · right
    obtain ⟨β, hβ, hdiff⟩ := had.2.2.2
    have hMeet := hU.1.inter_mem _ (hU.1.inter_mem S hS _ (ht β hβ)) _ h
    apply hU.1.upward _ hMeet _ _
      (fun i hi ↦ hU.1.subset_space S hS i (mem_ordinalComparisonSet.mp hi).1)
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_inter_iff.mp hi
    obtain ⟨hiS, hiTail⟩ := mem_inter_iff.mp hi1
    obtain ⟨hiμ, hiβ⟩ := mem_sdiff_iff.mp hiTail
    have hβi := (ordinal_not_mem_succ_iff (had.1.of_mem hiμ) (had.1.of_mem hβ)).mp hiβ
    letI := hf i hiS
    letI := hg i hiS
    refine mem_ordinalComparisonSet.mpr ⟨hiS, ?_⟩
    rcases IsOrdinal.mem_trichotomy (α := f ‘ i) (β := g ‘ i) with hh | hh | hh
    · exact ((mem_sdiff_iff.mp hi2).2 (mem_ordinalComparisonSet.mpr ⟨hiS, hh⟩)).elim
    · exact (hdiff i hiμ hβi hh).elim
    · exact hh

end LO.FirstOrder.SetTheory
