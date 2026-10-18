module

public import Foundation.FirstOrder.SetTheory.OuterMeasureSourceMeasurability
public import Foundation.FirstOrder.SetTheory.ExtendedSeriesAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The outer mass of a covered set is bounded by the covering series. -/
theorem IsOuterMeasureOn.countable_cover_le_sum {ν X f a s E : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), a ‘ n = ν ‘ (f ‘ n))
    (hSum : HasExtendedNonnegativeSum a s) (hE : E ⊆ X)
    (hCover : E ⊆ ⋃ˢ (range f)) : extendedNonnegativeRealLE (ν ‘ E) s := by
  have hUnion : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact (mem_power_iff.mp (range_subset_of_mem_function hf D hD)) x hxD
  exact extendedNonnegativeRealLE_trans
    (hν.2.2.1 E hE _ hUnion hCover) (hν.2.2.2.2 f hf a s ha hVal hSum)

/-- Obtain the internal sequence of outer masses without selecting witnesses. -/
theorem IsOuterMeasureOn.exists_massSeries {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V)) :
    ∃ a ∈ (extendedNonnegativeReals : V) ^ (ω : V), ∃ s,
      HasExtendedNonnegativeSum a s ∧
      ∀ n ∈ (ω : V), a ‘ n = ν ‘ (f ‘ n) := by
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun n ↦ ν ‘ (f ‘ n))
    (Language.DefinableFunction₂.comp (F := value) (.const ν)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0)))
    (fun n hn ↦ hν.value_mem (mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))))
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum ha
  exact ⟨a, ha, s, hs, fun n hn ↦
    value_eq_of_kpair_mem ha ((hag n hn _).mpr rfl)⟩

/-- A split inequality on each source member lifts to every countable
source cover. The localized sets need not themselves belong to the source. -/
theorem IsOuterMeasureOn.cover_split_of_source_split {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X) (hB : ∀ C ∈ B, C ⊆ X)
    (hLocal : ∀ C ∈ B, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) (μ ‘ C))
    {E s : V} (hE : E ⊆ X) (hCost : IsCountableCoverCost μ B E s) :
    extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (E ∩ A)) (ν ‘ (E \ A))) s := by
  obtain ⟨f, hf, hCover, c, hc, hCosts, hSum⟩ := hCost
  have hfB n hn : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) (fun n ↦ (f ‘ n) ∩ A) (by definability) (by
      intro n hn
      exact mem_power_iff.mpr (fun x hx ↦ hB _ (hfB n hn) x (mem_inter_iff.mp hx).1))
  have hgv n hn : g ‘ n = (f ‘ n) ∩ A :=
    value_eq_of_kpair_mem hg ((hgg n hn _).mpr rfl)
  obtain ⟨h, hh, hhg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) (fun n ↦ (f ‘ n) \ A) (by definability) (by
      intro n hn
      exact mem_power_iff.mpr (fun x hx ↦ hB _ (hfB n hn) x (mem_sdiff_iff.mp hx).1))
  have hhv n hn : h ‘ n = (f ‘ n) \ A :=
    value_eq_of_kpair_mem hh ((hhg n hn _).mpr rfl)
  have hInterCover : E ∩ A ⊆ ⋃ˢ (range g) := by
    intro x hx
    obtain ⟨hxE, hxA⟩ := mem_inter_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hCover x hxE)
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    rw [← value_eq_of_kpair_mem hf hnD] at hxD
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
      (hgv n hn).symm ▸ mem_inter_iff.mpr ⟨hxD, hxA⟩⟩
  have hDiffCover : E \ A ⊆ ⋃ˢ (range h) := by
    intro x hx
    obtain ⟨hxE, hxA⟩ := mem_sdiff_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hCover x hxE)
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    rw [← value_eq_of_kpair_mem hf hnD] at hxD
    exact mem_sUnion_iff.mpr ⟨h ‘ n, value_mem_range hh hn,
      (hhv n hn).symm ▸ mem_sdiff_iff.mpr ⟨hxD, hxA⟩⟩
  obtain ⟨a, ha, u, hSu, hVa⟩ := hν.exists_massSeries hg
  obtain ⟨b, hb, v, hSv, hVb⟩ := hν.exists_massSeries hh
  have hLeft := hν.countable_cover_le_sum hg ha hVa hSu
    (fun x hx ↦ hE x (mem_inter_iff.mp hx).1) hInterCover
  have hRight := hν.countable_cover_le_sum hh hb hVb hSv
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1) hDiffCover
  have hCombined := hSu.add_le_of_terms_add_le hSv hSum (by
    intro n hn
    rw [hVa n hn, hVb n hn, hCosts n hn, hgv n hn, hhv n hn]
    exact hLocal _ (hfB n hn))
  exact extendedNonnegativeRealLE_trans
    (extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right hLeft hRight.1)
      (extendedNonnegativeRealLE_add_left hLeft.2.1 hRight)) hCombined

/-- For the cover-infimum outer measure, source-by-source splitting
already proves measurability; no extra choice is used in this implication. -/
theorem IsOuterMeasureOn.measurable_of_source_split {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : ∀ C ∈ B, C ⊆ X) (hA : A ⊆ X)
    (hLocal : ∀ C ∈ B, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) (μ ‘ C)) :
    IsOuterMeasureMeasurable ν X A :=
  hν.measurable_of_cover_split hVal hA
    (fun _ hE _ hCost ↦ hν.cover_split_of_source_split hB hLocal hE hCost)

end LO.FirstOrder.SetTheory
