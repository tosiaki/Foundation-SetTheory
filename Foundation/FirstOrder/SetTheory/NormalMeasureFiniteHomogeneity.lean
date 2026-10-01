module

public import Foundation.FirstOrder.SetTheory.NormalMeasureHomogeneousHelpers
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Each finite arity has a homogeneous member of a normal measure.
Using colorings on all finite subsets makes every shifted coloring total. -/
theorem IsNormalFilterOn.finite_homogeneous_member {U κ C : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) :
    ∀ n ∈ (ω : V), ∀ f ∈ C ^ finiteSubsets κ,
      ∃ H ∈ U, ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c := by
  apply naturalNumber_induction
    (P := fun n ↦ ∀ f ∈ C ^ finiteSubsets κ,
      ∃ H ∈ U, ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c)
    (by definability)
  · intro f hf
    have he : (∅ : V) ∈ finiteSubsets κ := mem_finiteSubsets.mpr
      ⟨empty_subset _, by simpa only [zero_def] using (IsFinite.of_mem_ω (V := V) zero_mem_ω)⟩
    refine ⟨κ, hU.1.space_mem, f ‘ ∅,
      range_subset_of_mem_function hf _ (value_mem_range hf he), ?_⟩
    intro s hs
    have hz : s = ∅ := by
      apply subset_empty_iff_eq_empty.mp
      intro x hx
      obtain ⟨e, he, _⟩ := (mem_subsetsOfCardinality.mp hs).2.le
      obtain ⟨y, hy, _⟩ := exists_of_mem_function he x hx
      exact (not_mem_empty (by simpa only [zero_def] using hy)).elim
    rw [hz]
  · intro n hn ih f hf
    have hshift : ∀ x ∈ κ, ∃ A ∈ U, ∃ c ∈ C,
        ∀ s ∈ subsetsOfCardinality A n, f ‘ (insert x s) = c := by
      intro x hx
      have hins s (hs : s ∈ finiteSubsets κ) : insert x s ∈ finiteSubsets κ := by
        obtain ⟨hsκ, hsfin⟩ := mem_finiteSubsets.mp hs
        exact mem_finiteSubsets.mpr ⟨fun y hy ↦ (mem_insert.mp hy).elim
          (fun he ↦ he.symm ▸ hx) (hsκ y), (IsFinite.singleton x).union hsfin⟩
      obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (finiteSubsets κ) C
        (fun s ↦ f ‘ (insert x s)) (by definability) (fun s hs ↦
          range_subset_of_mem_function hf _ (value_mem_range hf (hins s hs)))
      obtain ⟨A, hA, c, hcC, hhom⟩ := ih g hg
      refine ⟨A, hA, c, hcC, ?_⟩
      intro s hs
      have hsfin := sizedSubsets_subset_finiteSubsets hn
        s (subsetsOfCardinality_mono (hU.1.subset_space A hA) s hs)
      exact (value_eq_of_kpair_mem hg ((hgg s hsfin _).mpr rfl)).symm.trans (hhom s hs)
    obtain ⟨D, hD, hDs⟩ := hAC.select_definable_relation κ U
      (fun x A ↦ ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality A n, f ‘ (insert x s) = c)
      (by definability) hshift
    obtain ⟨q, hq, hqs⟩ := hAC.select_definable_relation κ C
      (fun x c ↦ ∀ s ∈ subsetsOfCardinality (D ‘ x) n, f ‘ (insert x s) = c)
      (by definability) hDs
    obtain ⟨c, hcC, hB⟩ := hU.small_coloring_fiber hc hAC hU.1.space_mem hC hq
    let H := diagonalIntersection D κ ∩ functionLevelSet q κ c
    have hH : H ∈ U := hU.1.inter_mem _ (hN.2.2 D hD) _ hB
    have hHκ := hU.1.subset_space H hH
    refine ⟨H, hH, c, hcC, ?_⟩
    intro t ht
    obtain ⟨htH, htn⟩ := mem_subsetsOfCardinality.mp ht
    obtain ⟨x, hxt, s, hst, hafter, hsn, hts⟩ :=
      finite_ordinal_subset_split_first hκ.1 hn (subset_trans htH hHκ) htn
    have hxH := htH x hxt
    have hxκ := hHκ x hxH
    have hsD : s ⊆ D ‘ x := by
      intro y hy
      have hyH := htH y (hst y hy)
      exact (mem_diagonalIntersection.mp (mem_inter_iff.mp hyH).1).2 x (hafter y hy)
    rw [hts]
    exact (hqs x hxκ s (mem_subsetsOfCardinality.mpr ⟨hsD, hsn⟩)).trans
      (mem_functionLevelSet.mp (mem_inter_iff.mp hxH).2).2

/-- Simultaneous homogeneity for all finite sizes, still on a measure-one set. -/
theorem IsNormalFilterOn.simultaneous_finite_homogeneous_member {U κ C f : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hAC : HasChoice V) (hC : C <# κ)
    (hf : f ∈ C ^ finiteSubsets κ) :
    ∃ H ∈ U, ∀ n ∈ (ω : V), ∃ c ∈ C,
      ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c := by
  obtain ⟨D, hD, hDs⟩ := hAC.select_definable_relation ω U
    (fun n H ↦ ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c)
    (by definability) (fun n hn ↦ hN.finite_homogeneous_member hU hc hκ hAC hC n hn f hf)
  have hle := hAC.range_cardLE hD
  have hwκ := cardLE_of_subset (hκ.1.transitive _ hω)
  have hI := hc.2 (range D) (range_subset_of_mem_function hD)
    ⟨hle.trans hwκ, fun hh ↦ hκ.2 ω hω ⟨hwκ, hh.trans hle⟩⟩
  refine ⟨intersectionWithin κ (range D), hI, ?_⟩
  intro n hn
  obtain ⟨c, hcC, hhom⟩ := hDs n hn
  refine ⟨c, hcC, fun s hs ↦ hhom s (subsetsOfCardinality_mono ?_ s hs)⟩
  exact fun x hx ↦ (mem_intersectionWithin.mp hx).2 _ (value_mem_range hD hn)

end LO.FirstOrder.SetTheory
