module

public import Foundation.FirstOrder.SetTheory.StationaryPartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Fixed-cofinality stationary splitting. All κ pieces are stationary,
pairwise disjoint, and their union is the original S, not merely a subset.
AC is explicit for cofinal-sequence selection and pressing down. -/
theorem stationary_fixed_cofinality_splitting (hAC : HasChoice V) {S μ κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hμ : μ ∈ κ) (hS : IsStationaryInOrdinal S κ)
    (hcf : ∀ x ∈ S, cofinality x = μ) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  let T := (S ∩ limitOrdinalsBelow κ) \ succ μ
  have hT : IsStationaryInOrdinal T κ :=
    (hS.inter_club (limitOrdinalsBelow_club hκ hω) hκ hreg hω).above hκ hreg hω hμ
  have htS : T ⊆ S := fun x hx ↦ (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).1
  have hlim (x : V) (hx : x ∈ T) : IsLimitOrdinal x :=
    (mem_sep_iff.mp (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).2).2
  have hAbove (x : V) (hx : x ∈ T) : μ ∈ x := by
    have hn := (mem_sdiff_iff.mp hx).2
    letI := hκ.1.of_mem hμ
    letI := hκ.1.of_mem (hT.2.1 x hx)
    rcases IsOrdinal.mem_trichotomy (α := μ) (β := x) with hm | he | hm
    · exact hm
    · exact (hn (mem_succ_iff.mpr (Or.inl he.symm))).elim
    · exact (hn (mem_succ_iff.mpr (Or.inr hm))).elim
  obtain ⟨C, _, hC⟩ := exists_fixed_cofinal_matrix hAC hκ.1 hT.2.1 hlim (fun x hx ↦ hcf x (htS x hx))
  obtain ⟨i, hi, hTail⟩ := cofinal_matrix_uniform_coordinate hAC hκ hreg hω hμ hT hAbove hC
  have hvx (x : V) (hx : x ∈ T) : (C ‘ x) ‘ i ∈ x :=
    (hC x hx).isCofinal.1 _ (value_mem_range (hC x hx).mem_function hi)
  obtain ⟨g, hg, hSpec⟩ := graph_exists_mem_function_of_definableFunction T κ
    (fun x ↦ (C ‘ x) ‘ i) (by definability)
    (fun x hx ↦ hκ.1.transitive x (hT.2.1 x hx) _ (hvx x hx))
  have hv (x : V) (hx : x ∈ T) : g ‘ x = (C ‘ x) ‘ i :=
    value_eq_of_kpair_mem hg ((hSpec x hx _).mpr rfl)
  have hgr : IsRegressiveOn g T κ := ⟨hg, fun x hx ↦ (hv x hx).symm ▸ hvx x hx⟩
  have hgTail (b : V) (hb : b ∈ κ) : IsStationaryInOrdinal (regressiveTail g T b) κ := by
    have he : cofinalMatrixTail C T i b = regressiveTail g T b := by
      apply mem_ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxt, hh⟩ := mem_cofinalMatrixTail.mp hx
        exact mem_regressiveTail.mpr ⟨hxt, (hv x hxt).symm ▸ hh⟩
      · intro hx
        obtain ⟨hxt, hh⟩ := mem_regressiveTail.mp hx
        exact mem_cofinalMatrixTail.mpr ⟨hxt, hv x hxt ▸ hh⟩
    exact he ▸ hTail b hb
  have hG := stationary_levels_unbounded hAC hκ hreg hω hT.2.1 hgr hgTail
  obtain ⟨F, hF, hStat, hDis⟩ := disjoint_stationary_fibers hκ hreg hω hG
  have hFS : F ∈ (℘ S) ^ κ := mem_function_of_mem_function_of_subset hF
    (fun A hA ↦ mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) htS))
  exact stationary_partition_of_disjoint_family hκ hω hS.2.1 hFS hStat hDis

end LO.FirstOrder.SetTheory
