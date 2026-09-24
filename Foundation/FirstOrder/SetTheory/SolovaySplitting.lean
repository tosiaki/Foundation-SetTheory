module

public import Foundation.FirstOrder.SetTheory.NonreflectingNormalMatrix
public import Foundation.FirstOrder.SetTheory.RegressiveCofinalitySplitting
public import Foundation.FirstOrder.SetTheory.StationaryNonreflection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extend a stationary partition of a subset by absorbing the leftover points. -/
theorem IsStationaryPartitionOn.extend {P T S κ : V} (hP : IsStationaryPartitionOn P T κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hTS : T ⊆ S) (hS : S ⊆ κ) :
    ∃ Q, IsStationaryPartitionOn Q S κ := by
  have hPS : P ∈ (℘ S) ^ κ := mem_function_of_mem_function_of_subset hP.1
    (fun A hA ↦ mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) hTS))
  exact stationary_partition_of_disjoint_family hκ hω hS hPS hP.2.1 hP.2.2.1

theorem stationary_regular_nonreflecting_splitting (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ)
    (hReg : ∀ α ∈ S, IsCardinal α ∧ IsRegular α ∧ (ω : V) ∈ α)
    (hNon : ∀ α ∈ S, ¬ IsStationaryInOrdinal (S ∩ α) α) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  obtain ⟨F, _, hF⟩ := exists_nonreflecting_normal_matrix hAC hκ.1 hS.2.1 hReg hNon
  have hLim (α : V) (hα : α ∈ S) : IsLimitOrdinal α :=
    isLimitOrdinal_of_isCardinal_of_ω_subset (hReg α hα).1
      ((hReg α hα).1.1.transitive _ (hReg α hα).2.2)
  obtain ⟨i, hi, hTail⟩ := normal_matrix_uniform_coordinate hAC hκ hreg hω hS hLim hF
  let T := S \ succ i
  have htS : T ⊆ S := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hiX (x : V) (hx : x ∈ T) : i ∈ x :=
    (ordinal_not_mem_succ_iff (hκ.1.of_mem (hS.2.1 x (htS x hx))) (hκ.1.of_mem hi)).mp
      (mem_sdiff_iff.mp hx).2
  obtain ⟨g, hg, hSpec⟩ := graph_exists_mem_function_of_definableFunction T κ
    (fun x ↦ (F ‘ x) ‘ i) (by definability)
    (fun x hx ↦ hκ.1.transitive x (hS.2.1 x (htS x hx)) _ ((hF x (htS x hx)).value_mem (hiX x hx)))
  have hv (x : V) (hx : x ∈ T) : g ‘ x = (F ‘ x) ‘ i :=
    value_eq_of_kpair_mem hg ((hSpec x hx _).mpr rfl)
  have hgr : IsRegressiveOn g T κ := ⟨hg, fun x hx ↦ (hv x hx).symm ▸
    (hF x (htS x hx)).value_mem (hiX x hx)⟩
  have hgt (b : V) (hb : b ∈ κ) : IsStationaryInOrdinal (regressiveTail g T b) κ := by
    apply (hTail b hb).mono
    · intro x hx
      obtain ⟨hxs, hix, hbv⟩ := mem_normalMatrixTail.mp hx
      have hxt : x ∈ T := mem_sdiff_iff.mpr ⟨hxs,
        (ordinal_not_mem_succ_iff (hκ.1.of_mem (hS.2.1 x hxs)) (hκ.1.of_mem hi)).mpr hix⟩
      exact mem_regressiveTail.mpr ⟨hxt, (hv x hxt).symm ▸ hbv⟩
    · exact fun x hx ↦ hS.2.1 x (htS x (mem_regressiveTail.mp hx).1)
  have hG := stationary_levels_unbounded hAC hκ hreg hω (subset_trans htS hS.2.1) hgr hgt
  obtain ⟨P, hP, hStat, hDis⟩ := disjoint_stationary_fibers hκ hreg hω hG
  have hPS : P ∈ (℘ S) ^ κ := mem_function_of_mem_function_of_subset hP
    (fun A hA ↦ mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) htS))
  exact stationary_partition_of_disjoint_family hκ hω hS.2.1 hPS hStat hDis

/-- Solovay's stationary splitting theorem, with object-level AC explicit.
Every stationary subset of a regular uncountable cardinal is the disjoint
union of κ stationary sets. No claim is made here for singular cardinals. -/
theorem stationary_splitting (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) : ∃ P, IsStationaryPartitionOn P S κ := by
  let B := (S ∩ limitOrdinalsBelow κ) \ succ (ω : V)
  have hB : IsStationaryInOrdinal B κ :=
    (hS.inter_club (limitOrdinalsBelow_club hκ hω) hκ hreg hω).above hκ hreg hω hω
  have hBS : B ⊆ S := fun x hx ↦ (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).1
  have hLim (x : V) (hx : x ∈ B) : IsLimitOrdinal x :=
    (mem_limitOrdinalsBelow.mp (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).2).2
  have hAbove (x : V) (hx : x ∈ B) : (ω : V) ∈ x :=
    (ordinal_not_mem_succ_iff (hLim x hx).1 (show IsOrdinal (ω : V) from inferInstance)).mp
      (mem_sdiff_iff.mp hx).2
  let A := sep B (fun x ↦ cofinality x ∈ x) (by definability)
  have hAB : A ⊆ B := sep_subset
  by_cases hA : IsStationaryInOrdinal A κ
  · obtain ⟨P, hP⟩ := stationary_regressive_cofinality_splitting hAC hκ hreg hω hA
      (fun x hx ↦ (mem_sep_iff.mp hx).2)
    exact hP.extend hκ hω (subset_trans hAB hBS) hS.2.1
  · have hANS := (nonstationary_iff_not_stationary hκ.1 (subset_trans hAB hB.2.1)).mpr hA
    let R := B \ A
    have hR : IsStationaryInOrdinal R κ := hB.sdiff_nonstationary hANS hκ hreg hω
    have hRB : R ⊆ B := fun x hx ↦ (mem_sdiff_iff.mp hx).1
    have hSelf (x : V) (hx : x ∈ R) : cofinality x = x := by
      letI := (hLim x (hRB x hx)).1
      letI := (cofinality_isCardinal_of_isLimitOrdinal (hLim x (hRB x hx))).1
      rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal (hLim x (hRB x hx))) with he | hm
      · exact he
      · exact ((mem_sdiff_iff.mp hx).2 (mem_sep_iff.mpr ⟨hRB x hx, hm⟩)).elim
    let T := nonreflectionPoints R κ
    have hT : IsStationaryInOrdinal T κ := stationary_self_cofinality_nonreflection hκ hreg hω hR hSelf
    have hTR : T ⊆ R := fun x hx ↦ (mem_nonreflectionPoints.mp hx).2.1
    have hRegT (x : V) (hx : x ∈ T) : IsCardinal x ∧ IsRegular x ∧ (ω : V) ∈ x :=
      ⟨hSelf x (hTR x hx) ▸ cofinality_isCardinal_of_isLimitOrdinal (hLim x (hRB x (hTR x hx))),
        hSelf x (hTR x hx), hAbove x (hRB x (hTR x hx))⟩
    have hNonT (x : V) (hx : x ∈ T) : ¬ IsStationaryInOrdinal (T ∩ x) x := by
      intro hs
      apply (mem_nonreflectionPoints.mp hx).2.2
      exact hs.mono (fun y hy ↦ mem_inter_iff.mpr
        ⟨hTR y (mem_inter_iff.mp hy).1, (mem_inter_iff.mp hy).2⟩)
        (fun y hy ↦ (mem_inter_iff.mp hy).2)
    obtain ⟨P, hP⟩ := stationary_regular_nonreflecting_splitting hAC hκ hreg hω hT hRegT hNonT
    exact hP.extend hκ hω (subset_trans hTR (subset_trans hRB hBS)) hS.2.1

end LO.FirstOrder.SetTheory
