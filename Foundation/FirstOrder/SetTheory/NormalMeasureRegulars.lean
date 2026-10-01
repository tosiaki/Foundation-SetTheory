module

public import Foundation.FirstOrder.SetTheory.NormalMeasureCofinality
public import Foundation.FirstOrder.SetTheory.Mahlo

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsUltrafilterOn.containsFinalSegments_of_cardinalComplete {U κ : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) : ContainsFinalSegments U κ := by
  intro i hi
  have hsi := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hi
  have hs := hκ.1.transitive _ hsi
  have hle := cardLE_of_subset hs
  exact hU.small_complement_mem hc hnp hAC hs
    ⟨hle, fun hh ↦ hκ.2 _ hsi ⟨hle, hh⟩⟩

/-- A normal nonprincipal kappa-complete ultrafilter concentrates on regular cardinals. -/
theorem IsNormalFilterOn.regularCardinals_mem {U κ : V}
    (hn : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hnp : ¬ IsPrincipalFilterOn U κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) :
    regularCardinalsBelow κ ∈ U := by
  have ht := hU.containsFinalSegments_of_cardinalComplete hc hnp hκ hω hAC
  have hlimU := hn.limitOrdinals_mem ht (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω)
  by_contra hnot
  have hcomp := (hU.complement_mem_iff
    (show regularCardinalsBelow κ ⊆ κ from sep_subset)).mpr hnot
  let S := limitOrdinalsBelow κ ∩ (κ \ regularCardinalsBelow κ)
  have hS : S ∈ U := hU.1.inter_mem _ hlimU _ hcomp
  have hSκ := hU.1.subset_space S hS
  have hlim x (hx : x ∈ S) : IsLimitOrdinal x :=
    (mem_limitOrdinalsBelow.mp (mem_inter_iff.mp hx).1).2
  have hcf x (hx : x ∈ S) : cofinality x ∈ x := by
    have hcard := cofinality_isCardinal_of_isLimitOrdinal (hlim x hx)
    letI := hcard.1
    letI := (hlim x hx).1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal (hlim x hx)) with he | hm
    · exact ((mem_sdiff_iff.mp (mem_inter_iff.mp hx).2).2
        (mem_regularCardinalsBelow.mpr ⟨hSκ x hx, he ▸ hcard, he⟩)).elim
    · exact hm
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction S κ
    cofinality (by definability) (fun x hx ↦ hκ.1.transitive x (hSκ x hx) _ (hcf x hx))
  have hgv x (hx : x ∈ S) : g ‘ x = cofinality x :=
    value_eq_of_kpair_mem hg ((hgg x hx _).mpr rfl)
  obtain ⟨μ, hμ, hT⟩ := hn.pressingDown_ultrafilter hU hS
    ⟨hg, fun x hx ↦ (hgv x hx).symm ▸ hcf x hx⟩
  let T := functionLevelSet g S μ
  have hTS : T ⊆ S := sep_subset
  have hTcf x (hx : x ∈ T) : cofinality x = μ :=
    (hgv x (hTS x hx)).symm.trans (mem_functionLevelSet.mp hx).2
  obtain ⟨F, hF, hFc⟩ := exists_fixed_cofinal_matrix hAC hκ.1 (subset_trans hTS hSκ)
    (fun x hx ↦ hlim x (hTS x hx)) hTcf
  exact hn.no_fixed_cofinal_matrix hU hc hnp hκ hAC hμ hT hF hFc

theorem IsNormalFilterOn.member_stationary {U κ A : V}
    (hn : IsNormalFilterOn U κ) (ht : ContainsFinalSegments U κ)
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hA : A ∈ U) : IsStationaryInOrdinal A κ := by
  refine ⟨hκ.1, hn.2.1.subset_space A hA, ?_⟩
  intro C hC
  exact hn.2.1.member_nonempty (hn.2.1.inter_mem _ hA _ (hn.club_mem ht hκ hr hω hC))

end LO.FirstOrder.SetTheory
