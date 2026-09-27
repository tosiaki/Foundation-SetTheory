module

public import Foundation.FirstOrder.SetTheory.EndHomogeneousSequence
public import Foundation.FirstOrder.SetTheory.FiniteSubsetTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply an r-ary partition relation to the trace coloring of an
end-homogeneous sequence, obtaining homogeneity for the original coloring. -/
theorem endHomogeneous_partition_transfer {F θ M X C c z r μ ν : V}
    (hθ : IsOrdinal θ) (hr : r ∈ (ω : V)) (hF : F ∈ M ^ θ) (hInj : Injective F)
    (hMX : M ⊆ X) (hz : z ∈ X) (hzM : z ∉ M)
    (hc : c ∈ C ^ subsetsOfCardinality X (succ r))
    (hEnd : IsEndHomogeneousSequence F θ r c z)
    (hArrow : HasPartitionRelation θ μ r ν) (hC : C ≤# ν) :
    ∃ H, H ⊆ X ∧ H ≋ μ ∧ IsHomogeneousFor c H (succ r) := by
  have hImage {u : V} (hu : u ∈ subsetsOfCardinality θ r) :
      (F “ u) ∈ subsetsOfCardinality M r := by
    have hh := mem_subsetsOfCardinality.mp hu
    exact mem_subsetsOfCardinality.mpr ⟨image_subset_of_mem_function hF,
      (image_cardEQ_of_injective hF hInj hh.1).trans hh.2⟩
  obtain ⟨d,hd,hGraph⟩ := graph_exists_mem_function_of_definableFunction (subsetsOfCardinality θ r) C
    (fun u ↦ c ‘ (insert z (F “ u))) (by definability) (fun u hu ↦
      range_subset_of_mem_function hc _ (value_mem_range hc
        (insert_mem_sizedSubsets hMX hz hzM (hImage hu))))
  have hdValue u (hu : u ∈ subsetsOfCardinality θ r) : d ‘ u = c ‘ (insert z (F “ u)) :=
    value_eq_of_kpair_mem hd ((hGraph u hu _).mpr rfl)
  obtain ⟨I,hI,hSize,γ,hHom⟩ := hArrow C hC d hd
  refine ⟨F “ I,subset_trans (image_subset_of_mem_function hF) hMX,
    (image_cardEQ_of_injective hF hInj hI).trans hSize,γ,fun q hq ↦ ?_⟩
  have hqs := mem_subsetsOfCardinality.mp hq
  obtain ⟨a,haI,haq,haSize⟩ := exists_subset_preimage_of_injective hF hInj hqs.1
  have haθ := subset_trans haI hI
  obtain ⟨m,hm,s,hsa,hsm,hsSize,has⟩ := finite_ordinal_subset_split_last hθ hr haθ (haSize.trans hqs.2)
  have hmθ := haθ m hm
  have hsθ := subset_trans hsa haθ
  have hsI : s ∈ subsetsOfCardinality I r := mem_subsetsOfCardinality.mpr ⟨subset_trans hsa haI,hsSize⟩
  have hsImage : (F “ s) ∈ subsetsOfCardinality (F “ m) r :=
    mem_subsetsOfCardinality.mpr ⟨image_mono hsm,(image_cardEQ_of_injective hF hInj hsθ).trans hsSize⟩
  have hEq : q = insert (F ‘ m) (F “ s) := by
    rw [← haq,has,image_insert_of_mem_function hF hmθ]
  rw [hEq]
  exact (hEnd m hmθ _ hsImage).trans
    ((hdValue s (subsetsOfCardinality_mono hI _ hsI)).symm.trans (hHom s hsI))

/-- The finite-arity successor transfer underlying the finite beth theorem. -/
theorem HasPartitionRelation.power_successor (hAC : HasChoice V) {κ μ r ν : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hr : r ∈ (ω : V)) (hν : ν ≤# κ)
    (hArrow : HasPartitionRelation (hartogs κ) μ r ν) :
    HasPartitionRelation (hartogs (card (℘ κ))) μ (succ r) ν := by
  classical
  intro C hC c hc
  have hSize := hAC.card_spec (℘ κ)
  have hAmbient := hartogs_least_cardinal_above_of_isCardinal hSize.1
  have hSeed : card (℘ κ) ⊆ hartogs (card (℘ κ)) := hAmbient.1.1.transitive _ hAmbient.2.1
  obtain ⟨M,_hSeedM,hMX,hME,hClosed⟩ := exists_finitePattern_closed_superset hAC hκ hωκ
    hSeed hSize.2 (hC.trans hν) hr (c := c)
  have hOutside : ∃ z ∈ hartogs (card (℘ κ)), z ∉ M := by
    by_contra hn
    have hSub : hartogs (card (℘ κ)) ⊆ M := by
      intro z hz
      by_contra hzM
      exact hn ⟨z,hz,hzM⟩
    exact hartogs_not_cardLE (card (℘ κ)) ((cardLE_of_subset hSub).trans (hME.le.trans hSize.2.ge))
  obtain ⟨z,hz,hzM⟩ := hOutside
  obtain ⟨F,hF,hInj,hEnd⟩ := exists_endHomogeneous_sequence_of_closed hAC hκ hMX hClosed hc hz hzM
  exact endHomogeneous_partition_transfer (hartogs_isOrdinal κ) hr hF hInj hMX hz hzM hc hEnd hArrow hC

end LO.FirstOrder.SetTheory
