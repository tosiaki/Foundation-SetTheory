module

public import Foundation.FirstOrder.SetTheory.PairProfileHomogeneity
public import Foundation.FirstOrder.SetTheory.WeaklyCompactTreeProperty

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsInaccessible.omega_mem {κ : V} (h : IsInaccessible κ) : (ω : V) ∈ κ := by
  letI := h.1.1.1
  rcases IsOrdinal.subset_iff.mp h.1.2.1 with he | hm
  · exact (h.2.2 he.symm).elim
  · exact hm

theorem IsInaccessible.homogeneous_pairs_of_treeProperty {κ C c : V}
    (h : IsInaccessible κ) (hAC : HasChoice V) (hTP : HasTreeProperty κ)
    (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ IsHomogeneousFor c H 2 := by
  obtain ⟨b, hb, hReal⟩ := hTP.exists_realized_pairProfile h.1 hAC h.2.1 h.omega_mem hC hc
  exact realized_pairProfile_homogeneous h.1.1 hAC h.2.1 h.omega_mem hC hb hReal

/-- The inaccessible tree property implies the pair partition relation for every small color set. -/
theorem IsInaccessible.partitionRelation_pairs_of_treeProperty {κ ν : V}
    (h : IsInaccessible κ) (hAC : HasChoice V) (hTP : HasTreeProperty κ) (hν : ν <# κ) :
    HasPartitionRelation κ κ 2 ν := by
  intro C hC c hc
  exact h.homogeneous_pairs_of_treeProperty hAC hTP
    ⟨hC.trans hν.1, fun hh ↦ hν.2 (hh.trans hC)⟩ hc

/-- The literal partition formulation, with fewer than kappa nonempty blocks. -/
theorem IsInaccessible.homogeneous_pair_block_of_treeProperty {κ P : V}
    (h : IsInaccessible κ) (hAC : HasChoice V) (hTP : HasTreeProperty κ)
    (hP : IsPartitionOn P (subsetsOfCardinality κ 2)) (hSmall : P <# κ) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ ∃ B ∈ P, subsetsOfCardinality H 2 ⊆ B := by
  exact (h.partitionRelation_pairs_of_treeProperty hAC hTP hSmall).homogeneous_block hP
    (CardLE.refl P) (cardLE_of_subset (subset_trans (IsOrdinal.ω.transitive _ two_mem_ω) h.1.2.1))

theorem HasPartitionRelation.symmetric_pairs (hAC : HasChoice V) {κ : V}
    (h : HasPartitionRelation κ κ 2 (2 : V)) : HasAsymmetricPairPartitionRelation κ κ κ := by
  intro R B hp
  obtain ⟨c, hc, hcs⟩ := hAC.select_definable_relation (subsetsOfCardinality κ 2) (2 : V)
    (fun s i ↦ (s ∈ R ∧ i = 0) ∨ (s ∉ R ∧ i = 1)) (by definability) (by
      intro s hs
      by_cases hh : s ∈ R
      · exact ⟨0, by simp, Or.inl ⟨hh, rfl⟩⟩
      · exact ⟨1, by simp, Or.inr ⟨hh, rfl⟩⟩)
  obtain ⟨H, hH, hSize, a, hConst⟩ := h (2 : V) (CardLE.refl _) c hc
  by_cases ha : a = 0
  · refine Or.inl ⟨H, hH, hSize, ?_⟩
    intro s hs
    have hv := hConst s hs
    rcases hcs s (subsetsOfCardinality_mono hH s hs) with ⟨hm, _⟩ | ⟨_, hv1⟩
    · exact hm
    · exact (one_ne_zero (hv1.symm.trans (hv.trans ha))).elim
  · refine Or.inr ⟨H, hH, hSize, ?_⟩
    intro s hs
    have hsq := subsetsOfCardinality_mono hH s hs
    have hn : s ∉ R := by
      rcases hcs s hsq with ⟨_, hv0⟩ | ⟨hn, _⟩
      · exact (ha ((hConst s hs).symm.trans hv0)).elim
      · exact hn
    exact (mem_union_iff.mp (hp.1.symm ▸ hsq)).resolve_left hn

theorem IsInaccessible.isWeaklyCompact_of_treeProperty {κ : V} (h : IsInaccessible κ)
    (hAC : HasChoice V) (hTP : HasTreeProperty κ) : IsWeaklyCompact κ := by
  have hTwo : (2 : V) <# κ := (IsFinite.of_mem_ω two_mem_ω).cardLT_of_omega_subset h.1.2.1
  exact ⟨h.1.1, h.omega_mem,
    (h.partitionRelation_pairs_of_treeProperty hAC hTP hTwo).symmetric_pairs hAC⟩

theorem isWeaklyCompact_iff_inaccessible_treeProperty (hAC : HasChoice V) {κ : V} :
    IsWeaklyCompact κ ↔ IsInaccessible κ ∧ HasTreeProperty κ :=
  ⟨fun h ↦ ⟨h.isInaccessible hAC, h.hasTreeProperty hAC⟩,
    fun h ↦ h.1.isWeaklyCompact_of_treeProperty hAC h.2⟩

end LO.FirstOrder.SetTheory
