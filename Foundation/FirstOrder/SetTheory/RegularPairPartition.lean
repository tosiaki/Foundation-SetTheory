module

public import Foundation.FirstOrder.SetTheory.AsymmetricPairPartition
public import Foundation.FirstOrder.SetTheory.FreshOrdinalSequence
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction
public import Foundation.FirstOrder.SetTheory.SingularPowerPlateau

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The small-union bound for every infinite regular cardinal, including ω. -/
theorem HasChoice.sUnion_cardLT_of_infinite_regular (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hH : H <# κ) (hSmall : ∀ A ∈ H, A <# κ) : ⋃ˢ H <# κ := by
  letI := hκ.1
  rcases IsOrdinal.subset_iff.mp hω with he | hω
  · subst κ
    have hFin {X : V} (hX : X <# (ω : V)) : IsFinite X := by
      obtain ⟨n,hn,e,he⟩ := exists_small_ordinal_enumeration isCardinal_ω.1 hX
      exact ⟨n,hn,(CardEQ.of_bijective he).symm⟩
    have hu := (hFin hH).sUnion (fun A hA ↦ hFin (hSmall A hA))
    exact ⟨hu.cardLE_of_omega_subset (subset_refl _),
      hu.not_cardLE_of_omega_subset (subset_refl _)⟩
  · exact hAC.sUnion_cardLT_of_regular hκ hr hω hH hSmall

/-- A small history can be extended upwards in the first color when all
forward second-color neighborhoods are small and the ambient cardinal is regular. -/
theorem exists_first_color_extension_of_regular (hAC : HasChoice V) {κ R B A T : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hSmall : ∀ y ∈ A, forwardPairNeighbors B A y <# κ)
    (hT : T ⊆ A) (hTs : T <# κ) :
    ∃ x ∈ A, ∀ y ∈ T, y ∈ x ∧ insert y ({x} : V) ∈ R := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  let bad : V → V := fun y ↦ succ y ∪ forwardPairNeighbors B A y
  have hbad y (hy : y ∈ T) : bad y <# κ := by
    have hs := hLim.succ_mem (hA _ (hT _ hy))
    have hle := cardLE_of_subset (hκ.1.transitive _ hs)
    exact hAC.union_cardLT hω ⟨hle,fun h ↦ hκ.2 _ hs ⟨hle,h⟩⟩ (hSmall y (hT y hy))
  obtain ⟨b,hb,hGraph⟩ := graph_exists_mem_function_of_definableFunction T (℘ κ)
    bad (by unfold bad; definability) (by
      intro y hy
      apply mem_power_iff.mpr
      intro z hz
      rcases mem_union_iff.mp hz with hz | hz
      · exact hκ.1.transitive _ (hLim.succ_mem (hA _ (hT _ hy))) _ hz
      · exact hA _ (mem_forwardPairNeighbors.mp hz).1)
  have hRange : range b <# κ := ⟨(hAC.range_cardLE hb).trans hTs.1,
    fun h ↦ hTs.2 (h.trans (hAC.range_cardLE hb))⟩
  have hEach : ∀ D ∈ range b, D <# κ := by
    intro D hD
    obtain ⟨y,hyD⟩ := mem_range_iff.mp hD
    have hy := (mem_of_mem_functions hb hyD).1
    exact ((hGraph y hy D).mp hyD).symm ▸ hbad y hy
  have hUnion := hAC.sUnion_cardLT_of_infinite_regular hκ hr hω hRange hEach
  have hExists : ∃ x ∈ A, x ∉ ⋃ˢ range b := by
    by_contra hn
    push_neg at hn
    exact hUnion.2 (hSize.ge.trans (cardLE_of_subset hn))
  obtain ⟨x,hx,hxBad⟩ := hExists
  refine ⟨x,hx,fun y hy ↦ ?_⟩
  have hNot : x ∉ bad y := fun h ↦ hxBad (mem_sUnion_iff.mpr
    ⟨bad y,mem_range_of_kpair_mem ((hGraph y hy _).mpr rfl),h⟩)
  have hNotSucc : x ∉ succ y := fun h ↦ hNot (mem_union_iff.mpr (Or.inl h))
  have hyx : y ∈ x := by
    letI := hκ.1.of_mem (hA _ (hT _ hy))
    letI := hκ.1.of_mem (hA _ hx)
    rcases IsOrdinal.mem_trichotomy (α := y) (β := x) with h | he | h
    · exact h
    · exact False.elim (hNotSucc (he ▸ mem_succ_self y))
    · exact False.elim (hNotSucc (mem_succ_iff.mpr (Or.inr h)))
  have hNotB : insert y ({x} : V) ∉ B := fun h ↦ hNot
    (mem_union_iff.mpr (Or.inr (mem_forwardPairNeighbors.mpr ⟨hx,hyx,h⟩)))
  have hPair : insert y ({x} : V) ∈ subsetsOfCardinality κ 2 :=
    pair_mem_subsetsOfCardinality_two (hA _ (hT _ hy)) (hA _ hx)
      (fun he ↦ mem_irrefl x (he ▸ hyx))
  rw [← hPart.1] at hPair
  exact ⟨hyx,(mem_union_iff.mp hPair).resolve_right hNotB⟩

/-- The sparse branch of the asymmetric pair theorem for infinite regular κ. -/
theorem exists_large_first_color_of_regular (hAC : HasChoice V) {κ R B A : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hSmall : ∀ y ∈ A, forwardPairNeighbors B A y <# κ) :
    ∃ H, H ⊆ A ∧ H ≋ κ ∧ subsetsOfCardinality H 2 ⊆ R := by
  let D := subsetsBelowCardinality A κ
  obtain ⟨g,hg,hgSpec⟩ := hAC.select_definable_relation D A
    (fun T x ↦ ∀ y ∈ T, y ∈ x ∧ insert y ({x} : V) ∈ R) (by definability) (by
      intro T hT
      have ht := (mem_subsetsBelowCardinality_iff_of_isCardinal hκ).mp hT
      exact exists_first_color_extension_of_regular hAC hκ hr hω hPart hA hSize hSmall ht.1 ht.2)
  obtain ⟨F,hF,hInj,hSpec⟩ := exists_fresh_cardinal_sequence hAC hκ hg (by
    intro T hT hx
    exact mem_irrefl _ (hgSpec T hT _ hx).1)
  have hPairs i (hi : i ∈ κ) j (hj : j ∈ κ) (hij : i ∈ j) :
      insert (F ‘ i) ({F ‘ j} : V) ∈ R := by
    obtain ⟨x,hx,hix⟩ := exists_of_mem_function hF i hi
    have hiImage : F ‘ i ∈ (F “ j) := (value_eq_of_kpair_mem hF hix).symm ▸
      mem_image_iff.mpr ⟨i,hij,hix⟩
    rw [(hSpec j hj).2]
    exact (hgSpec _ (hSpec j hj).1 _ hiImage).2
  exact ⟨range F,range_subset_of_mem_function hF,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hF,hInj,rfl⟩).symm,
    pair_homogeneous_range hκ.1 hF hPairs⟩

/-- Every infinite regular cardinal satisfies κ -> (κ,ω)^2 under AC. -/
theorem HasChoice.asymmetric_pair_partition_of_regular (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    HasAsymmetricPairPartitionRelation κ κ (ω : V) := by
  intro R B hPart
  rcases omega_homogeneous_or_small_forward_neighborhoods hAC κ B with hBlue | ⟨A,hA,hSize,hSmall⟩
  · exact Or.inr hBlue
  · obtain ⟨H,hH,hSizeH,hRed⟩ := exists_large_first_color_of_regular hAC hκ hr hω hPart hA hSize hSmall
    exact Or.inl ⟨H,subset_trans hH hA,hSizeH,hRed⟩

/-- The countable instance, with regularity discharged. -/
theorem HasChoice.asymmetric_pair_partition_omega (hAC : HasChoice V) :
    HasAsymmetricPairPartitionRelation (ω : V) ω ω := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (isCardinal_ω (V := V)) (subset_refl _)
  have hr : IsRegular (ω : V) := subset_antisymm
    (cofinality_subset_of_isLimitOrdinal hl)
    (omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hl))
  exact hAC.asymmetric_pair_partition_of_regular isCardinal_ω hr (subset_refl _)

/-- In particular, every infinite successor cardinal satisfies the relation. -/
theorem HasChoice.asymmetric_pair_partition_successor (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    HasAsymmetricPairPartitionRelation (hartogs κ) (hartogs κ) (ω : V) := by
  have hs := hartogs_least_cardinal_above_of_isCardinal hκ
  exact hAC.asymmetric_pair_partition_of_regular hs.1 (hAC.hartogs_isRegular hκ hω)
    (subset_trans hω (hs.1.1.transitive _ hs.2.1))

end LO.FirstOrder.SetTheory
