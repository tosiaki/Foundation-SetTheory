module

public import Foundation.FirstOrder.SetTheory.RealPlaneFiniteCoverSections
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteProfileBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite indexed-disjoint rectangle union has the exact sum of its
calibrated box volumes. The supplied cost sequence is constrained only
before the finite endpoint; its unused real-valued tail may have either sign.
Zero padding is used for the measure-additivity witness, not imposed on the
supplied sequence. No countable choice or integration identity is needed. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_union_value_eq_volume_partialSum
    {ν a b N c p : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hBoxes : ∀ A ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hVolume : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ i ∈ N, c ‘ i = realBoxVolume (2 : V) (a ‘ i) (b ‘ i)) :
    ν ‘ (realPlaneFiniteRectangleUnion a b N) = p ‘ N := by
  classical
  let F : V → V := fun i ↦ if i ∈ N then realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∨
      (i ∉ N ∧ z = ∅)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (realCoordinateSpace (2 : V))) F hFd (by
      intro i _
      dsimp [F]
      split
      · exact mem_power_iff.mpr (realHalfOpenBox_subset_space _ _ _)
      · exact empty_mem_power _)
  have hVal i hi : f ‘ i = F i :=
    value_eq_of_kpair_mem hf ((hGraph i hi _).mpr rfl)
  have hPrefix : ∀ i ∈ N, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) := by
    intro i hi
    rw [hVal i (IsOrdinal.ω.transitive _ hN _ hi)]
    exact if_pos hi
  have hA i hi : a ‘ i ∈ realCoordinateSpace (2 : V) :=
    range_subset_of_mem_function ha _ (value_mem_range ha hi)
  have hB i hi : b ‘ i ∈ realCoordinateSpace (2 : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb hi)
  have hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (f ‘ i) := by
    intro i hi
    rw [hPrefix i hi]
    exact hBoxes _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨_, hA i hi, _, hB i hi, rfl⟩))
  have hFinite : ∀ i ∈ N, ν ‘ (f ‘ i) ∈ (reals : V) := by
    intro i hi
    rw [hPrefix i hi, hVolume _ (hA i hi) _ (hB i hi)]
    exact realBoxVolume_mem_reals (by simp) (hA i hi) (hB i hi)
  have hDisj : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅ := by
    intro i hi j hj hij
    rw [hPrefix i hi, hPrefix j hj]
    exact hDisjoint i hi j hj hij
  obtain ⟨d, q, hq, hTerms, hMass⟩ :=
    hν.exists_partialSum_of_finite_disjoint_subfamily hf hN hMeas hDisj hFinite (subset_refl N)
  have hUnion : ⋃ˢ (f “ N) = realPlaneFiniteRectangleUnion a b N := by
    ext z
    constructor
    · intro hz
      obtain ⟨A, hAImage, hzA⟩ := mem_sUnion_iff.mp hz
      obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hAImage
      have hzF : z ∈ f ‘ i := (value_eq_of_kpair_mem hf hiA).symm ▸ hzA
      rw [hPrefix i hi] at hzF
      exact mem_realPlaneFiniteRectangleUnion.mpr ⟨i, hi, hzF⟩
    · intro hz
      obtain ⟨i, hi, hzBox⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i (IsOrdinal.ω.transitive _ hN _ hi)
      have hzF : z ∈ f ‘ i := (hPrefix i hi).symm ▸ hzBox
      exact mem_sUnion_iff.mpr ⟨A, mem_image_iff.mpr ⟨i, hi, hiA⟩,
        value_eq_of_kpair_mem hf hiA ▸ hzF⟩
  have hPrefixCosts : ∀ i ∈ N, d ‘ i = c ‘ i := by
    intro i hi
    rw [hTerms i (IsOrdinal.ω.transitive _ hN _ hi), if_pos hi,
      hPrefix i hi, hVolume _ (hA i hi) _ (hB i hi), hCosts i hi]
  have hSum : q ‘ N = p ‘ N := by
    apply realLE_antisymm
    · apply hq.prefix_mono hp hN
      intro i hi
      rw [hPrefixCosts i hi]
      exact realLE_refl
        (range_subset_of_mem_function hp.1 _
          (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
    · apply hp.prefix_mono hq hN
      intro i hi
      rw [hPrefixCosts i hi]
      exact realLE_refl
        (range_subset_of_mem_function hp.1 _
          (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
  exact (hUnion ▸ hMass).symm.trans hSum

end LO.FirstOrder.SetTheory
