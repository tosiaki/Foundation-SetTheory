module

public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteSplitBounds
public import Foundation.FirstOrder.SetTheory.OuterMeasureLocalizedCovers
public import Foundation.FirstOrder.SetTheory.SemiringSplitPartitions
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite-partition additivity on a semiring evaluates only a source
member and its finite disjoint partition. No intermediate union is used. -/
def IsExtendedFinitePartitionAdditiveOn (μ B : V) : Prop :=
  μ ‘ (∅ : V) = realZero ∧ ∀ C ∈ B, ∀ H, H ⊆ B → IsFinite H →
    ⋃ˢ H = C → (∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅) →
      HasIndexedExtendedSum (μ ↾ H) H (μ ‘ C)

instance IsExtendedFinitePartitionAdditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedFinitePartitionAdditiveOn := by
  unfold IsExtendedFinitePartitionAdditiveOn realZero
  definability

/-- A finite partition lying wholly on either side of a set bounds the
two localized masses by its indexed sum. -/
theorem IsOuterMeasureOn.split_le_finitePartitionSum {ν X A H C m s : V}
    (hν : IsOuterMeasureOn ν X) (hHX : ∀ D ∈ H, D ⊆ X)
    (hFinite : IsFinite H) (hUnion : ⋃ˢ H = C)
    (hSide : ∀ D ∈ H, D ⊆ A ∨ ∀ x ∈ D, x ∉ A)
    (hSum : HasIndexedExtendedSum m H s)
    (hMass : ∀ D ∈ H, m ‘ D = ν ‘ D) :
    extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) s := by
  classical
  obtain ⟨N, hN, hCard⟩ := hFinite
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  let F : V → V := fun i ↦ if i ∈ N then e ‘ i else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y i ↦
      (i ∈ N ∧ y = e ‘ i) ∨ (i ∉ N ∧ y = ∅)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]; split_ifs <;> simp_all
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) F hFd (by
      intro i _
      apply mem_power_iff.mpr
      dsimp [F]; split_ifs with hi
      · exact hHX _ (range_subset_of_mem_function he.mem_function _
          (value_mem_range he.mem_function hi))
      · exact empty_subset X)
  have hfv i hi : f ‘ i = F i :=
    value_eq_of_kpair_mem hf ((hfg i hi _).mpr rfl)
  have hPrefix i (hi : i ∈ N) : f ‘ i = e ‘ i := by
    simpa only [F, if_pos hi] using hfv i (IsOrdinal.ω.transitive _ hN _ hi)
  have hU : subsetSequencePartialUnion X f N = C := by
    rw [← hUnion]
    ext x
    constructor
    · intro hx
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      rw [hPrefix i hi] at hxi
      exact mem_sUnion_iff.mpr ⟨e ‘ i, range_subset_of_mem_function he.mem_function _
        (value_mem_range he.mem_function hi), hxi⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiD⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hD)
      have hi := (mem_of_mem_functions he.mem_function hiD).1
      have hv := value_eq_of_kpair_mem he.mem_function hiD
      refine mem_subsetSequencePartialUnion.mpr ⟨hHX D hD x hxD, i, hi, ?_⟩
      rw [hPrefix i hi, hv]; exact hxD
  obtain ⟨a, ha, u, hSu, hVa⟩ := hν.exists_massSeries hf
  obtain ⟨p, hp, _⟩ := hSu
  have hLocal : ∀ i ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ ((f ‘ i) ∩ A)) (ν ‘ ((f ‘ i) \ A))) (a ‘ i) := by
    intro i hi
    rw [hVa i hi]
    have hfX : f ‘ i ⊆ X := mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    rw [hν.split_mass_eq_of_one_side hfX (by
      rw [hfv i hi]
      dsimp [F]; split_ifs with hiN
      · exact hSide _ (range_subset_of_mem_function he.mem_function _
          (value_mem_range he.mem_function hiN))
      · exact Or.inl (empty_subset A))]
    exact extendedNonnegativeRealLE_refl (hν.value_mem hfX)
  have hFiniteSub : IsFiniteIndexedExtendedSubsum m H (p ‘ N) := by
    refine ⟨H, subset_refl H, N, hN, e, he, a, p, hp, ?_, rfl⟩
    intro i hi
    rw [hVa i (IsOrdinal.ω.transitive _ hN _ hi), hPrefix i hi,
      hMass _ (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi))]
  have hUpper := hSum.2.1.2 _ (mem_finiteExtendedSubsums.mpr
    ⟨range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN), hFiniteSub⟩)
  have hBound := hν.partialUnion_split_le_partialSum hf hp hLocal N hN
  rw [hU] at hBound
  exact extendedNonnegativeRealLE_trans hBound hUpper

/-- Finite-partition additivity supplies the individual source split
bound for every source set, even though its difference need not be in B. -/
theorem IsOuterMeasureOn.source_split_of_finitePartitionAdditive {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X) (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hAgree : ∀ D ∈ B, ν ‘ D = μ ‘ D) (hA : A ∈ B) :
    ∀ C ∈ B, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) (μ ‘ C) := by
  intro C hC
  obtain ⟨H, hHB, hHF, hHU, _, hSides, hDis⟩ := hB.exists_split_partition hC hA
  have hSum := hAdd.2 C hC H hHB hHF hHU hDis
  apply hν.split_le_finitePartitionSum (fun D hD ↦ hB.1 D (hHB D hD)) hHF hHU
    (m := μ ↾ H) (hSum := hSum)
  · intro D hD
    rcases hSides D hD with hIn | hOut
    · exact Or.inl (fun x hx ↦ (mem_inter_iff.mp (hIn x hx)).2)
    · exact Or.inr (fun x hx ↦ (mem_sdiff_iff.mp (hOut x hx)).2)
  · intro D hD
    obtain ⟨y, _, hDy⟩ := exists_of_mem_function hSum.1 D hD
    have hRestr : (μ ↾ H) ‘ D = μ ‘ D :=
      (value_eq_of_kpair_mem hSum.1 hDy).trans
        (value_eq_of_kpair_mem hμ (mem_restrict_iff.mp hDy).1).symm
    exact hRestr.trans (hAgree D (hHB D hD)).symm

theorem IsOuterMeasureOn.source_measurable_of_finitePartitionAdditive {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hAgree : ∀ D ∈ B, ν ‘ D = μ ‘ D) (hA : A ∈ B) :
    IsOuterMeasureMeasurable ν X A :=
  hν.measurable_of_source_split hVal hB.1 (hB.1 A hA)
    (hν.source_split_of_finitePartitionAdditive hB hμ hAdd hAgree hA)

/-- The cover construction extends the source and makes every source
member measurable under countable choice, finite-partition additivity,
and countable-cover subadditivity. -/
theorem exists_coverOuterMeasure_sourceMeasurable (hCC : HasCountableChoice V)
    {μ B X : V} (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      (∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E) ∧
      (∀ A ∈ B, ν ‘ A = μ ‘ A) ∧
      ∀ A ∈ B, IsOuterMeasureMeasurable ν X A := by
  obtain ⟨ν, hν, hVal, hAgree⟩ := exists_coverOuterMeasure_agreeing hCC
    hB.1 hμ hB.2.1 hAdd.1 hSub
  exact ⟨ν, hν, hVal, hAgree, fun _ hA ↦
    hν.source_measurable_of_finitePartitionAdditive hVal hB hμ hAdd hAgree hA⟩

end LO.FirstOrder.SetTheory
