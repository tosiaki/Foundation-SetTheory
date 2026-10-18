module

public import Foundation.FirstOrder.SetTheory.BaireSequenceCoding
public import Foundation.FirstOrder.SetTheory.BinaryProductContinuous
public import Foundation.FirstOrder.SetTheory.MetricBorelHierarchy
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Existential quantification over the rows of a Baire parameter. -/
noncomputable def baireRowUnion (X b Q : V) : V :=
  {p ∈ X ×ˢ ((ω : V) ^ (ω : V));
    ∃ n ∈ (ω : V), ⟨kpair.π₁ p, baireRow b n (kpair.π₂ p)⟩ₖ ∈ Q}

@[simp] theorem pair_mem_baireRowUnion {X b Q x y : V} :
    ⟨x, y⟩ₖ ∈ baireRowUnion X b Q ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧ ∃ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ Q := by
  simp only [baireRowUnion, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baireRowUnion_mem_borelSigma_succ {T b Q α : V}
    (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V))) (hα : IsOrdinal α)
    (hT : IsTopologicalSpace T)
    (hQ : Q ∈ borelPi (binaryProductSpace T (baireSpace : V)) α) :
    baireRowUnion (Topology.space T) b Q ∈
      borelSigma (binaryProductSpace T (baireSpace : V)) (succ α) := by
  let P := binaryProductSpace T (baireSpace : V)
  let F := fun n ↦ filterPreimage
    (binarySecondMap (Topology.space T) (Topology.space (baireSpace : V))
      (Topology.space (baireSpace : V)) (baireRowMap b n)) (Topology.space P) Q
  have hFPi (n : V) (hn : n ∈ (ω : V)) : F n ∈ borelPi P α :=
    ((baireRowMap_continuous hb hn).binarySecondMap hT baireSpace_isTopologicalSpace).borelPi_preimage hα hQ
  have hRowDef : ℒₛₑₜ-function₁[V] (fun n ↦ baireRowMap b n) :=
    Language.DefinableFunction₂.comp (F := baireRowMap)
      (Language.DefinableFunction.const b) (Language.DefinableFunction.projection 0)
  have hLiftDef : ℒₛₑₜ-function₁[V] (fun n ↦ binarySecondMap (Topology.space T)
      (Topology.space (baireSpace : V)) (Topology.space (baireSpace : V)) (baireRowMap b n)) :=
    Language.DefinableFunction₄.comp (F := binarySecondMap)
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
      (Language.DefinableFunction.const _) hRowDef
  have hFDef : ℒₛₑₜ-function₁[V] F :=
    Language.DefinableFunction₃.comp (F := filterPreimage) hLiftDef
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (Topology.space P)) F hFDef
    (fun n hn ↦ mem_power_iff.mpr (mem_borelPi.mp (hFPi n hn)).1)
  have hPair (x y n : V) (hx : x ∈ Topology.space T)
      (hy : y ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
      ⟨x, y⟩ₖ ∈ F n ↔ ⟨x, baireRow b n y⟩ₖ ∈ Q := by
    have hyB : y ∈ Topology.space (baireSpace : V) := by simpa only [baireSpace_carrier_eq] using hy
    have hf := (baireRowMap_continuous hb hn).1
    simp only [F, mem_filterPreimage, P, space_binaryProductSpace, kpair_mem_iff,
      binarySecondMap_value hf hx hyB, baireRowMap_value hb hn hy, hx, hyB, true_and]
  have hEq : baireRowUnion (Topology.space T) b Q = ⋃ˢ range g := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
      obtain ⟨_, _, n, hn, hxy⟩ := pair_mem_baireRowUnion.mp hp
      exact mem_sUnion_iff.mpr ⟨F n, mem_range_of_kpair_mem ((hGraph n hn _).mpr rfl),
        (hPair x y n hx hy hn).mpr hxy⟩
    · intro hp
      obtain ⟨O, hO, hpO⟩ := mem_sUnion_iff.mp hp
      obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
      have hn := (mem_of_mem_functions hg hnO).1
      have hOE := (hGraph n hn O).mp hnO
      rw [hOE] at hpO
      have hpP := (mem_borelPi.mp (hFPi n hn)).1 p hpO
      have hpProd : p ∈ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) := by
        simpa only [P, space_binaryProductSpace, baireSpace_carrier_eq] using hpP
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
      exact pair_mem_baireRowUnion.mpr ⟨hx, hy, n, hn, (hPair x y n hx hy hn).mp hpO⟩
  letI := hα
  have hne : succ α ≠ ∅ := fun he ↦ not_mem_empty (he ▸ (show α ∈ succ α by simp))
  apply (mem_borelSigma_of_nonzero (by infer_instance) hne).mpr
  refine ⟨?_, range g, range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hg, hEq, ?_⟩
  · simpa only [space_binaryProductSpace, baireSpace_carrier_eq] using
      (show baireRowUnion (Topology.space T) b Q ⊆ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) from sep_subset)
  · intro O hO
    obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
    have hn := (mem_of_mem_functions hg hnO).1
    exact ⟨α, by simp, (hGraph n hn O).mp hnO ▸ hFPi n hn⟩

/-- Successor universality from a universal Pi set. The first-level nesting
assumption holds in every second-countable metric space. -/
theorem IsUniversalBorelPi.exists_universal_successor {Q T α : V}
    (hQ : IsUniversalBorelPi Q T α) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hCC : HasCountableChoice V) :
    ∃ R, IsUniversalBorelSigma R T (succ α) := by
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨baireRowUnion (Topology.space T) b Q,
    baireRowUnion_mem_borelSigma_succ hb.mem_function hα hT hQ.1, ?_⟩
  intro A hA
  rw [borelSigma_succ_of_open_subset_first hOpen hα] at hA
  obtain ⟨hAX, K, hKsub, hKc, hAK⟩ := mem_countableUnionFamily.mp hA
  have hEmpty : (∅ : V) ∈ borelPi T α := by
    apply mem_borelPi.mpr
    refine ⟨empty_subset _, ?_⟩
    simp only [sdiff_empty]
    exact borelSigma_mono_of_open_subset_first hOpen (by infer_instance) hα (empty_subset _) _
      (by simpa only [borelSigma_zero] using hT.space_mem_topology)
  have hNonemptyFamily : ∃ L, IsNonempty L ∧ L ⊆ borelPi T α ∧ L ≤# (ω : V) ∧ A = ⋃ˢ L := by
    by_cases hKne : IsNonempty K
    · exact ⟨K, hKne, hKsub, hKc, hAK⟩
    · have hKe : K = ∅ := by
        apply subset_antisymm
        · intro x hx; exact False.elim (hKne ⟨x, hx⟩)
        · exact empty_subset _
      have hc : ({(∅ : V)} : V) ≤# (ω : V) := by
        obtain ⟨n, hn, he⟩ := IsFinite.singleton (∅ : V)
        exact he.le.trans (cardLE_of_subset ((inferInstance : IsOrdinal (ω : V)).transitive _ hn))
      refine ⟨{∅}, ⟨∅, by simp⟩, ?_, hc, ?_⟩
      · intro U hU; exact (mem_singleton_iff.mp hU).symm ▸ hEmpty
      · simpa [hKe] using hAK
  obtain ⟨L, hLne, hLsub, hLc, hAL⟩ := hNonemptyFamily
  obtain ⟨a, ha, hRange⟩ := exists_surjection_of_cardLE hLne hLc
  obtain ⟨p, hp, hSections⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (Y := (ω : V) ^ (ω : V)) (fun n z ↦ relationSection Q (Topology.space T) z = a ‘ n)
    (by definability) (by
      intro n hn
      simpa only [baireSpace_carrier_eq] using
        hQ.2 _ (hLsub _ (range_subset_of_mem_function ha _ (value_mem_range ha hn))))
  obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
  refine ⟨y, by simpa only [baireSpace_carrier_eq] using hy, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, _, n, hn, hxn⟩ := pair_mem_baireRowUnion.mp (mem_relationSection.mp hx).2
    have hxSection := mem_relationSection.mpr ⟨hxX, hxn⟩
    rw [hRows n hn, hSections n hn] at hxSection
    rw [hAL]
    exact mem_sUnion_iff.mpr ⟨a ‘ n,
      range_subset_of_mem_function ha _ (value_mem_range ha hn), hxSection⟩
  · intro hx
    have hxX := hAX x hx
    rw [hAL] at hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnU⟩ := mem_range_iff.mp (hRange.symm ▸ hU)
    have hn := (mem_of_mem_functions ha hnU).1
    have hv := value_eq_of_kpair_mem ha hnU
    have hxSection : x ∈ relationSection Q (Topology.space T) (baireRow b n y) := by
      rw [hRows n hn, hSections n hn, hv]
      exact hxU
    exact mem_relationSection.mpr ⟨hxX, pair_mem_baireRowUnion.mpr
      ⟨hxX, hy, n, hn, (mem_relationSection.mp hxSection).2⟩⟩

theorem IsUniversalBorelSigma.exists_universal_successor {R T α : V}
    (hR : IsUniversalBorelSigma R T α) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hCC : HasCountableChoice V) :
    ∃ U, IsUniversalBorelSigma U T (succ α) := by
  have hP := binaryProductSpace_isTopologicalSpace hT (baireSpace_isTopologicalSpace (V := V))
  have hSub := (borelSets_isSigmaAlgebra (binaryProductSpace T (baireSpace : V))).1.subset_space R
    (hP.borelSigma_subset_borelSets hα R hR.1)
  exact (hR.complement (by simpa only [space_binaryProductSpace] using hSub)).exists_universal_successor
    hT hOpen hα hCC

theorem baireSpace_open_subset_borelSigma_first :
    Topology.topology (baireSpace : V) ⊆ borelSigma (baireSpace : V) (succ ∅) := by
  have hM := baireMetricSpace_isPolishMetricSpace (V := V)
  have hSecond : IsSecondCountable
      (metricTopologicalSpace (Metric.distance (baireMetricSpace : V)) (Metric.space (baireMetricSpace : V))) := by
    simpa only [Metric.topologicalSpace] using hM.secondCountable
  have h := hM.isMetricSpace.isMetricOn.open_subset_borelSigma_first hSecond
  change Topology.topology (Metric.topologicalSpace (baireMetricSpace : V)) ⊆
    borelSigma (Metric.topologicalSpace (baireMetricSpace : V)) (succ ∅) at h
  simpa only [baireMetricSpace_topologicalSpace_eq] using h

/-- The successor step for the Baire-space universal additive hierarchy. -/
theorem baireSpace_exists_universal_borelSigma_succ {α : V}
    (hCC : HasCountableChoice V) (hα : IsOrdinal α)
    (hUniversal : ∃ R : V, IsUniversalBorelSigma R baireSpace α) :
    ∃ R : V, IsUniversalBorelSigma R baireSpace (succ α) := by
  obtain ⟨R, hR⟩ := hUniversal
  exact hR.exists_universal_successor baireSpace_isTopologicalSpace
    baireSpace_open_subset_borelSigma_first hα hCC

/-- In particular, there is a universal countable-union-of-closed-sets relation. -/
theorem baireSpace_exists_universal_borelSigma_one (hCC : HasCountableChoice V) :
    ∃ R : V, IsUniversalBorelSigma R baireSpace (succ ∅) :=
  baireSpace_exists_universal_borelSigma_succ hCC (by infer_instance)
    baireSpace_exists_universal_borelSigma_zero

end LO.FirstOrder.SetTheory
