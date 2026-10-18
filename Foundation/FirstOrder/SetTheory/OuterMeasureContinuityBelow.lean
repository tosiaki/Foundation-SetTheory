module

public import Foundation.FirstOrder.SetTheory.OuterMeasureExtendedDisjointSeries
public import Foundation.FirstOrder.SetTheory.MeasureFiniteAdditivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Measurable sequence disjointification by removing all earlier terms.
The prefixes and full union are preserved, and every difference is canonical.
No internal choice principle is used. -/
theorem IsOuterMeasureOn.exists_disjoint_measurable_refinement_sequence {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n)) :
    ∃ g ∈ (℘ X) ^ (ω : V),
      (∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (g ‘ n)) ∧
      (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) ∧
      (∀ n ∈ (ω : V), subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n) ∧
      ⋃ˢ (range f) = ⋃ˢ (range g) := by
  let D : V → V := fun n ↦ (f ‘ n) \ subsetSequencePartialUnion X f n
  have hDX : ∀ n ∈ (ω : V), D n ⊆ X :=
    fun n hn x hx ↦ (hM n hn).1 x (mem_sdiff_iff.mp hx).1
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) D (by dsimp [D]; definability)
    (fun n hn ↦ mem_power_iff.mpr (hDX n hn))
  have hVal : ∀ n ∈ (ω : V), g ‘ n = D n :=
    fun n hn ↦ value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  have hGM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (g ‘ n) := by
    intro n hn
    rw [hVal n hn]
    exact mem_outerMeasureMeasurableSets.mp
      (hν.measurableSets_isAlgebra.diff_mem
        (mem_outerMeasureMeasurableSets.mpr (hM n hn))
        (mem_outerMeasureMeasurableSets.mpr (hν.partialUnion_measurable hM n hn)))
  have hLess : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ∈ j → D i ∩ D j = ∅ := by
    intro i hi j _ hij
    ext x
    constructor
    · intro hx
      obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
      obtain ⟨hxi, _⟩ := mem_sdiff_iff.mp hxi
      obtain ⟨_, hxNot⟩ := mem_sdiff_iff.mp hxj
      exact False.elim (hxNot (mem_subsetSequencePartialUnion.mpr
        ⟨(hM i hi).1 x hxi, i, hij, hxi⟩))
    · exact fun hx ↦ False.elim (not_mem_empty hx)
  have hGD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
    intro i hi j hj hij
    rw [hVal i hi, hVal j hj]
    rcases IsOrdinal.ω.trichotomy i hi j hj with h | h | h
    · exact hLess i hi j hj h
    · exact False.elim (hij h)
    · rw [inter_comm]
      exact hLess j hj i hi h
  have hPrefix : ∀ n ∈ (ω : V),
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n := by
    apply naturalNumber_induction (fun n ↦
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n) (by definability)
    · simp only [subsetSequencePartialUnion_zero]
    · intro n hn ih
      rw [subsetSequencePartialUnion_succ (hM n hn).1,
        subsetSequencePartialUnion_succ (hGM n hn).1, hVal n hn, ← ih]
      ext x
      simp only [D, mem_union_iff, mem_sdiff_iff]
      tauto
  refine ⟨g, hg, hGM, hGD, hPrefix, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
    have hn := (mem_of_mem_functions hf hnA).1
    have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnA).symm ▸ hxA
    have hxU := mem_subsetSequencePartialUnion.mpr
      ⟨(hM n hn).1 x hxn, n, mem_succ_self n, hxn⟩
    rw [hPrefix _ (ω_succ_closed hn)] at hxU
    obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
    exact mem_sUnion_iff.mpr ⟨g ‘ i,
      value_mem_range hg (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hi), hxi⟩
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
    have hn := (mem_of_mem_functions hg hnA).1
    have hxn : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hnA).symm ▸ hxA
    rw [hVal n hn] at hxn
    exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, (mem_sdiff_iff.mp hxn).1⟩

/-- Every extended upper bound on an increasing sequence of measurable
set masses also bounds the union mass. This follows from countable disjoint
additivity and finite-prefix identities, not from an assumed continuity axiom. -/
theorem IsOuterMeasureOn.increasingUnion_le_of_upper_bound {ν X f u : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hu : u ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (ν ‘ (f ‘ n)) u) :
    extendedNonnegativeRealLE (ν ‘ (⋃ˢ (range f))) u := by
  obtain ⟨g, hg, hGM, hGD, hPrefix, hUnion⟩ :=
    hν.exists_disjoint_measurable_refinement_sequence hf hM
  obtain ⟨a, ha, hMass, hSum⟩ := hν.sum_disjoint_measurable hg hGM hGD
  obtain ⟨p, hp, hSup⟩ := hSum
  have hPartial := hν.partialSum_eq_partialUnion hGM hGD hp hMass
  have hUpper : IsExtendedNonnegativeUpperBound (range p) u := by
    refine ⟨hu, ?_⟩
    intro v hv
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, hPartial n hn, ← hPrefix n hn]
    have hSub : subsetSequencePartialUnion X f n ⊆ f ‘ n := by
      intro x hx
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact hIncreasing i (IsOrdinal.ω.transitive n hn i hi) n hn hi x hxi
    exact extendedNonnegativeRealLE_trans
      (hν.2.2.1 _ (hν.partialUnion_measurable hM n hn).1 _ (hM n hn).1 hSub) (hBound n hn)
  have hTotal := hSup.2 u hUpper
  rwa [← hUnion] at hTotal

/-- Continuity from below for any supplied sequence of extended masses. -/
theorem IsOuterMeasureOn.increasingUnion_isSupremum {ν X f c : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hMass : ∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n)) :
    IsExtendedNonnegativeSupremum (range c) (ν ‘ (⋃ˢ (range f))) := by
  have hUnionX : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
  refine ⟨⟨hν.value_mem hUnionX, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hc hnv).1
    rw [← value_eq_of_kpair_mem hc hnv, hMass n hn]
    exact hν.2.2.1 _ (hM n hn).1 _ hUnionX
      (fun x hx ↦ mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hx⟩)
  · intro u hu
    apply hν.increasingUnion_le_of_upper_bound hf hM hIncreasing hu.1
    intro n hn
    rw [← hMass n hn]
    exact hu.2 _ (value_mem_range hc hn)

/-- The mass sequence can itself be constructed by a bounded definable
graph, so continuity from below needs no supplied sequence and no choice. -/
theorem IsOuterMeasureOn.increasingUnion_mass_supremum {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m) :
    ∃ c ∈ (extendedNonnegativeReals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n)) ∧
      IsExtendedNonnegativeSupremum (range c) (ν ‘ (⋃ˢ (range f))) := by
  obtain ⟨c, hc, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun n ↦ ν ‘ (f ‘ n)) (by definability)
    (fun n hn ↦ hν.value_mem (hM n hn).1)
  have hMass : ∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n) :=
    fun n hn ↦ value_eq_of_kpair_mem hc ((hGraph n hn _).mpr rfl)
  exact ⟨c, hc, hMass, hν.increasingUnion_isSupremum hf hM hIncreasing hc hMass⟩

/-- Literal extended-supremum equality, including infinite union masses. -/
theorem IsOuterMeasureOn.increasingUnion_mass_eq_supremum {ν X f c : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hMass : ∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n)) :
    ν ‘ (⋃ˢ (range f)) = extendedNonnegativeSupremum (range c) :=
  (hν.increasingUnion_isSupremum hf hM hIncreasing hc hMass).unique
    (extendedNonnegativeSupremum_spec (range_subset_of_mem_function hc))

end LO.FirstOrder.SetTheory
