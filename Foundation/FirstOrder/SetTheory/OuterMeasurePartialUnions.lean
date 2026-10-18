module

public import Foundation.FirstOrder.SetTheory.OuterMeasureDisjointSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The finite initial union of a sequence of subsets. -/
noncomputable def subsetSequencePartialUnion (X f n : V) : V :=
  {x ∈ X; ∃ i ∈ n, x ∈ f ‘ i}

@[simp] theorem mem_subsetSequencePartialUnion {X f n x : V} :
    x ∈ subsetSequencePartialUnion X f n ↔ x ∈ X ∧ ∃ i ∈ n, x ∈ f ‘ i := mem_sep_iff

instance subsetSequencePartialUnion.definable : ℒₛₑₜ-function₃[V] subsetSequencePartialUnion := by
  have h : ℒₛₑₜ-relation₄[V] (fun U X f n ↦ ∀ x,
    x ∈ U ↔ x ∈ X ∧ ∃ i ∈ n, x ∈ f ‘ i) := by definability
  apply h.of_iff
  intro v
  change v 0 = subsetSequencePartialUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_subsetSequencePartialUnion]

@[simp] theorem subsetSequencePartialUnion_zero (X f : V) :
    subsetSequencePartialUnion X f 0 = ∅ := by
  ext x
  simp [mem_subsetSequencePartialUnion, zero_def]

theorem subsetSequencePartialUnion_succ {X f n : V} (hfn : f ‘ n ⊆ X) :
    subsetSequencePartialUnion X f (succ n) = subsetSequencePartialUnion X f n ∪ f ‘ n := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact mem_union_iff.mpr (Or.inr hxi)
    · exact mem_union_iff.mpr (Or.inl (mem_subsetSequencePartialUnion.mpr ⟨hxX, i, hi, hxi⟩))
  · intro hx
    rcases mem_union_iff.mp hx with hx | hx
    · obtain ⟨hxX, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact mem_subsetSequencePartialUnion.mpr ⟨hxX, i, mem_succ_iff.mpr (Or.inr hi), hxi⟩
    · exact mem_subsetSequencePartialUnion.mpr ⟨hfn x hx, n, mem_succ_self n, hx⟩

theorem IsFiniteOuterMeasureOn.partialUnion_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n)) :
    ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    IsCaratheodoryMeasurable μ X (subsetSequencePartialUnion X f n)) (by definability)
  · simpa only [subsetSequencePartialUnion_zero] using hμ.empty_measurable
  · intro n hn ih
    rw [subsetSequencePartialUnion_succ (hM n hn).1]
    exact ih.union hμ (hM n hn)

/-- Finite split identities retain the mass of the complement of the
full union. This is the lower bound needed for countable measurability. -/
theorem IsFiniteOuterMeasureOn.partialUnion_split_bound {μ X f E : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hf : f ∈ (℘ X) ^ (ω : V)) (hE : E ⊆ X) {n : V} (hn : n ∈ (ω : V)) :
    realLE (realAdd (μ ‘ (E ∩ subsetSequencePartialUnion X f n))
      (μ ‘ (E \ ⋃ˢ (range f)))) (μ ‘ E) := by
  have hU := hμ.partialUnion_measurable hM n hn
  have hSmall : E \ ⋃ˢ (range f) ⊆ E \ subsetSequencePartialUnion X f n := by
    intro x hx
    obtain ⟨hxE, hxNot⟩ := mem_sdiff_iff.mp hx
    refine mem_sdiff_iff.mpr ⟨hxE, ?_⟩
    intro hxU
    obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
    exact hxNot (mem_sUnion_iff.mpr ⟨f ‘ i,
      value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩)
  have hBound := hμ.2.2.1 (E \ ⋃ˢ (range f))
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)
    (E \ subsetSequencePartialUnion X f n)
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1) hSmall
  rw [hU.2 E hE]
  exact realLE_add_left
    (hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)) hBound

/-- For disjoint measurable pieces, the series partial sums are exactly
the masses of the finite initial unions. -/
theorem IsFiniteOuterMeasureOn.partialSum_eq_partialUnion {μ X f a p : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hp : IsRealPartialSumSequence a p)
    (ha : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) :
    ∀ n ∈ (ω : V), p ‘ n = μ ‘ (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    p ‘ n = μ ‘ (subsetSequencePartialUnion X f n)) (by definability)
  · rw [subsetSequencePartialUnion_zero]
    exact hp.2.2.1.trans hμ.2.1.symm
  · intro n hn ih
    have hDis : subsetSequencePartialUnion X f n ∩ f ‘ n = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU, hxn⟩ := mem_inter_iff.mp hx
        obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
        have hiω := IsOrdinal.ω.transitive n hn i hi
        have hine : i ≠ n := fun he ↦ mem_irrefl n (he ▸ hi)
        have hz := mem_inter_iff.mpr ⟨hxi, hxn⟩
        rw [hD i hiω n hn hine] at hz
        exact (not_mem_empty hz).elim
      · intro hx
        exact (not_mem_empty hx).elim
    rw [hp.2.2.2 n hn, ih, ha n hn, subsetSequencePartialUnion_succ (hM n hn).1]
    exact ((hμ.partialUnion_measurable hM n hn).add_disjoint (hM n hn).1 hDis).symm

/-- Continuity from below for the masses of disjoint measurable pieces,
without presupposing measurability of their countable union. -/
theorem IsFiniteOuterMeasureOn.partialUnion_mass_supremum {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ p ∈ (reals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), p ‘ n = μ ‘ (subsetSequencePartialUnion X f n)) ∧
      IsLeastUpperBound (range p) (μ ‘ (⋃ˢ (range f))) := by
  obtain ⟨a, ha, hVal, hSum⟩ := hμ.sum_disjoint_measurable hf hM hD
  obtain ⟨p, hp, hSup⟩ := hSum.2
  exact ⟨p, hp.2.1, hμ.partialSum_eq_partialUnion hM hD hp hVal, hSup⟩

end LO.FirstOrder.SetTheory
