module

public import Foundation.FirstOrder.SetTheory.IndexedRealSums
public import Foundation.FirstOrder.SetTheory.MeasureNullIdeal
public import Foundation.FirstOrder.SetTheory.FirstCoverIndex

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Additivity on disjoint indexed families of size strictly below kappa.
Measurability of the union is included, which matters on a proper sigma-algebra. -/
def IsCardinalAdditiveMeasureOn (μ B X κ : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ I, I <# κ → ∀ f, f ∈ B ^ I →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) →
    ⋃ˢ (range f) ∈ B ∧ ∃ a, a ∈ (reals : V) ^ I ∧
      (∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i)) ∧ HasIndexedRealSum a I (μ ‘ (⋃ˢ (range f)))

instance IsCardinalAdditiveMeasureOn.definable :
    ℒₛₑₜ-relation₄[V] IsCardinalAdditiveMeasureOn := by
  unfold IsCardinalAdditiveMeasureOn
  definability

/-- Uncountable cardinals supporting a singleton-null, kappa-additive
probability measure on their full power set. -/
def IsRealValuedMeasurableCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ∈ κ ∧ ∃ μ,
    IsProbabilityMeasureOn μ (℘ κ) κ ∧ IsNontrivialMeasureOn μ (℘ κ) κ ∧
      IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ

instance IsRealValuedMeasurableCardinal.definable :
    ℒₛₑₜ-predicate[V] IsRealValuedMeasurableCardinal := by
  unfold IsRealValuedMeasurableCardinal
  definability

/-- Disjointization gives completeness for arbitrary small families of null
sets, not only disjoint ones. No object-level choice is needed. -/
theorem IsCardinalAdditiveMeasureOn.nullIdeal_cardinalComplete {μ X κ : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ) (hκ : IsCardinal κ)
    (hpos : μ ‘ X ≠ realZero) :
    IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ := by
  refine ⟨(h.1.nullIdeal_sigmaComplete hpos).1, ?_⟩
  intro H hH hsmall
  obtain ⟨ν, hνκ, hν, e, he⟩ := exists_smaller_cardinal_enumeration hκ hsmall
  obtain ⟨f, hf, hfib⟩ := exists_first_cover_index hν.1 he.mem_function
  rw [he.range_eq] at hf hfib
  let A := ⋃ˢ H
  have hAX : A ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH C hC)).1 x hxC
  have hsub (i : V) : filterPreimage f A {i} ⊆ X :=
    fun x hx ↦ hAX x (mem_filterPreimage.mp hx).1
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction ν (℘ X)
    (fun i ↦ filterPreimage f A {i}) (by definability)
    (fun i _ ↦ mem_power_iff.mpr (hsub i))
  have hv (i : V) (hi : i ∈ ν) : g ‘ i = filterPreimage f A {i} := by
    exact value_eq_of_kpair_mem hg ((hgraph i hi _).mpr rfl)
  have hU : ⋃ˢ (range g) = A := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
      have hi := (mem_of_mem_functions hg hiC).1
      have hCeq := (value_eq_of_kpair_mem hg hiC).symm.trans (hv i hi)
      exact (mem_filterPreimage.mp (hCeq ▸ hxC)).1
    · intro hx
      have hi : f ‘ x ∈ ν := range_subset_of_mem_function hf _ (value_mem_range hf hx)
      apply mem_sUnion_iff.mpr
      refine ⟨g ‘ (f ‘ x), value_mem_range hg hi, ?_⟩
      rw [hv _ hi]
      exact mem_filterPreimage.mpr ⟨hx, mem_singleton_iff.mpr rfl⟩
  have hd : ∀ i ∈ ν, ∀ j ∈ ν, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
    intro i hi j hj hij
    apply mem_ext_iff.mpr
    intro x
    constructor
    swap
    · intro hx; exact (not_mem_empty hx).elim
    intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rw [hv i hi] at hxi
    rw [hv j hj] at hxj
    exact (hij ((mem_singleton_iff.mp (mem_filterPreimage.mp hxi).2).symm.trans
      (mem_singleton_iff.mp (mem_filterPreimage.mp hxj).2))).elim
  obtain ⟨_, a, ha, hav, hs⟩ := h.2 ν
    ((cardLT_iff_mem_of_isCardinal hν hκ).mpr hνκ) g hg hd
  have hz : ∀ i ∈ ν, a ‘ i = realZero := by
    intro i hi
    rw [hav i hi, hv i hi]
    have hei : e ‘ i ∈ H := range_subset_of_mem_function he.mem_function _
      (value_mem_range he.mem_function hi)
    obtain ⟨heiX, hez⟩ := mem_measureNullIdeal.mp (hH _ hei)
    exact h.1.null_of_subset (mem_power_iff.mpr heiX)
      (mem_power_iff.mpr (hsub i)) (hfib i hi) hez
  have hzero := hs.eq_zero_of_terms_zero hz
  rw [hU] at hzero
  exact mem_measureNullIdeal.mpr ⟨hAX, hzero⟩

end LO.FirstOrder.SetTheory
