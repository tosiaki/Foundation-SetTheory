module

public import Foundation.FirstOrder.SetTheory.MeasureConullFilter
public import Foundation.FirstOrder.SetTheory.NonprincipalMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def measureNullIdeal (μ X : V) : V := {A ∈ ℘ X; μ ‘ A = realZero}

@[simp] theorem mem_measureNullIdeal {μ X A : V} :
    A ∈ measureNullIdeal μ X ↔ A ⊆ X ∧ μ ‘ A = realZero := by
  simp only [measureNullIdeal, mem_sep_iff, mem_power_iff]

instance measureNullIdeal.definable : ℒₛₑₜ-function₂[V] measureNullIdeal := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I μ X ↦ ∀ A, A ∈ I ↔ A ⊆ X ∧ μ ‘ A = realZero) := by
    unfold realZero; definability
  apply hd.of_iff
  intro v
  change v 0 = measureNullIdeal (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_measureNullIdeal]

theorem IsMeasureOn.nullIdeal_sigmaComplete {μ X : V}
    (h : IsMeasureOn μ (℘ X) X) (hpos : μ ‘ X ≠ realZero) :
    IsSigmaCompleteIdealOn (measureNullIdeal μ X) X := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro A hA; exact (mem_measureNullIdeal.mp hA).1
    · exact mem_measureNullIdeal.mpr ⟨empty_subset _, h.2.2.1⟩
    · intro hX; exact hpos (mem_measureNullIdeal.mp hX).2
    · intro A hA C hC
      obtain ⟨hAX, hzA⟩ := mem_measureNullIdeal.mp hA
      obtain ⟨hCX, hzC⟩ := mem_measureNullIdeal.mp hC
      exact mem_measureNullIdeal.mpr ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hAX x) (hCX x),
        h.null_union (mem_power_iff.mpr hAX) (mem_power_iff.mpr hCX) hzA hzC⟩
    · intro A hA C hCA
      obtain ⟨hAX, hzA⟩ := mem_measureNullIdeal.mp hA
      have hCX := subset_trans hCA hAX
      exact mem_measureNullIdeal.mpr ⟨hCX,
        h.null_of_subset (mem_power_iff.mpr hAX) (mem_power_iff.mpr hCX) hCA hzA⟩
  · intro H hH hsmall
    have hHP : H ⊆ ℘ X := fun A hA ↦ mem_power_iff.mpr (mem_measureNullIdeal.mp (hH A hA)).1
    refine mem_measureNullIdeal.mpr ⟨?_, h.null_countable_union hHP hsmall ?_⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      exact (mem_measureNullIdeal.mp (hH A hA)).1 x hxA
    · intro A hA; exact (mem_measureNullIdeal.mp (hH A hA)).2

theorem IsProbabilityMeasureOn.nullIdeal_sigmaComplete {μ X : V}
    (h : IsProbabilityMeasureOn μ (℘ X) X) :
    IsSigmaCompleteIdealOn (measureNullIdeal μ X) X :=
  h.1.nullIdeal_sigmaComplete (fun he ↦ realOne_ne_realZero (h.2.symm.trans he))

theorem IsNontrivialMeasureOn.singleton_mem_nullIdeal {μ X x : V}
    (h : IsNontrivialMeasureOn μ (℘ X) X) (hx : x ∈ X) :
    ({x} : V) ∈ measureNullIdeal μ X :=
  mem_measureNullIdeal.mpr ⟨fun y hy ↦ (mem_singleton_iff.mp hy) ▸ hx, (h.2 x hx).2⟩

def HasNontrivialProbabilityMeasure (X : V) : Prop :=
  ∃ μ, IsProbabilityMeasureOn μ (℘ X) X ∧ IsNontrivialMeasureOn μ (℘ X) X

def IsLeastProbabilityMeasureCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasNontrivialProbabilityMeasure κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasNontrivialProbabilityMeasure ν

instance HasNontrivialProbabilityMeasure.definable : ℒₛₑₜ-predicate[V] HasNontrivialProbabilityMeasure := by
  unfold HasNontrivialProbabilityMeasure
  definability
instance IsLeastProbabilityMeasureCardinal.definable : ℒₛₑₜ-predicate[V] IsLeastProbabilityMeasureCardinal := by
  unfold IsLeastProbabilityMeasureCardinal
  definability

end LO.FirstOrder.SetTheory
