module

public import Foundation.FirstOrder.SetTheory.IdealAtoms
public import Foundation.FirstOrder.SetTheory.MeasureNullIdeal
public import Foundation.FirstOrder.SetTheory.MeasurePositiveSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsAtomlessMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ A ∈ B, ¬ IsMeasureAtom μ B A

instance IsAtomlessMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsAtomlessMeasureOn := by
  unfold IsAtomlessMeasureOn; definability

/-- Atoms of a finite measure are precisely the atoms of its null ideal. -/
theorem IsMeasureOn.atom_iff_nullIdeal_atom {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) :
    IsMeasureAtom μ (℘ X) A ↔ IsIdealAtom (measureNullIdeal μ X) X A := by
  constructor
  · intro ha
    have hA := mem_power_iff.mp ha.1
    refine ⟨hA, fun hh ↦ ha.2.1 (mem_measureNullIdeal.mp hh).2, ?_⟩
    intro B hBA
    have hB := mem_power_iff.mpr (subset_trans hBA hA)
    rcases ha.2.2 B hB hBA with hz | he
    · exact Or.inl (mem_measureNullIdeal.mpr ⟨subset_trans hBA hA, hz⟩)
    · apply Or.inr
      refine mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1, ?_⟩
      apply (h.conull_iff_full_inter hA).mpr
      have hi : B ∩ A = B := by
        ext x
        exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hBA x hx⟩⟩
      simpa only [hi] using he
  · intro ha
    refine ⟨mem_power_iff.mpr ha.1, fun hz ↦ ha.2.1 (mem_measureNullIdeal.mpr ⟨ha.1, hz⟩), ?_⟩
    intro B hB hBA
    rcases ha.2.2 B hBA with hb | hb
    · exact Or.inl (mem_measureNullIdeal.mp hb).2
    · apply Or.inr
      have hh := (h.conull_iff_full_inter ha.1).mp (mem_measureNullIdeal.mp hb).2
      have hi : B ∩ A = B := by
        ext x
        exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hBA x hx⟩⟩
      simpa only [hi] using hh

theorem IsAtomlessMeasureOn.nullIdeal_atomless {μ X : V}
    (h : IsAtomlessMeasureOn μ (℘ X) X) (hpos : μ ‘ X ≠ realZero) :
    IsAtomlessIdealOn (measureNullIdeal μ X) X := by
  refine ⟨(h.1.nullIdeal_sigmaComplete hpos).1, ?_⟩
  intro A hA ha
  exact h.2 A (mem_power_iff.mpr hA) (h.1.atom_iff_nullIdeal_atom.mpr ha)

theorem IsAtomlessMeasureOn.split_positive {μ B X A : V}
    (h : IsAtomlessMeasureOn μ B X) (hA : A ∈ B) (hpos : μ ‘ A ≠ realZero) :
    ∃ C ∈ B, ∃ D ∈ B, C ∪ D = A ∧ C ∩ D = ∅ ∧
      realLT realZero (μ ‘ C) ∧ realLT realZero (μ ‘ D) :=
  h.1.split_of_not_atom hA hpos (h.2 A hA)

/-- Finite measures have the countable disjoint-positive-set property. Choice
is used only to well-order an otherwise arbitrary family of sets. -/
theorem IsMeasureOn.nullIdeal_countableDisjointPositive (hAC : HasChoice V) {μ X : V}
    (h : IsMeasureOn μ (℘ X) X) : HasCountableDisjointPositiveSets (measureNullIdeal μ X) X := by
  intro H hH hpos hd
  have hf : identity H ∈ (℘ X) ^ H :=
    mem_function_of_mem_function_of_subset (identity_mem_function H) hH
  have hv (A : V) (hA : A ∈ H) : (identity H) ‘ A = A :=
    value_eq_of_kpair_mem hf (kpair_mem_identity_iff.mpr ⟨hA, rfl⟩)
  have hdis : ∀ A ∈ H, ∀ B ∈ H, A ≠ B →
      ((identity H) ‘ A) ∩ ((identity H) ‘ B) = ∅ := by
    intro A hA B hB hne
    simpa only [hv A hA, hv B hB] using hd A hA B hB hne
  have hcard := hAC.card_spec H
  have hc := h.positiveSupport_countable hf hdis hcard.1.1 hcard.2.ge
  have he : measurePositiveSupport μ (identity H) H = H := by
    apply mem_ext_iff.mpr
    intro A
    constructor
    · intro hA; exact (mem_measurePositiveSupport.mp hA).1
    · intro hA
      apply mem_measurePositiveSupport.mpr
      refine ⟨hA, ?_⟩
      rw [hv A hA]
      intro hz
      exact hpos A hA (mem_measureNullIdeal.mpr ⟨mem_power_iff.mp (hH A hA), hz⟩)
  exact he ▸ hc

end LO.FirstOrder.SetTheory
