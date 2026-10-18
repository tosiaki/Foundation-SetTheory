module

public import Foundation.FirstOrder.SetTheory.UniversalOpenSet
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance relationSection.definable : ℒₛₑₜ-function₃[V] relationSection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A R X y ↦
      ∀ x, x ∈ A ↔ x ∈ X ∧ ⟨x, y⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = relationSection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_relationSection]

theorem relationSection_complement {R X Y y : V} (hy : y ∈ Y) :
    relationSection ((X ×ˢ Y) \ R) X y = X \ relationSection R X y := by
  ext x
  simp only [mem_relationSection, mem_sdiff_iff, kpair_mem_iff]
  tauto

/-- A universal additive-level set, with Baire space as parameter space.
The hierarchy is zero-indexed, so level zero means open. -/
def IsUniversalBorelSigma (R T α : V) : Prop :=
  R ∈ borelSigma (binaryProductSpace T (baireSpace : V)) α ∧
    ∀ A ∈ borelSigma T α, ∃ y ∈ Topology.space (baireSpace : V),
      relationSection R (Topology.space T) y = A

def IsUniversalBorelPi (R T α : V) : Prop :=
  R ∈ borelPi (binaryProductSpace T (baireSpace : V)) α ∧
    ∀ A ∈ borelPi T α, ∃ y ∈ Topology.space (baireSpace : V),
      relationSection R (Topology.space T) y = A

/-- Complementing a universal additive set produces a universal
multiplicative set at the same level. This step requires no choice. -/
theorem IsUniversalBorelSigma.complement {R T α : V}
    (hR : IsUniversalBorelSigma R T α)
    (hSub : R ⊆ Topology.space T ×ˢ Topology.space (baireSpace : V)) :
    IsUniversalBorelPi
      ((Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R) T α := by
  constructor
  · apply mem_borelPi.mpr
    rw [space_binaryProductSpace]
    exact ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1,
      by rw [relativeComplement_involutive hSub]; exact hR.1⟩
  · intro A hA
    obtain ⟨hAX, hAc⟩ := mem_borelPi.mp hA
    obtain ⟨y, hy, hEq⟩ := hR.2 _ hAc
    refine ⟨y, hy, ?_⟩
    rw [relationSection_complement hy, hEq, relativeComplement_involutive hAX]

theorem IsSecondCountable.exists_universal_borelSigma_zero {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsUniversalBorelSigma R T (∅ : V) := by
  simpa only [IsUniversalBorelSigma, borelSigma_zero] using hSecond.exists_universal_open hT

theorem IsSecondCountable.exists_universal_borelPi_zero {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsUniversalBorelPi R T (∅ : V) := by
  obtain ⟨R, hR⟩ := hSecond.exists_universal_borelSigma_zero hT
  have hOpen : R ∈ Topology.topology (binaryProductSpace T (baireSpace : V)) := by
    simpa only [borelSigma_zero] using hR.1
  have hSub := (binaryProductSpace_isTopologicalSpace hT
    (baireSpace_isTopologicalSpace (V := V))).member_subset_space hOpen
  exact ⟨_, hR.complement (by simpa only [space_binaryProductSpace] using hSub)⟩

theorem baireSpace_exists_universal_borelSigma_zero :
    ∃ R : V, IsUniversalBorelSigma R baireSpace ∅ := by
  simpa only [IsUniversalBorelSigma, borelSigma_zero] using
    (baireSpace_exists_universal_open (V := V))

theorem baireSpace_exists_universal_borelPi_zero :
    ∃ R : V, IsUniversalBorelPi R baireSpace ∅ := by
  have hSecond : IsSecondCountable (baireSpace : V) := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using
      (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable
  exact hSecond.exists_universal_borelPi_zero baireSpace_isTopologicalSpace

/-- Countable choice selects representing parameters simultaneously, even
when the coding relation varies with the index. This is the selection step
used in both successor and limit universal-set constructions. -/
theorem HasCountableChoice.select_relationSection_parameters
    (hCC : HasCountableChoice V) {I X Y A R : V}
    (hI : I ≤# (ω : V))
    (hCodes : ∀ i ∈ I, ∃ y ∈ Y, relationSection (R ‘ i) X y = A ‘ i) :
    ∃ p ∈ Y ^ I, ∀ i ∈ I, relationSection (R ‘ i) X (p ‘ i) = A ‘ i := by
  exact hCC.select_definable_relation hI
    (fun i y ↦ relationSection (R ‘ i) X y = A ‘ i) (by definability) hCodes

end LO.FirstOrder.SetTheory
