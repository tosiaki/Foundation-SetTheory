module

public import Foundation.FirstOrder.SetTheory.ClosedBaireProjection
public import Foundation.FirstOrder.SetTheory.UniversalBorelSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Projection of a pointclass, with explicit carriers. -/
noncomputable def projectionFamily (X Y H : V) : V :=
  {A ∈ ℘ X; ∃ R ∈ H, firstProjection R X Y = A}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_projectionFamily {X Y H A : V} :
    A ∈ projectionFamily X Y H ↔ A ⊆ X ∧
      ∃ R ∈ H, firstProjection R X Y = A := by
  simp only [projectionFamily, mem_sep_iff, mem_power_iff]

instance projectionFamily.definable : ℒₛₑₜ-function₃[V] projectionFamily := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P X Y H ↦ ∀ A,
      A ∈ P ↔ A ⊆ X ∧ ∃ R ∈ H, firstProjection R X Y = A) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = projectionFamily (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_projectionFamily]

theorem projectionFamily_mono {X Y H K : V} (h : H ⊆ K) :
    projectionFamily X Y H ⊆ projectionFamily X Y K := by
  intro A hA
  obtain ⟨hAX, R, hR, he⟩ := mem_projectionFamily.mp hA
  exact mem_projectionFamily.mpr ⟨hAX, R, h R hR, he⟩

/-- Universality of sections, independently of a particular pointclass. -/
def IsUniversalFamily (R X Y H : V) : Prop :=
  R ⊆ X ×ˢ Y ∧ ∀ A ∈ H, ∃ y ∈ Y, relationSection R X y = A

theorem IsUniversalFamily.complement {R X Y H : V}
    (hR : IsUniversalFamily R X Y H) :
    IsUniversalFamily ((X ×ˢ Y) \ R) X Y (complementFamily X H) := by
  refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  intro A hA
  obtain ⟨hAX, hAc⟩ := mem_complementFamily.mp hA
  obtain ⟨y, hy, he⟩ := hR.2 _ hAc
  refine ⟨y, hy, ?_⟩
  rw [relationSection_complement hy, he, relativeComplement_involutive hAX]

/-- The analytic pointclass, including the empty set. -/
noncomputable def analyticFamily (T : V) : V :=
  projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
    (borelPi (binaryProductSpace T (baireSpace : V)) ∅)

@[simp] theorem mem_analyticFamily {T A : V} :
    A ∈ analyticFamily T ↔ IsClosedBaireProjection T A := by
  simp only [analyticFamily, mem_projectionFamily, mem_borelPi_zero]
  constructor
  · rintro ⟨_, R, hR, he⟩
    exact ⟨R, hR, he⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨fun x hx ↦ (mem_firstProjection.mp hx).1, R, hR, rfl⟩

/-- One projective step: project the relative complements of the
preceding pointclass on the product space. No choice is used. -/
noncomputable def projectiveSuccessorFamily (X Y H : V) : V :=
  projectionFamily X Y (complementFamily (X ×ˢ Y) H)

@[simp] theorem mem_projectiveSuccessorFamily {X Y H A : V} :
    A ∈ projectiveSuccessorFamily X Y H ↔ A ⊆ X ∧
      ∃ R, R ⊆ X ×ˢ Y ∧ (X ×ˢ Y) \ R ∈ H ∧ firstProjection R X Y = A := by
  simp only [projectiveSuccessorFamily, mem_projectionFamily, mem_complementFamily]
  tauto

end LO.FirstOrder.SetTheory
