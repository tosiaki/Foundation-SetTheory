module

public import Foundation.FirstOrder.SetTheory.InternalBaireProductTower

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsClosedBaireProjection.definable : ℒₛₑₜ-relation[V] IsClosedBaireProjection := by
  unfold IsClosedBaireProjection
  definability

/-- A finite internal witness chain. The ambient spaces grow toward the
terminal analytic relation, and complement-projection runs back toward A. -/
def IsProjectiveWitnessChain (T n A spaces relations : V) : Prop :=
  n ∈ (ω : V) ∧ IsFunction spaces ∧ domain spaces = succ n ∧
  IsFunction relations ∧ domain relations = succ n ∧
  spaces ‘ (∅ : V) = T ∧ relations ‘ (∅ : V) = A ∧
  IsClosedBaireProjection (spaces ‘ n) (relations ‘ n) ∧
  (∀ i ∈ succ n, relations ‘ i ⊆ Topology.space (spaces ‘ i)) ∧
  ∀ i ∈ n,
    spaces ‘ (succ i) = binaryProductSpace (spaces ‘ i) (baireSpace : V) ∧
    relations ‘ i = firstProjection
      (Topology.space (spaces ‘ (succ i)) \ relations ‘ (succ i))
      (Topology.space (spaces ‘ i)) (Topology.space (baireSpace : V))

instance IsProjectiveWitnessChain.definable :
    ℒₛₑₜ-relation₅[V] IsProjectiveWitnessChain := by
  unfold IsProjectiveWitnessChain
  definability

/-- Internal Σ¹ levels, zero-indexed. This definition applies to every
natural number of the model, not only external standard numerals. -/
noncomputable def internalProjectiveSigma (T n : V) : V :=
  {A ∈ ℘ (Topology.space T); ∃ spaces relations,
    IsProjectiveWitnessChain T n A spaces relations}

@[simp] theorem mem_internalProjectiveSigma {T n A : V} :
    A ∈ internalProjectiveSigma T n ↔ A ⊆ Topology.space T ∧
      ∃ spaces relations, IsProjectiveWitnessChain T n A spaces relations := by
  simp only [internalProjectiveSigma, mem_sep_iff, mem_power_iff]

instance internalProjectiveSigma.definable :
    ℒₛₑₜ-function₂[V] internalProjectiveSigma := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H T n ↦ ∀ A,
      A ∈ H ↔ A ⊆ Topology.space T ∧
        ∃ spaces relations, IsProjectiveWitnessChain T n A spaces relations) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = internalProjectiveSigma (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_internalProjectiveSigma]

noncomputable def internalProjectivePi (T n : V) : V :=
  complementFamily (Topology.space T) (internalProjectiveSigma T n)

instance internalProjectivePi.definable : ℒₛₑₜ-function₂[V] internalProjectivePi := by
  unfold internalProjectivePi
  definability

@[simp] theorem mem_internalProjectivePi {T n A : V} :
    A ∈ internalProjectivePi T n ↔ A ⊆ Topology.space T ∧
      Topology.space T \ A ∈ internalProjectiveSigma T n := mem_complementFamily

/-- Both internal pointclass families can be packaged over the whole ω. -/
theorem exists_internalProjectiveHierarchy_sequences (T : V) :
    ∃ sigma pi, IsFunction sigma ∧ domain sigma = (ω : V) ∧
      IsFunction pi ∧ domain pi = (ω : V) ∧
      (∀ n ∈ (ω : V), ∀ H, ⟨n, H⟩ₖ ∈ sigma ↔ H = internalProjectiveSigma T n) ∧
      (∀ n ∈ (ω : V), ∀ H, ⟨n, H⟩ₖ ∈ pi ↔ H = internalProjectivePi T n) := by
  obtain ⟨s, hs, hsd, hsg⟩ := replacement_graph_exists_on_of_definableRelation
    (ω : V) (fun n H ↦ H = internalProjectiveSigma T n) (by definability)
    (fun n _ ↦ ⟨_, rfl, fun H hH ↦ hH⟩)
  obtain ⟨p, hp, hpd, hpg⟩ := replacement_graph_exists_on_of_definableRelation
    (ω : V) (fun n H ↦ H = internalProjectivePi T n) (by definability)
    (fun n _ ↦ ⟨_, rfl, fun H hH ↦ hH⟩)
  exact ⟨s, p, hs, hsd, hp, hpd, hsg, hpg⟩

end LO.FirstOrder.SetTheory
