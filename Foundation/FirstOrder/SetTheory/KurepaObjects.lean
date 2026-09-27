module

public import Foundation.FirstOrder.SetTheory.TreeBranches
public import Foundation.FirstOrder.SetTheory.TreeHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ordinalTraces (F α : V) : V :=
  {a ∈ ℘ α; ∃ A ∈ F, a = A ∩ α}

@[simp] theorem mem_ordinalTraces {F α a : V} :
    a ∈ ordinalTraces F α ↔ ∃ A ∈ F, a = A ∩ α := by
  constructor
  · exact fun h ↦ (mem_sep_iff.mp h).2
  · rintro ⟨A, hA, rfl⟩
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun x hx ↦ (mem_inter_iff.mp hx).2), A, hA, rfl⟩

instance ordinalTraces.definable : ℒₛₑₜ-function₂[V] ordinalTraces := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B F α ↦ ∀ a, a ∈ B ↔ ∃ A ∈ F, a = A ∩ α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraces (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ordinalTraces]

theorem ordinalTraces_subset {F α a : V} (ha : a ∈ ordinalTraces F α) : a ⊆ α :=
  mem_power_iff.mp (mem_sep_iff.mp ha).1

def IsKurepaFamily (F : V) : Prop :=
  F ⊆ ℘ (hartogs (ω : V)) ∧ hartogs (hartogs (ω : V)) ≤# F ∧
    ∀ α ∈ hartogs (ω : V), ordinalTraces F α ≤# (ω : V)

instance IsKurepaFamily.definable : ℒₛₑₜ-predicate[V] IsKurepaFamily := by
  unfold IsKurepaFamily
  definability

/-- Only uncountable maximal chains are counted; a tree may also have short branches. -/
noncomputable def uncountableTreeBranches (R T : V) : V :=
  {B ∈ treeBranches R T; ¬ B ≤# (ω : V)}

@[simp] theorem mem_uncountableTreeBranches {R T B : V} :
    B ∈ uncountableTreeBranches R T ↔ IsMaximalChainOn R T B ∧ ¬ B ≤# (ω : V) := by
  simp only [uncountableTreeBranches, mem_sep_iff, mem_treeBranches]

instance uncountableTreeBranches.definable : ℒₛₑₜ-function₂[V] uncountableTreeBranches := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H R T ↦ ∀ B, B ∈ H ↔
    IsMaximalChainOn R T B ∧ ¬ B ≤# (ω : V)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = uncountableTreeBranches (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_uncountableTreeBranches]

def IsKurepaTree (R T : V) : Prop :=
  IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
    HasCountableTreeLevels R T ∧
    hartogs (hartogs (ω : V)) ≤# uncountableTreeBranches R T

instance IsKurepaTree.definable : ℒₛₑₜ-relation[V] IsKurepaTree := by
  unfold IsKurepaTree HasCountableTreeLevels
  definability

end LO.FirstOrder.SetTheory
