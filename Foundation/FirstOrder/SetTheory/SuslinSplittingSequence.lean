module

public import Foundation.FirstOrder.SetTheory.SuslinBranchingLevels
public import Foundation.FirstOrder.SetTheory.OrdinalFunctionClosure
public import Foundation.FirstOrder.SetTheory.NormalFunctionRange

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A level-selection function leaves infinitely many extensions between
any two selected levels. -/
def HasInfiniteTreeLevelGaps (R T f κ : V) : Prop :=
  ∀ i ∈ κ, ∀ j ∈ κ, i ∈ j → ∀ x ∈ treeLevel R T (f ‘ i),
    (ω : V) ≤# treeLevelAbove R T x (f ‘ j)

instance HasInfiniteTreeLevelGaps.definable : ℒₛₑₜ-relation₄[V] HasInfiniteTreeLevelGaps := by
  unfold HasInfiniteTreeLevelGaps
  definability

/-- A normal cofinal choice of levels, starting at zero, with infinite gaps.
Closure points of the uniform branching-bound function avoid a separate
transfinite recursion and supply continuity at limit indices automatically. -/
theorem IsSuslinTree.exists_infinite_splitting_sequence {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) :
    ∃ f : V, IsNormalOnCardinal f (hartogs (ω : V)) ∧ f ‘ (∅ : V) = ∅ ∧
      HasInfiniteTreeLevelGaps R T f (hartogs (ω : V)) := by
  let κ := hartogs (ω : V)
  have hκ : IsCardinal κ := hartogs_isCardinal _
  have hω : (ω : V) ∈ κ := (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  have hr : IsRegular κ := hAC.hartogs_isRegular isCardinal_ω (subset_refl _)
  obtain ⟨b,hb,hs⟩ := hAC.select_definable_relation κ κ
    (fun α β ↦ α ∈ β ∧ ∀ x ∈ treeLevel R T α, ∀ γ ∈ κ,
      β ⊆ γ → (ω : V) ≤# treeLevelAbove R T x γ) (by definability)
    (fun α hα ↦ h.uniform_infinite_levelAbove hAC hext hα)
  have hClub := ordinalFunctionClosurePoints_club hAC hκ hr hω hb
  obtain ⟨f,hn,hi⟩ := hClub.exists_normal_enumeration hκ hr (hκ.1.transitive _ hω)
  have hStrict := hn.2.2.2.1
  have hval (i : V) (hi : i ∈ κ) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hStrict.1 _ (value_mem_range hStrict.1 hi)
  have h0κ : (∅ : V) ∈ κ := hκ.1.transitive _ hω _ (by simp)
  have h0C : (∅ : V) ∈ ordinalFunctionClosurePoints b κ :=
    mem_ordinalFunctionClosurePoints.mpr ⟨h0κ,by simp⟩
  have h0R : (∅ : V) ∈ range f := hi.range_eq.symm ▸ h0C
  obtain ⟨i,hi0⟩ := mem_range_iff.mp h0R
  have hiκ := (mem_of_mem_functions hi.mem_function hi0).1
  have hiv := value_eq_of_kpair_mem hi.mem_function hi0
  have hiSub := hStrict.index_subset_value hκ.1 hκ.1 hiκ
  rw [hiv] at hiSub
  have hiEq : i = ∅ := subset_empty_iff_eq_empty.mp hiSub
  have hf0 : f ‘ (∅ : V) = ∅ := hiEq ▸ hiv
  refine ⟨f,hn,hf0,?_⟩
  intro i hiκ j hjκ hij x hx
  have hfi := hval i hiκ
  have hfj := hval j hjκ
  have hjC : f ‘ j ∈ ordinalFunctionClosurePoints b κ :=
    hi.range_eq ▸ value_mem_range hi.mem_function hjκ
  have hBound : b ‘ (f ‘ i) ∈ f ‘ j :=
    (mem_ordinalFunctionClosurePoints.mp hjC).2 _ (hStrict.2 i hiκ j hjκ hij)
  exact (hs _ hfi).2 x hx _ hfj ((hκ.1.of_mem hfj).transitive _ hBound)

end LO.FirstOrder.SetTheory
