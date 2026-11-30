module

public import Foundation.FirstOrder.SetTheory.ConstructibleClass
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The relative power set in L, collected by ambient Separation on
the actual power set. It contains precisely the constructible subsets,
not all ambient subsets of a constructible set. -/
noncomputable def constructiblePower (X : V) : V :=
  sep (℘ X) IsConstructible IsConstructible.definable

@[simp] theorem mem_constructiblePower {X Y : V} :
    Y ∈ constructiblePower X ↔ Y ⊆ X ∧ IsConstructible Y := by
  simp only [constructiblePower,mem_sep_iff,mem_power_iff]

instance constructiblePower.definable : ℒₛₑₜ-function₁[V] constructiblePower := by
  have hd : ℒₛₑₜ-relation[V] (fun P X ↦ ∀ Y, Y ∈ P ↔ Y ⊆ X ∧ IsConstructible Y) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = constructiblePower (v 1) ↔ _
  simp only [mem_ext_iff,mem_constructiblePower]

theorem constructiblePower_subset_power (X : V) : constructiblePower X ⊆ ℘ X := sep_subset

theorem mem_constructiblePower_iff_of_constructible {X Y : V} (hY : IsConstructible Y) :
    Y ∈ constructiblePower X ↔ Y ⊆ X := by
  simp only [mem_constructiblePower,hY,and_true]

/-- All constructible subsets of X occur in a common stage, and there
they are exactly the subset defined by the fixed bounded formula Y ⊆ X.
The stage is not assumed closed under ambient power sets. -/
theorem IsConstructible.exists_constructiblePower_definition_stage {X : V}
    (hX : IsConstructible X) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleHierarchy α ∧
      IsSetDefinableSubset (constructibleHierarchy α) (constructiblePower X) := by
  have hSeed : ∀ Y ∈ insert X (constructiblePower X), IsConstructible Y := by
    intro Y hY
    rcases mem_insert.mp hY with rfl | hY
    · exact hX
    · exact (mem_constructiblePower.mp hY).2
  obtain ⟨α,hα,hBound⟩ := exists_constructibleHierarchy_stage_of_subset hSeed
  have hXα : X ∈ constructibleHierarchy α := hBound X (mem_insert.mpr (.inl rfl))
  have hPα : constructiblePower X ⊆ constructibleHierarchy α :=
    fun Y hY ↦ hBound Y (mem_insert.mpr (.inr hY))
  have hTrans := constructibleHierarchy_isTransitive hα
  have hDef : constructiblePower X ∈ definablePowerSet (constructibleHierarchy α) := by
    apply mem_definablePowerSet_of_evalInSet isSubsetOf ![X]
      (fun i ↦ Fin.cases hXα (fun j ↦ Fin.elim0 j) i) hPα
    intro Y hYα
    have hY : IsConstructible Y := isConstructible_of_mem_constructibleHierarchy hα hYα
    have hAbs := isSubsetOf_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![Y,X] Empty.elim
      (fun i ↦ Fin.cases hYα (fun j ↦ Fin.cases hXα (fun k ↦ Fin.elim0 k) j) i)
      (fun i ↦ nomatch i)
    have hSubset : evalInSet (constructibleHierarchy α) ![Y,X] Empty.elim isSubsetOf ↔ Y ⊆ X := by
      simpa only [Defined.eval_iff,Matrix.cons_val_zero,Matrix.cons_val_one] using hAbs
    exact (mem_constructiblePower_iff_of_constructible hY).trans hSubset.symm
  exact ⟨α,hα,hXα,mem_definablePowerSet.mp hDef⟩

/-- L contains its relative power set for every constructible set.
The proof bounds the set of constructible subsets before defining it
over one stage; it does not identify relative and ambient power sets. -/
theorem IsConstructible.constructiblePower {X : V} (hX : IsConstructible X) :
    IsConstructible (constructiblePower X) := by
  obtain ⟨α,hα,_hXα,hDef⟩ := hX.exists_constructiblePower_definition_stage
  apply isConstructible_of_mem_constructibleHierarchy hα.succ
  rw [constructibleHierarchy_succ hα]
  exact mem_definablePowerSet.mpr hDef

/-- The actual internal power-set witness for the transitive class L.
Subset comparison here is ambient, and is absolute on this induced class. -/
theorem IsConstructible.exists_power {X : V} (hX : IsConstructible X) :
    ∃ P : V, IsConstructible P ∧
      ∀ Y, IsConstructible Y → (Y ∈ P ↔ Y ⊆ X) :=
  ⟨SetTheory.constructiblePower X,hX.constructiblePower,
    fun _ hY ↦ mem_constructiblePower_iff_of_constructible hY⟩

end LO.FirstOrder.SetTheory
