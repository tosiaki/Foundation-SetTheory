module

public import Foundation.FirstOrder.SetTheory.DefinablePowerSet
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The ordinal trace of a set, formed by ambient Separation. -/
noncomputable def ordinalPart (A : V) : V := sep A IsOrdinal IsOrdinal.definable

@[simp] theorem mem_ordinalPart {A α : V} :
    α ∈ ordinalPart A ↔ α ∈ A ∧ IsOrdinal α := mem_sep_iff

instance ordinalPart.definable : ℒₛₑₜ-function₁[V] ordinalPart := by
  have hd : ℒₛₑₜ-relation[V] (fun B A ↦ ∀ x, x ∈ B ↔ x ∈ A ∧ IsOrdinal x) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalPart (v 1) ↔ _
  simp only [mem_ext_iff,mem_ordinalPart]

theorem ordinalPart_subset (A : V) : ordinalPart A ⊆ A := sep_subset

/-- The ordinals in a transitive set themselves form an ordinal. -/
theorem IsTransitive.ordinalPart_isOrdinal {A : V} (hA : IsTransitive A) :
    IsOrdinal (ordinalPart A) := by
  refine { transitive := ?_, trichotomy := ?_ }
  · intro α hα β hβα
    obtain ⟨hαA,hαOrd⟩ := mem_ordinalPart.mp hα
    exact mem_ordinalPart.mpr ⟨hA.transitive α hαA β hβα,hαOrd.of_mem hβα⟩
  · intro α hα β hβ
    letI := (mem_ordinalPart.mp hα).2
    letI := (mem_ordinalPart.mp hβ).2
    exact IsOrdinal.mem_trichotomy α β

variable [V ⊧ₘ* 𝗭𝗙]

/-- Ordinalhood is membership-bounded, so its interpretation in a
transitive carrier defines precisely the ambient ordinal trace. This
uses one fixed bounded formula, not a uniform ambient truth predicate
or an external syntax enumeration. -/
theorem IsTransitive.ordinalPart_mem_definablePowerSet {A : V} (hA : IsTransitive A) :
    ordinalPart A ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_evalInSet IsOrdinal.dfn (![] : Fin 0 → V)
    (fun i ↦ Fin.elim0 i) (ordinalPart_subset A)
  intro x hx
  have hAbs := isOrdinal_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hA.transitive a ha b hb) ![x] Empty.elim
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.elim0 j) i) (fun i ↦ nomatch i)
  simpa only [mem_ordinalPart,hx,true_and,Defined.eval_iff,Matrix.cons_val_zero] using hAbs.symm

end LO.FirstOrder.SetTheory
