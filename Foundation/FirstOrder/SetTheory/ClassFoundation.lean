module

public import Foundation.FirstOrder.SetTheory.TransitiveClosure

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Separation and Foundation give a class-minimal element whenever the
class meets a transitive set. Minimality is in the whole class, not just
in its intersection with the bounding set. -/
theorem exists_mem_minimal_of_isTransitive (P : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) {T : V} (hT : IsTransitive T)
    (hNonempty : ∃ a ∈ T, P a) :
    ∃ x ∈ T, P x ∧ ∀ y ∈ x, ¬ P y := by
  letI := hP
  let S : V := {x ∈ T ; P x}
  obtain ⟨a, haT, haP⟩ := hNonempty
  have haS : a ∈ S := mem_sep_iff.mpr ⟨haT, haP⟩
  letI : IsNonempty S := ⟨a, haS⟩
  obtain ⟨x, hxS, hMin⟩ := foundation S
  obtain ⟨hxT, hxP⟩ := mem_sep_iff.mp hxS
  refine ⟨x, hxT, hxP, ?_⟩
  intro y hyx hyP
  have hyS : y ∈ S := mem_sep_iff.mpr ⟨hT.transitive x hxT y hyx, hyP⟩
  exact hMin y hyS hyx

variable [V ⊧ₘ* 𝗭𝗙]

/-- A localized version: starting from any class member, find a minimal
member in the transitive closure of its singleton. No choice is needed. -/
theorem exists_mem_minimal_in_transitiveClosure (P : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) {a : V} (ha : P a) :
    ∃ x ∈ transitiveClosure ({a} : V), P x ∧ ∀ y ∈ x, ¬ P y :=
  exists_mem_minimal_of_isTransitive P hP inferInstance
    ⟨a, subset_transitiveClosure ({a} : V) a (by simp), ha⟩

/-- Every nonempty definable class has a membership-minimal element.
This is an internal ZF statement, not external well-foundedness of a model. -/
theorem exists_mem_minimal_of_definable (P : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) (hNonempty : ∃ a : V, P a) :
    ∃ x : V, P x ∧ ∀ y ∈ x, ¬ P y := by
  obtain ⟨a, ha⟩ := hNonempty
  obtain ⟨x, _, hx, hMin⟩ := exists_mem_minimal_in_transitiveClosure P hP ha
  exact ⟨x, hx, hMin⟩

end LO.FirstOrder.SetTheory
