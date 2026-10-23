module

public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native omega iteration of a definable class operation needs no
preassigned bounding carrier and no choice of successive values.
Replacement restricts the canonical ordinal-recursive class function
to the whole native omega, including nonstandard internal indices. -/
theorem exists_omega_class_iteration (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) :
    ∃ f : V, IsFunction f ∧ domain f = (ω : V) ∧
      f ‘ (0 : V) = X ∧ ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n) := by
  let S : V → V := IsOrdinal.SuccLimitRecursionStep X F
  have hS : ℒₛₑₜ-function₁[V] S :=
    IsOrdinal.succLimitRecursionStep_definable X F hF
  let f : V := IsOrdinal.transfiniteRecursionValueFnReplacementGraph S hS (ω : V)
  have hf := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec S hS (ω : V)
  letI : IsFunction f := hf.1
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← (show domain f = (ω : V) from hf.2.1)]
    exact IsFunction.mem_function f
  have hValue (n : V) (hn : n ∈ (ω : V)) :
      f ‘ n = IsOrdinal.transfiniteRecursionValueFn S n :=
    value_eq_of_kpair_mem hff
      ((hf.2.2 n hn _).mpr rfl)
  refine ⟨f,hf.1,hf.2.1,?_,?_⟩
  · exact (hValue 0 zero_mem_ω).trans
      (IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn X F hF)
  · intro n hn
    exact (hValue (succ n) (ω_succ_closed hn)).trans
      ((IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn X F hF
        (IsOrdinal.nat hn)).trans (congrArg F (hValue n hn).symm))

/-- Graph certificate for native omega iteration of a class operation. -/
def IsOmegaClassIteration (F : V → V) (X f : V) : Prop :=
  IsFunction f ∧ domain f = (ω : V) ∧ f ‘ (0 : V) = X ∧
    ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsOmegaClassIteration.unique {F : V → V} {X f g : V}
    (hf : IsOmegaClassIteration F X f) (hg : IsOmegaClassIteration F X g) : f = g := by
  have hValues : ∀ n ∈ (ω : V), f ‘ n = g ‘ n := by
    apply naturalNumber_induction (P := fun n ↦ f ‘ n = g ‘ n) (by definability)
    · exact hf.2.2.1.trans hg.2.2.1.symm
    · intro n hn ih
      rw [hf.2.2.2 n hn,hg.2.2.2 n hn,ih]
  letI := hf.1
  letI := hg.1
  have hfRange : f ∈ (range f) ^ (ω : V) := by
    rw [← hf.2.1]
    exact IsFunction.mem_function f
  have hgRange : g ∈ (range g) ^ (ω : V) := by
    rw [← hg.2.1]
    exact IsFunction.mem_function g
  have hfb := mem_function_of_mem_function_of_subset hfRange (subset_union_left (range f) (range g))
  have hgb := mem_function_of_mem_function_of_subset hgRange (subset_union_right (range f) (range g))
  apply function_ext hfb hgb
  intro n hn y _hy hny
  apply (IsFunction.value_eq_iff_kpair_mem (hg.2.1.symm ▸ hn)).mp
  exact (hValues n hn).symm.trans (value_eq_of_kpair_mem hfb hny)

theorem existsUnique_omega_class_iteration (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) : ∃! f, IsOmegaClassIteration F X f := by
  obtain ⟨f,hf⟩ := exists_omega_class_iteration F hF X
  exact ⟨f,hf,fun g hg ↦ hg.unique hf⟩

/-- The unique native iteration graph, with no selection of successive
objects. This can itself be used in further definable constructions. -/
noncomputable def omegaClassIteration (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) : V :=
  Classical.choose (existsUnique_omega_class_iteration F hF X)

theorem omegaClassIteration_spec (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) :
    IsOmegaClassIteration F X (omegaClassIteration F hF X) :=
  (Classical.choose_spec (existsUnique_omega_class_iteration F hF X)).1

instance omegaClassIteration.definable (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) : ℒₛₑₜ-function₁[V] (omegaClassIteration F hF) := by
  have hd : ℒₛₑₜ-relation[V] (fun f X ↦ IsOmegaClassIteration F X f) := by
    letI := hF
    unfold IsOmegaClassIteration
    definability
  apply hd.of_iff
  intro v
  change v 0 = omegaClassIteration F hF (v 1) ↔ IsOmegaClassIteration F (v 1) (v 0)
  constructor
  · intro h
    rw [h]
    exact omegaClassIteration_spec F hF (v 1)
  · intro h
    exact h.unique (omegaClassIteration_spec F hF (v 1))

end LO.FirstOrder.SetTheory
