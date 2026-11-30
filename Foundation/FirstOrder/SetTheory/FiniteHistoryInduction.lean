module

public import Foundation.FirstOrder.SetTheory.MembershipRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native induction on the interval from zero through k. The step is
only required below k; hence there is no hypothesis on a missing next
entry of a finite graph. -/
theorem naturalNumber_induction_through {k : V} (hk : k ∈ (ω : V))
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (hZero : P 0)
    (hStep : ∀ i ∈ k, P i → P (succ i)) : ∀ i ∈ succ k, P i := by
  letI := hP
  have hAll : ∀ i ∈ (ω : V), i ∈ succ k → P i := by
    apply naturalNumber_induction (P := fun i ↦ i ∈ succ k → P i) (by definability)
    · exact fun _ ↦ hZero
    · intro i _hi ih hs
      have hik : i ∈ k := by
        rcases mem_succ_iff.mp hs with he | hs'
        · exact he ▸ mem_succ_self i
        · exact (IsOrdinal.nat hk).transitive _ hs' i (mem_succ_self i)
      exact hStep i hik (ih (mem_succ_iff.mpr (Or.inr hik)))
  intro i hi
  exact hAll i (IsOrdinal.ω.transitive _ (ω_succ_closed hk) i hi) hi

variable [V ⊧ₘ* 𝗭𝗙]

/-- A functional candidate is exactly the finite restriction of G when
its first entry agrees, and on each adjacent pair agreement propagates.
The candidate is a set in the model, not an external list. -/
theorem classFunctionRestriction_eq_of_finite_recursion
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {k F : V} (hk : k ∈ (ω : V))
    (hF : IsFunction F) (hd : domain F = succ k)
    (hZero : F ‘ (0 : V) = G 0)
    (hStep : ∀ i ∈ k, F ‘ i = G i → F ‘ (succ i) = G (succ i)) :
    F = classFunctionRestriction G hG (succ k) := by
  letI := hG
  have hVal := naturalNumber_induction_through hk (fun i ↦ F ‘ i = G i)
    (by definability) hZero hStep
  apply classFunctionRestriction_eq_of_graph hG hF hd
  intro j hj T
  rw [← IsFunction.value_eq_iff_kpair_mem (hd ▸ hj),hVal j hj]
  exact eq_comm

end LO.FirstOrder.SetTheory
