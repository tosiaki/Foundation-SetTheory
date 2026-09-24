module

public import Foundation.FirstOrder.SetTheory.BooleanSetDistributivity
public import Foundation.FirstOrder.SetTheory.BooleanQuotientCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A power-set Boolean algebra with its literal set operations recorded. -/
structure IsPowerSetBooleanAlgebraOn (X j m c : V) : Prop where
  algebra : IsBooleanAlgebraOn (℘ X) j m c ∅ X
  join_eq : ∀ a ∈ ℘ X, ∀ b ∈ ℘ X, j ‘ ⟨a, b⟩ₖ = a ∪ b
  meet_eq : ∀ a ∈ ℘ X, ∀ b ∈ ℘ X, m ‘ ⟨a, b⟩ₖ = a ∩ b
  compl_eq : ∀ a ∈ ℘ X, c ‘ a = X \ a

theorem exists_powerSetBooleanAlgebra {X : V} (hX : IsNonempty X) :
    ∃ j m c, IsPowerSetBooleanAlgebraOn X j m c := by
  obtain ⟨j, m, c, h, hj, hm, hc⟩ := (powerSet_isAlgebraOfSubsets X).exists_booleanAlgebra hX
  exact ⟨j, m, c, h, hj, hm, hc⟩

namespace IsPowerSetBooleanAlgebraOn
variable {X j m c : V} (h : IsPowerSetBooleanAlgebraOn X j m c)
include h

theorem difference_eq {a b : V} (ha : a ∈ ℘ X) (hb : b ∈ ℘ X) :
    booleanDifference m c a b = a \ b := by
  unfold booleanDifference
  rw [h.meet_eq a ha _ (h.algebra.compl_mem hb), h.compl_eq b hb]
  ext x
  have hx := mem_power_iff.mp ha x
  simp only [mem_inter_iff, mem_sdiff_iff]
  tauto

theorem ideal {I : V} (hI : IsIdealOn I X) : IsBooleanIdealOn I (℘ X) j m c ∅ X := by
  have hiB : I ⊆ ℘ X := fun a ha ↦ mem_power_iff.mpr (hI.subset_space a ha)
  refine ⟨hiB, hI.empty_mem, hI.space_not_mem, ?_, ?_⟩
  · intro a ha b hb
    rw [h.join_eq a (hiB a ha) b (hiB b hb)]
    exact hI.union_mem a ha b hb
  · intro a ha b hb hba
    exact hI.downward a ha b ((h.algebra.set_order_iff_subset h.meet_eq hb (hiB a ha)).mp hba)

theorem complete : IsCompleteBooleanAlgebraOn (℘ X) j m c ∅ X :=
  h.algebra.complete_of_complete_sets (powerSet_isCompleteAlgebraOfSubsets X) h.meet_eq

theorem cardinalCompleteIdeal {I κ : V} (hI : IsCardinalCompleteIdealOn I X κ) :
    IsCardinalCompleteBooleanIdealOn I (℘ X) j m c ∅ X κ := by
  refine ⟨h.ideal hI.1, fun H hH hSmall b hb ↦ ?_⟩
  have hHB : H ⊆ ℘ X := fun a ha ↦ mem_power_iff.mpr (hI.1.subset_space a (hH a ha))
  have he := h.algebra.booleanJoin_unique hb
    (h.algebra.set_union_isJoin (powerSet_isCompleteAlgebraOfSubsets X) h.meet_eq hHB)
  exact he.symm ▸ hI.2 H hH hSmall

theorem quotient_order_iff {π Q J M C Z O I a b : V}
    (hπ : IsBooleanHomomorphism π (℘ X) Q j m c ∅ X J M C Z O)
    (hQ : IsBooleanAlgebraOn Q J M C Z O) (hKer : booleanKernel π (℘ X) Z = I)
    (ha : a ∈ ℘ X) (hb : b ∈ ℘ X) :
    ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder Q M C Z ↔ a \ b ∈ I := by
  rw [← hπ.difference_mem_kernel_iff h.algebra hQ ha hb, hKer, h.difference_eq ha hb]

end IsPowerSetBooleanAlgebraOn

/-- A nonempty set injecting into X can be enumerated by X, without choice. -/
theorem exists_surjection_of_cardLE {A X : V} (hA : IsNonempty A) (hle : A ≤# X) :
    ∃ f ∈ A ^ X, range f = A := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨g, hg, hinj⟩ := hle
  have hi := inverse_mem_function_of_mem_function_of_injective hg hinj
  let F : V → V := fun x ↦ if x ∈ range g then (inverse g) ‘ x else a
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y x ↦
        (x ∈ range g ∧ y = (inverse g) ‘ x) ∨ (x ∉ range g ∧ y = a)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = (if v 1 ∈ range g then (inverse g) ‘ (v 1) else a) ↔ _
    split_ifs with hv <;> simp [hv]
  have hFa : ∀ x ∈ X, F x ∈ A := by
    intro x hx
    dsimp [F]
    split_ifs with hxg
    · exact range_subset_of_mem_function hi _ (value_mem_range hi hxg)
    · exact ha
  obtain ⟨f, hf, hSpec⟩ := graph_exists_mem_function_of_definableFunction X A F hFd hFa
  have hv (x : V) (hx : x ∈ X) : f ‘ x = F x :=
    value_eq_of_kpair_mem hf ((hSpec x hx _).mpr rfl)
  refine ⟨f, hf, subset_antisymm (range_subset_of_mem_function hf) ?_⟩
  intro b hb
  obtain ⟨x, hx, _⟩ := exists_unique_of_mem_function hg b hb
  have hxX := (mem_of_mem_functions hg hx).2
  have hxg : x ∈ range g := mem_range_iff.mpr ⟨b, hx⟩
  have he : F x = b := by
    simp only [F, if_pos hxg]
    exact value_eq_of_kpair_mem hi (kpair_mem_inverse_iff.mpr hx)
  exact ((hv x hxX).trans he) ▸ value_mem_range hf hxX

end LO.FirstOrder.SetTheory
