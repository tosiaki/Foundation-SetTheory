module

public import Foundation.FirstOrder.SetTheory.BooleanAntichain

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Regularity means preservation of maximal antichains, with maximality
in the source computed using the restricted operations. -/
def IsRegularBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  IsBooleanSubalgebraOn A B j m c z o ∧ ∀ H : V,
    IsMaximalBooleanAntichainOn H A (m ↾ (A ×ˢ A)) z → IsMaximalBooleanAntichainOn H B m z

instance IsRegularBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsRegularBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsRegularBooleanSubalgebraOn
  apply Language.Definable.and
  · exact IsBooleanSubalgebraOn.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel₄.comp (P := IsMaximalBooleanAntichainOn)
        (by definability) (by definability) (by definability) (by definability)
    · exact Language.DefinableRel₄.comp (P := IsMaximalBooleanAntichainOn)
        (by definability) (by definability) (by definability) (by definability)

theorem IsBooleanSubalgebraOn.antichain_restrict_iff {A B j m c z o H : V}
    (hA : IsBooleanSubalgebraOn A B j m c z o) (hB : IsBooleanAlgebraOn B j m c z o) (hH : H ⊆ A) :
    IsBooleanAntichainOn H A (m ↾ (A ×ˢ A)) z ↔ IsBooleanAntichainOn H B m z := by
  have hS := hA.isBooleanAlgebra_restrict hB
  constructor
  · intro hh
    refine ⟨subset_trans hH hA.1, hh.2.1, ?_⟩
    intro a ha b hb hab
    have he := hh.2.2 a ha b hb hab
    rw [restrict_value_eq_on_domain hB.meet_function hS.meet_function
      (kpair_mem_iff.mpr ⟨hH a ha, hH b hb⟩)] at he
    exact he
  · intro hh
    refine ⟨hH, hh.2.1, ?_⟩
    intro a ha b hb hab
    rw [restrict_value_eq_on_domain hB.meet_function hS.meet_function
      (kpair_mem_iff.mpr ⟨hH a ha, hH b hb⟩)]
    exact hh.2.2 a ha b hb hab

theorem IsCompleteBooleanSubalgebraOn.isRegular {A B j m c z o : V}
    (h : IsCompleteBooleanSubalgebraOn A B j m c z o) : IsRegularBooleanSubalgebraOn A B j m c z o := by
  refine ⟨h.2.1, ?_⟩
  intro H hH
  have hS := h.2.1.isBooleanAlgebra_restrict h.1.1
  have hAnti := (h.2.1.antichain_restrict_iff h.1.1 hH.1.1).mp hH.1
  apply (h.1.1.maximalAntichain_iff_join_one hAnti).mpr
  exact h.join_in_ambient hH.1.1 ((hS.maximalAntichain_iff_join_one hH.1).mp hH)

/-- Density alone implies regularity, without completeness of either
algebra and without any choice principle. A nonzero ambient element
disjoint from the antichain would have a nonzero source element below it. -/
theorem IsDenseBooleanSubalgebraOn.isRegular {A B j m c z o : V}
    (hA : IsDenseBooleanSubalgebraOn A B j m c z o) (hB : IsBooleanAlgebraOn B j m c z o) :
    IsRegularBooleanSubalgebraOn A B j m c z o := by
  refine ⟨hA.1, ?_⟩
  intro H hH
  have hS := hA.1.isBooleanAlgebra_restrict hB
  have hAnti := (hA.1.antichain_restrict_iff hB hH.1.1).mp hH.1
  apply (hB.maximalAntichain_iff_no_disjoint hAnti).mpr
  intro b hb hDis
  by_contra hbNe
  obtain ⟨a, ha, haNe, hab⟩ := hA.2 b hb hbNe
  have haB := hA.1.1 a ha
  apply haNe
  apply (hS.maximalAntichain_iff_no_disjoint hH.1).mp hH a ha
  intro x hx
  have hxA := hH.1.1 x hx
  have hxB := hA.1.1 x hxA
  rw [restrict_value_eq_on_domain hB.meet_function hS.meet_function (kpair_mem_iff.mpr ⟨hxA, ha⟩)]
  have hLe : ⟨m ‘ ⟨x, a⟩ₖ, m ‘ ⟨x, b⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    letI := hB.carrierAlgebra
    change (⟨x, hxB⟩ : {t : V // t ∈ B}) ⊓ ⟨a, haB⟩ ≤
      (⟨x, hxB⟩ : {t : V // t ∈ B}) ⊓ ⟨b, hb⟩
    exact inf_le_inf_left _ (show (⟨a, haB⟩ : {t : V // t ∈ B}) ≤ ⟨b, hb⟩ from hab)
  rw [hDis x hx] at hLe
  exact hB.order_antisymm (hB.meet_mem hxB haB) hB.zero_mem hLe (hB.zero_le (hB.meet_mem hxB haB))

end LO.FirstOrder.SetTheory
