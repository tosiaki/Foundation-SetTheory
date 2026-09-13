module

public import Foundation.FirstOrder.SetTheory.BooleanCompletion

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Closure under bounds computed in the ambient algebra, not merely
existence of bounds in the induced order on the subalgebra. -/
def BooleanBoundsClosed (A B m c z : V) : Prop :=
  ∀ H : V, H ⊆ A → ∀ s : V,
    (IsBooleanJoin B m c z H s → s ∈ A) ∧ (IsBooleanMeet B m c z H s → s ∈ A)

instance BooleanBoundsClosed.definable : ℒₛₑₜ-relation₅[V] BooleanBoundsClosed := by
  unfold BooleanBoundsClosed
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.all
    apply Language.Definable.and
    · unfold IsBooleanJoin BooleanUpperBound booleanOrder booleanDifference
      definability
    · unfold IsBooleanMeet BooleanLowerBound booleanOrder booleanDifference
      definability

def IsCompleteBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  IsCompleteBooleanAlgebraOn B j m c z o ∧ IsBooleanSubalgebraOn A B j m c z o ∧
    BooleanBoundsClosed A B m c z

instance IsCompleteBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsCompleteBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsCompleteBooleanSubalgebraOn
  apply Language.Definable.and
  · exact IsCompleteBooleanAlgebraOn.definable.retraction ![1, 2, 3, 4, 5, 6]
  · apply Language.Definable.and
    · exact IsBooleanSubalgebraOn.definable
    · definability

namespace IsBooleanSubalgebraOn
variable {A B j m c z o : V} (hA : IsBooleanSubalgebraOn A B j m c z o)
variable (hB : IsBooleanAlgebraOn B j m c z o)
include hA hB

theorem restricted_order_iff {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    ⟨a, b⟩ₖ ∈ booleanOrder A (m ↾ (A ×ˢ A)) (c ↾ A) z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  have hAA := hA.isBooleanAlgebra_restrict hB
  rw [hAA.order_iff_meet_eq ha hb, hB.order_iff_meet_eq (hA.1 a ha) (hA.1 b hb),
    restrict_value_eq_on_domain hB.meet_function hAA.meet_function (kpair_mem_iff.mpr ⟨ha, hb⟩)]

theorem join_restrict {H s : V} (hH : H ⊆ A) (hs : s ∈ A) (hJoin : IsBooleanJoin B m c z H s) :
    IsBooleanJoin A (m ↾ (A ×ˢ A)) (c ↾ A) z H s := by
  refine ⟨⟨hs, fun a ha ↦ (hA.restricted_order_iff hB (hH a ha) hs).mpr (hJoin.1.2 a ha)⟩, ?_⟩
  intro d hd
  apply (hA.restricted_order_iff hB hs hd.1).mpr
  exact hJoin.2 d ⟨hA.1 d hd.1, fun a ha ↦ (hA.restricted_order_iff hB (hH a ha) hd.1).mp (hd.2 a ha)⟩

theorem meet_restrict {H s : V} (hH : H ⊆ A) (hs : s ∈ A) (hMeet : IsBooleanMeet B m c z H s) :
    IsBooleanMeet A (m ↾ (A ×ˢ A)) (c ↾ A) z H s := by
  refine ⟨⟨hs, fun a ha ↦ (hA.restricted_order_iff hB hs (hH a ha)).mpr (hMeet.1.2 a ha)⟩, ?_⟩
  intro d hd
  apply (hA.restricted_order_iff hB hd.1 hs).mpr
  exact hMeet.2 d ⟨hA.1 d hd.1, fun a ha ↦ (hA.restricted_order_iff hB hd.1 (hH a ha)).mp (hd.2 a ha)⟩
end IsBooleanSubalgebraOn

namespace IsCompleteBooleanSubalgebraOn
variable {A B j m c z o : V} (h : IsCompleteBooleanSubalgebraOn A B j m c z o)
include h

theorem isComplete_restrict : IsCompleteBooleanAlgebraOn A (j ↾ (A ×ˢ A)) (m ↾ (A ×ˢ A)) (c ↾ A) z o := by
  refine ⟨h.2.1.isBooleanAlgebra_restrict h.1.1, ?_⟩
  intro H hH
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h.1.2 H (subset_trans hH h.2.1.1)
  exact ⟨⟨s, h.2.1.join_restrict h.1.1 hH ((h.2.2 H hH s).1 hs) hs⟩,
    ⟨t, h.2.1.meet_restrict h.1.1 hH ((h.2.2 H hH t).2 ht) ht⟩⟩

theorem join_in_ambient {H s : V} (hH : H ⊆ A)
    (hs : IsBooleanJoin A (m ↾ (A ×ˢ A)) (c ↾ A) z H s) : IsBooleanJoin B m c z H s := by
  obtain ⟨t, ht⟩ := (h.1.2 H (subset_trans hH h.2.1.1)).1
  have he := h.isComplete_restrict.1.booleanJoin_unique
    (h.2.1.join_restrict h.1.1 hH ((h.2.2 H hH t).1 ht) ht) hs
  exact he ▸ ht

theorem meet_in_ambient {H s : V} (hH : H ⊆ A)
    (hs : IsBooleanMeet A (m ↾ (A ×ˢ A)) (c ↾ A) z H s) : IsBooleanMeet B m c z H s := by
  obtain ⟨t, ht⟩ := (h.1.2 H (subset_trans hH h.2.1.1)).2
  have he := h.isComplete_restrict.1.booleanMeet_unique
    (h.2.1.meet_restrict h.1.1 hH ((h.2.2 H hH t).2 ht) ht) hs
  exact he ▸ ht
end IsCompleteBooleanSubalgebraOn

namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h
theorem self_completeSubalgebra : IsCompleteBooleanSubalgebraOn B B j m c z o :=
  ⟨h, h.1.self_subalgebra, fun _ _ _ ↦ ⟨fun hs ↦ hs.1.1, fun hs ↦ hs.1.1⟩⟩

/-- The empty intersection is the ambient algebra B. -/
theorem completeSubalgebra_intersectionWithin {K : V}
    (hK : ∀ A ∈ K, IsCompleteBooleanSubalgebraOn A B j m c z o) :
    IsCompleteBooleanSubalgebraOn (intersectionWithin B K) B j m c z o := by
  refine ⟨h, h.1.subalgebra_intersectionWithin (fun A hA ↦ (hK A hA).2.1), ?_⟩
  intro H hH s
  have hHA : ∀ A ∈ K, H ⊆ A := fun A hA x hx ↦ (mem_intersectionWithin.mp (hH x hx)).2 A hA
  exact ⟨fun hs ↦ mem_intersectionWithin.mpr ⟨hs.1.1, fun A hA ↦ ((hK A hA).2.2 H (hHA A hA) s).1 hs⟩,
    fun hs ↦ mem_intersectionWithin.mpr ⟨hs.1.1, fun A hA ↦ ((hK A hA).2.2 H (hHA A hA) s).2 hs⟩⟩
end IsCompleteBooleanAlgebraOn

noncomputable def completeBooleanSubalgebrasContaining (S B j m c z o : V) : V :=
  sep (℘ B) (fun A ↦ IsCompleteBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A)
    (by
      unfold IsCompleteBooleanSubalgebraOn
      apply Language.Definable.and
      · apply Language.Definable.and
        · exact Language.Definable.const _
        · apply Language.Definable.and
          · unfold IsBooleanSubalgebraOn
            definability
          · exact Language.DefinableRel₅.comp (P := BooleanBoundsClosed)
              (by definability) (by definability) (by definability) (by definability) (by definability)
      · definability)

@[simp] theorem mem_completeBooleanSubalgebrasContaining {S B j m c z o A : V} :
    A ∈ completeBooleanSubalgebrasContaining S B j m c z o ↔
      IsCompleteBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A := by
  simp only [completeBooleanSubalgebrasContaining, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.2.1.1, h⟩⟩

instance completeBooleanSubalgebrasContaining.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ completeBooleanSubalgebrasContaining (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ A,
      A ∈ v 0 ↔ IsCompleteBooleanSubalgebraOn A (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∧ v 1 ⊆ A) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · definability
    · apply Language.Definable.and
      · exact IsCompleteBooleanSubalgebraOn.definable.retraction ![0, 3, 4, 5, 6, 7, 8]
      · definability
  apply hd.of_iff
  intro v
  change v 0 = completeBooleanSubalgebrasContaining (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_completeBooleanSubalgebrasContaining]

noncomputable def completelyGeneratedBooleanSubalgebra (S B j m c z o : V) : V :=
  intersectionWithin B (completeBooleanSubalgebrasContaining S B j m c z o)

instance completelyGeneratedBooleanSubalgebra.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ completelyGeneratedBooleanSubalgebra (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold completelyGeneratedBooleanSubalgebra
  exact Language.DefinableFunction₂.comp (F := intersectionWithin) (by definability)
    completeBooleanSubalgebrasContaining.definable

namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h
theorem completelyGenerated_isCompleteSubalgebra (S : V) :
    IsCompleteBooleanSubalgebraOn (completelyGeneratedBooleanSubalgebra S B j m c z o) B j m c z o :=
  h.completeSubalgebra_intersectionWithin (fun A hA ↦ (mem_completeBooleanSubalgebrasContaining.mp hA).1)

theorem subset_completelyGenerated {S : V} (hS : S ⊆ B) :
    S ⊆ completelyGeneratedBooleanSubalgebra S B j m c z o :=
  fun x hx ↦ mem_intersectionWithin.mpr ⟨hS x hx, fun A hA ↦ (mem_completeBooleanSubalgebrasContaining.mp hA).2 x hx⟩

theorem completelyGenerated_least {S A : V} (hA : IsCompleteBooleanSubalgebraOn A B j m c z o) (hSA : S ⊆ A) :
    completelyGeneratedBooleanSubalgebra S B j m c z o ⊆ A :=
  fun x hx ↦ (mem_intersectionWithin.mp hx).2 A (mem_completeBooleanSubalgebrasContaining.mpr ⟨hA, hSA⟩)

theorem completelyGenerated_unique {S A : V} (hS : S ⊆ B)
    (hA : IsCompleteBooleanSubalgebraOn A B j m c z o) (hSA : S ⊆ A)
    (hLeast : ∀ D : V, IsCompleteBooleanSubalgebraOn D B j m c z o → S ⊆ D → A ⊆ D) :
    A = completelyGeneratedBooleanSubalgebra S B j m c z o :=
  subset_antisymm (hLeast _ (h.completelyGenerated_isCompleteSubalgebra S) (h.subset_completelyGenerated hS))
    (h.completelyGenerated_least hA hSA)
end IsCompleteBooleanAlgebraOn

end LO.FirstOrder.SetTheory
