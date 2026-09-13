module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteSubalgebra
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Preservation of every existing set-indexed bound. Neither source nor
target is assumed complete in this predicate. Empty families are included. -/
def PreservesBooleanBounds (f B D m c z M C Z : V) : Prop :=
  ∀ H : V, H ⊆ B → ∀ s : V,
    (IsBooleanJoin B m c z H s → IsBooleanJoin D M C Z (f “ H) (f ‘ s)) ∧
    (IsBooleanMeet B m c z H s → IsBooleanMeet D M C Z (f “ H) (f ‘ s))

instance PreservesBooleanBounds.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 9 → V ↦ PreservesBooleanBounds (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) := by
  unfold PreservesBooleanBounds
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.all
    apply Language.Definable.and
    · apply Language.Definable.imp
      · exact IsBooleanJoin.definable.retraction ![3, 5, 6, 7, 1, 0]
      · exact Language.Definable.substitution
          (f := ![(fun v : Fin 11 → V ↦ v 4), (fun v ↦ v 8), (fun v ↦ v 9),
            (fun v ↦ v 10), (fun v ↦ image (v 2) (v 1)), (fun v ↦ value (v 2) (v 0))])
          IsBooleanJoin.definable (by intro i; fin_cases i <;> definability)
    · apply Language.Definable.imp
      · exact IsBooleanMeet.definable.retraction ![3, 5, 6, 7, 1, 0]
      · exact Language.Definable.substitution
          (f := ![(fun v : Fin 11 → V ↦ v 4), (fun v ↦ v 8), (fun v ↦ v 9),
            (fun v ↦ v 10), (fun v ↦ image (v 2) (v 1)), (fun v ↦ value (v 2) (v 0))])
          IsBooleanMeet.definable (by intro i; fin_cases i <;> definability)

def IsCompleteBooleanHomomorphism (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanHomomorphism f B D j m c z o J M C Z O ∧ PreservesBooleanBounds f B D m c z M C Z

/-- A complete embedding is still injective; completeness alone does not
turn a homomorphism into an embedding. -/
def IsCompleteBooleanEmbedding (f B D j m c z o J M C Z O : V) : Prop :=
  IsCompleteBooleanHomomorphism f B D j m c z o J M C Z O ∧ Injective f

instance IsCompleteBooleanHomomorphism.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 13 → V ↦ IsCompleteBooleanHomomorphism (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsCompleteBooleanHomomorphism
  apply Language.Definable.and
  · exact IsBooleanHomomorphism.definable
  · exact PreservesBooleanBounds.definable.retraction ![0, 1, 2, 4, 5, 6, 9, 10, 11]

instance IsCompleteBooleanEmbedding.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 13 → V ↦ IsCompleteBooleanEmbedding (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsCompleteBooleanEmbedding
  apply Language.Definable.and
  · exact IsCompleteBooleanHomomorphism.definable
  · definability

theorem function_value_mem_image {f B D H a : V} (hf : f ∈ D ^ B) (haB : a ∈ B) (ha : a ∈ H) :
    f ‘ a ∈ f “ H := by
  obtain ⟨b, hab, _⟩ := exists_unique_of_mem_function hf a haB
  exact mem_image_iff.mpr ⟨a, ha, (value_eq_of_kpair_mem hf hab).symm ▸ hab⟩

namespace IsBooleanIsomorphism
variable {f B D j m c z o J M C Z O : V}
variable (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
variable (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O)
include hf hB hD

theorem preserves_join {H s : V} (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s) :
    IsBooleanJoin D M C Z (f “ H) (f ‘ s) := by
  have hHom := hf.1.1
  refine ⟨⟨hHom.value_mem hs.1.1, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hay]
    exact hHom.preserves_order hB hD (hH a ha) hs.1.1 (hs.1.2 a ha)
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hy.1)
    apply hHom.preserves_order hB hD hs.1.1 hb
    apply hs.2 b ⟨hb, ?_⟩
    intro a ha
    exact (hHom.order_iff_of_injective hB hD hf.1.2 (hH a ha) hb).mp
      (hy.2 _ (function_value_mem_image hHom.mem_function (hH a ha) ha))

theorem preserves_meet {H s : V} (hH : H ⊆ B) (hs : IsBooleanMeet B m c z H s) :
    IsBooleanMeet D M C Z (f “ H) (f ‘ s) := by
  have hHom := hf.1.1
  refine ⟨⟨hHom.value_mem hs.1.1, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hay]
    exact hHom.preserves_order hB hD hs.1.1 (hH a ha) (hs.1.2 a ha)
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hy.1)
    apply hHom.preserves_order hB hD hb hs.1.1
    apply hs.2 b ⟨hb, ?_⟩
    intro a ha
    exact (hHom.order_iff_of_injective hB hD hf.1.2 hb (hH a ha)).mp
      (hy.2 _ (function_value_mem_image hHom.mem_function (hH a ha) ha))

theorem isCompleteHomomorphism : IsCompleteBooleanHomomorphism f B D j m c z o J M C Z O :=
  ⟨hf.1.1, fun H hH s ↦ ⟨hf.preserves_join hB hD hH, hf.preserves_meet hB hD hH⟩⟩

theorem isCompleteEmbedding : IsCompleteBooleanEmbedding f B D j m c z o J M C Z O :=
  ⟨hf.isCompleteHomomorphism hB hD, hf.1.2⟩
end IsBooleanIsomorphism

end LO.FirstOrder.SetTheory
