module

public import Foundation.FirstOrder.SetTheory.BooleanDistributivityDense
public import Foundation.FirstOrder.SetTheory.BooleanDistributivityRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance BooleanOpenDenseIntersectionProperty.definable :
    ℒₛₑₜ-relation₅[V] BooleanOpenDenseIntersectionProperty := by
  unfold BooleanOpenDenseIntersectionProperty
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  apply Language.Definable.imp
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    exact Language.Definable.substitution
      (f := ![(fun v : Fin 7 → V ↦ value (v 1) (v 0)),
        (fun v ↦ v 2), (fun v ↦ v 3), (fun v ↦ v 4), (fun v ↦ v 5)])
      IsOpenDenseBooleanSubset.definable (by intro i; fin_cases i <;> definability)
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 6 → V ↦ booleanOpenIntersection (v 0) (v 5) (v 1) (v 4)),
        (fun v ↦ v 1), (fun v ↦ v 2), (fun v ↦ v 3), (fun v ↦ v 4)])
      IsOpenDenseBooleanSubset.definable (by
        intro i
        fin_cases i
        · exact Language.DefinableFunction₄.comp (F := booleanOpenIntersection)
            (by definability) (by definability) (by definability) (by definability)
        all_goals definability)

instance BooleanPartitionRefinementProperty.definable : Language.DefinableRel₆ ℒₛₑₜ
    (BooleanPartitionRefinementProperty (V := V)) := by
  unfold BooleanPartitionRefinementProperty
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  apply Language.Definable.imp
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    exact Language.Definable.substitution
      (f := ![(fun v : Fin 8 → V ↦ value (v 1) (v 0)), (fun v ↦ v 2),
        (fun v ↦ v 3), (fun v ↦ v 4), (fun v ↦ v 5), (fun v ↦ v 6)])
      IsBooleanPartitionOf.definable (by intro i; fin_cases i <;> definability)
  · apply Language.Definable.exs
    apply Language.Definable.and
    · exact IsBooleanPartitionOf.definable.retraction ![0, 2, 3, 4, 5, 6]
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    exact Language.Definable.substitution
      (f := ![(fun v : Fin 9 → V ↦ v 1), (fun v ↦ value (v 2) (v 0)),
        (fun v ↦ v 3), (fun v ↦ v 4), (fun v ↦ v 5), (fun v ↦ v 6)])
      IsBooleanRefinement.definable (by intro i; fin_cases i <;> definability)

variable [V ⊧ₘ* 𝗭𝗙]
namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o I κ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

theorem openDenseIntersection_of_cardinalDistributive
    (hd : IsCardinalDistributiveBooleanAlgebraOn B j m c z o κ) :
    BooleanOpenDenseIntersectionProperty B m c z κ :=
  h.openDenseIntersection_of_distributive hd.2.2

theorem distributive_iff_openDenseIntersection (hAC : HasChoice V) :
    BooleanIndexedDistributive B m c z I ↔ BooleanOpenDenseIntersectionProperty B m c z I :=
  ⟨h.openDenseIntersection_of_distributive, fun hd ↦
    h.1.distributive_of_partitionRefinement hAC
      (h.1.partitionRefinement_of_openDenseIntersection hAC hd)⟩

theorem distributive_iff_partitionRefinement (hAC : HasChoice V) :
    BooleanIndexedDistributive B m c z I ↔ BooleanPartitionRefinementProperty B m c z o I :=
  ⟨fun hd ↦ h.1.partitionRefinement_of_openDenseIntersection hAC
    (h.openDenseIntersection_of_distributive hd), h.1.distributive_of_partitionRefinement hAC⟩

theorem cardinalDistributive_iff_openDenseIntersection (hAC : HasChoice V) (hκ : IsCardinal κ) :
    IsCardinalDistributiveBooleanAlgebraOn B j m c z o κ ↔
      BooleanOpenDenseIntersectionProperty B m c z κ :=
  ⟨fun hd ↦ h.openDenseIntersection_of_distributive hd.2.2,
    fun hd ↦ ⟨h.1, hκ, (h.distributive_iff_openDenseIntersection hAC).mpr hd⟩⟩

theorem cardinalDistributive_iff_partitionRefinement (hAC : HasChoice V) (hκ : IsCardinal κ) :
    IsCardinalDistributiveBooleanAlgebraOn B j m c z o κ ↔
      BooleanPartitionRefinementProperty B m c z o κ :=
  ⟨fun hd ↦ (h.distributive_iff_partitionRefinement hAC).mp hd.2.2,
    fun hd ↦ ⟨h.1, hκ, (h.distributive_iff_partitionRefinement hAC).mpr hd⟩⟩

end IsCompleteBooleanAlgebraOn
end LO.FirstOrder.SetTheory
