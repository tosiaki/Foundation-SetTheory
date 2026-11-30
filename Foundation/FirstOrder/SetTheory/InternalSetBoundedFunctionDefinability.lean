module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFunctionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Uniform definability in an operation parameter. This is the interface
needed for native expression induction: the motive quantifies over native
formula codes, not over external certificate records. -/
theorem IsInternalSetBoundedFunctionElimination.definable_family
    (F : V → V → V) [ℒₛₑₜ-function₂[V] F] :
    Language.DefinableRel₆ ℒₛₑₜ
      (fun c X n t p q ↦ IsInternalSetBoundedFunctionElimination (F c) X n t p q) := by
  unfold IsInternalSetBoundedFunctionElimination
  apply Language.Definable.and
  · definability
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · exact Language.DefinablePred.comp
          (P := fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
          (.projection 2)
      · apply Language.Definable.imp
        · definability
        · apply Language.Definable.imp
          · definability
          · apply Language.Definable.biconditional
            · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                (.projection 2) (.projection 4) (.projection 1) (.projection 0) (.projection 8)
            · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                (.projection 2) (.projection 4) (.projection 1)
                (Language.DefinableFunction₄.comp (F := assignmentPrepend)
                  (.projection 2) (.projection 5)
                  (Language.DefinableFunction₂.comp (F := F) (.projection 3)
                    (Language.DefinableFunction₄.comp (F := internalSetSubstitutionValues)
                      (.projection 2) (.projection 1) (.projection 0) (.projection 6)))
                  (.projection 0)) (.projection 7)

/-- Full native function certificates are a first-order property of
native input arity and an arbitrary definable operation parameter. -/
theorem IsInternalSetBoundedFunctionCertificate.definable_family
    (F : V → V → V) [ℒₛₑₜ-function₂[V] F] :
    ℒₛₑₜ-relation[V] (fun k c ↦ IsInternalSetBoundedFunctionCertificate k (F c)) := by
  unfold IsInternalSetBoundedFunctionCertificate
  apply Language.Definable.and
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · exact Language.DefinablePred.comp
          (P := fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
          (.projection 1)
      · apply Language.Definable.imp
        · definability
        · exact Language.DefinableRel.comp (P := (Membership.mem : V → V → Prop))
            (.projection 1)
            (Language.DefinableFunction₂.comp (F := F) (.projection 3) (.projection 0))
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.exs
        exact Language.Definable.substitution
          (f := ![(fun v : Fin 7 → V ↦ v 6),(fun v ↦ v 4),(fun v ↦ v 3),
            (fun v ↦ v 2),(fun v ↦ v 1),(fun v ↦ v 0)])
          (IsInternalSetBoundedFunctionElimination.definable_family F) (by
            intro i
            exact Fin.cases (.projection 6) (fun i ↦ Fin.cases (.projection 4) (fun i ↦
              Fin.cases (.projection 3) (fun i ↦ Fin.cases (.projection 2) (fun i ↦
                Fin.cases (.projection 1) (fun i ↦ Fin.cases (.projection 0)
                  (fun j ↦ Fin.elim0 j) i) i) i) i) i) i)

end LO.FirstOrder.SetTheory
