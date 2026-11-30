module

public import Foundation.FirstOrder.SetTheory.LevyGodelClosure
public import Foundation.FirstOrder.SetTheory.OrderedImageWellOrder
public import Foundation.FirstOrder.SetTheory.WellOrderDisjointSum
public import Foundation.FirstOrder.SetTheory.WellOrderEndExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Operation labels are (index,arity tag): the five binary operations
precede the five unary operations. -/
noncomputable def godelOrderingLabelDomain : V := (5 : V) ×ˢ (2 : V)

noncomputable def godelOrderingLabelOrder : V :=
  orderProdRel (IsOrdinal.memRelOn (5 : V)) 5 (IsOrdinal.memRelOn (2 : V)) 2

/-- Codes are ((label,second argument),first argument), so the existing
second-coordinate-priority product order gives first-argument priority. -/
noncomputable def godelOrderingCodeDomain (S : V) : V :=
  (godelOrderingLabelDomain ×ˢ S) ×ˢ S

noncomputable def godelOrderingCodeOrder (R S : V) : V :=
  orderProdRel (orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain R S)
    (godelOrderingLabelDomain ×ˢ S) R S

noncomputable def godelOrderingLabelValue (l a b : V) : V :=
  by
    classical
    exact if kpair.π₂ l = (0 : V) then internalGodelBinaryValue (kpair.π₁ l) a b
      else internalGodelUnaryValue (kpair.π₁ l) a

instance godelOrderingLabelValue.definable :
    ℒₛₑₜ-function₃[V] godelOrderingLabelValue := by
  have h : ℒₛₑₜ-relation₄[V] (fun z l a b : V ↦
      (kpair.π₂ l = (0 : V) ∧ z = internalGodelBinaryValue (kpair.π₁ l) a b) ∨
      (kpair.π₂ l ≠ (0 : V) ∧ z = internalGodelUnaryValue (kpair.π₁ l) a)) := by
    definability
  apply h.of_iff
  intro w
  change (w 0 = godelOrderingLabelValue (w 1) (w 2) (w 3)) ↔ _
  unfold godelOrderingLabelValue
  split_ifs <;> simp_all

noncomputable def godelOrderingCodeValue (c : V) : V :=
  godelOrderingLabelValue (kpair.π₁ (kpair.π₁ c)) (kpair.π₂ c)
    (kpair.π₂ (kpair.π₁ c))

instance godelOrderingCodeValue.definable :
    ℒₛₑₜ-function₁[V] godelOrderingCodeValue := by
  unfold godelOrderingCodeValue
  definability

noncomputable def godelOrderingEvaluation (S : V) : V :=
  classFunctionRestriction godelOrderingCodeValue godelOrderingCodeValue.definable
    (godelOrderingCodeDomain S)

instance godelOrderingCodeDomain.definable :
    ℒₛₑₜ-function₁[V] godelOrderingCodeDomain := by
  unfold godelOrderingCodeDomain
  definability

instance godelOrderingCodeOrder.definable :
    ℒₛₑₜ-function₂[V] godelOrderingCodeOrder := by
  unfold godelOrderingCodeOrder
  apply Language.DefinableFunction₄.comp
  · exact Language.DefinableFunction₄.comp
      (Language.DefinableFunction.const godelOrderingLabelOrder)
      (Language.DefinableFunction.const godelOrderingLabelDomain)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
  · exact Language.DefinableFunction₂.comp
      (Language.DefinableFunction.const godelOrderingLabelDomain)
      (Language.DefinableFunction.projection 1)
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.projection 1

instance godelOrderingEvaluation.definable :
    ℒₛₑₜ-function₁[V] godelOrderingEvaluation := by
  letI : ℒₛₑₜ-function₁[V] (fun X : V ↦ classFunctionRestriction
      godelOrderingCodeValue godelOrderingCodeValue.definable X) :=
    classFunctionRestriction.definable (godelOrderingCodeValue : V → V)
      godelOrderingCodeValue.definable
  exact Language.DefinableFunction₁.comp (F := classFunctionRestriction
    godelOrderingCodeValue godelOrderingCodeValue.definable)
    godelOrderingCodeDomain.definable

@[simp] theorem domain_godelOrderingEvaluation (S : V) :
    domain (godelOrderingEvaluation S) = godelOrderingCodeDomain S :=
  domain_classFunctionRestriction _ _ _

theorem mem_godelOrderingEvaluation {S p : V} :
    p ∈ godelOrderingEvaluation S ↔
      ∃ c ∈ godelOrderingCodeDomain S, p = ⟨c,godelOrderingCodeValue c⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_godelOrderingEvaluation {S c y : V} :
    ⟨c,y⟩ₖ ∈ godelOrderingEvaluation S ↔
      c ∈ godelOrderingCodeDomain S ∧ y = godelOrderingCodeValue c :=
  kpair_mem_classFunctionRestriction

instance godelOrderingEvaluation.isFunction (S : V) : IsFunction (godelOrderingEvaluation S) :=
  classFunctionRestriction.isFunction _ _ _

/-- Previously unseen primitive outputs, not all outputs. -/
noncomputable def godelOrderingNew (S : V) : V := range (godelOrderingEvaluation S) \ S

instance godelOrderingNew.definable : ℒₛₑₜ-function₁[V] godelOrderingNew := by
  unfold godelOrderingNew
  definability

/-- Old points remain an initial segment; new points are compared by
their lexicographically least operation codes. The definition is total
on raw R,S, without a well-order validity test. -/
noncomputable def godelOrderingStep (R S : V) : V :=
  orderedUnionRel R S
    (orderedImageOrder (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S)
      (godelOrderingEvaluation S) ∩ (godelOrderingNew S ×ˢ godelOrderingNew S))
    (godelOrderingNew S)

/-- The carrier itself is appended after its already ordered elements,
before any primitive closure rounds are performed. -/
noncomputable def godelOrderingSeedOrder (R A : V) : V :=
  orderedUnionRel R A ∅ {A}

instance godelOrderingStep.definable : ℒₛₑₜ-function₂[V] godelOrderingStep := by
  have hNew : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 2 → V ↦ godelOrderingNew (w 1)) :=
    Language.DefinableFunction₁.comp (F := godelOrderingNew)
      (Language.DefinableFunction.projection 1)
  unfold godelOrderingStep
  apply Language.DefinableFunction₄.comp
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.projection 1
  · apply Language.DefinableFunction₂.comp (F := Inter.inter)
    · exact Language.DefinableFunction₃.comp (F := orderedImageOrder)
        (Language.DefinableFunction₂.comp (F := godelOrderingCodeOrder)
          (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction₁.comp (F := godelOrderingCodeDomain)
          (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction₁.comp (F := godelOrderingEvaluation)
          (Language.DefinableFunction.projection 1))
    · exact Language.DefinableFunction₂.comp (F := prod) hNew hNew
  · exact hNew

instance godelOrderingSeedOrder.definable : ℒₛₑₜ-function₂[V] godelOrderingSeedOrder := by
  unfold godelOrderingSeedOrder
  exact Language.DefinableFunction₄.comp
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.const ∅)
    (Language.DefinableFunction₁.comp (F := Singleton.singleton)
      (Language.DefinableFunction.projection 1))

end LO.FirstOrder.SetTheory

