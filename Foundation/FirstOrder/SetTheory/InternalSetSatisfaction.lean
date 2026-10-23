module

public import Foundation.FirstOrder.SetTheory.InternalSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native sentencehood has no free-variable names and no bound context. -/
def IsInternalSetSentence (p : V) : Prop := IsInternalSetFormula (∅ : V) (0 : V) p

instance IsInternalSetSentence.definable : ℒₛₑₜ-predicate[V] IsInternalSetSentence := by
  unfold IsInternalSetSentence
  definability

/-- Uniform satisfaction of an internal membership-language sentence in A.
This is truth for a set-sized internal carrier, not ambient truth. -/
def internalSetSatisfies (A p : V) : Prop := InternalSetEval A ∅ ∅ ∅ p

instance internalSetSatisfies.definable : ℒₛₑₜ-relation[V] internalSetSatisfies := by
  unfold internalSetSatisfies
  exact Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.projection 1)

theorem internalSetSatisfies.sentence {A p : V} (h : internalSetSatisfies A p) :
    IsInternalSetSentence p := by
  have hs := InternalSetEval.formula h
  simpa only [IsInternalSetSentence, domain_empty, zero_def] using hs

/-- Satisfaction of a native set of sentence codes. The usual nonempty
carrier requirement is stated separately when asserting a model structure. -/
def internalSetModelsTheory (A T : V) : Prop := ∀ p ∈ T, internalSetSatisfies A p

instance internalSetModelsTheory.definable : ℒₛₑₜ-relation[V] internalSetModelsTheory := by
  unfold internalSetModelsTheory
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · exact Language.DefinableRel.comp (P := internalSetSatisfies)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 0)

theorem internalSetModelsTheory_mono {A T U : V}
    (h : internalSetModelsTheory A T) (hUT : U ⊆ T) : internalSetModelsTheory A U :=
  fun p hp ↦ h p (hUT p hp)

theorem internalSetModelsTheory.sentences {A T : V} (h : internalSetModelsTheory A T) :
    ∀ p ∈ T, IsInternalSetSentence p := fun p hp ↦ (h p hp).sentence

/-- Uniform truth of a unary code at a point, with the bound variable
introduced from the empty context. -/
def InternalSetUnaryTruth (A X ε p z : V) : Prop :=
  InternalSetEval A X ε (assignmentPrepend A (0 : V) z ∅) p

instance InternalSetUnaryTruth.definable : Language.DefinableRel₅ ℒₛₑₜ (InternalSetUnaryTruth (V := V)) := by
  unfold InternalSetUnaryTruth
  exact Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.const (0 : V))
      (Language.DefinableFunction.projection 4)
      (Language.DefinableFunction.const (∅ : V)))
    (Language.DefinableFunction.projection 3)

theorem internalSetUnaryTruth_parameter_definable (A X ε p : V) :
    ℒₛₑₜ-predicate[V] (InternalSetUnaryTruth A X ε p) :=
  Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
    (Language.DefinableFunction.const A)
    (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const ε)
    (Language.DefinableFunction.const p)
    (Language.DefinableFunction.projection 0)

/-- The native subset of the carrier defined by a one-bound-variable code
and a native free assignment. This definition is uniform in the code. -/
noncomputable def internalSetDefinedSubset (A X ε p : V) : V :=
  sep A (InternalSetUnaryTruth A X ε p) (internalSetUnaryTruth_parameter_definable A X ε p)

instance internalSetDefinedSubset.definable : ℒₛₑₜ-function₄[V] internalSetDefinedSubset := by
  have hd : Language.DefinableRel₅ ℒₛₑₜ (fun (Y A X ε p : V) ↦ ∀ z : V,
      z ∈ Y ↔ z ∈ A ∧ InternalSetUnaryTruth A X ε p z) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · definability
    · apply Language.Definable.and
      · definability
      · exact Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 4)
          (Language.DefinableFunction.projection 5)
          (Language.DefinableFunction.projection 0)
  apply hd.of_iff
  intro w
  change w 0 = internalSetDefinedSubset (w 1) (w 2) (w 3) (w 4) ↔ _
  simp only [mem_ext_iff, internalSetDefinedSubset, mem_sep_iff]

@[simp] theorem mem_internalSetDefinedSubset {A X ε p z : V} :
    z ∈ internalSetDefinedSubset A X ε p ↔
      z ∈ A ∧ InternalSetEval A X ε (assignmentPrepend A (0 : V) z ∅) p := mem_sep_iff

theorem internalSetDefinedSubset_subset (A X ε p : V) : internalSetDefinedSubset A X ε p ⊆ A :=
  fun _ hz ↦ (mem_internalSetDefinedSubset.mp hz).1

end LO.FirstOrder.SetTheory

