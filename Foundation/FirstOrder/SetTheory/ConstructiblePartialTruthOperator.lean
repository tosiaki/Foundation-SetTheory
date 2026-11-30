module

public import Foundation.FirstOrder.SetTheory.InternalSetPartialTruthStep
public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicReflectionSentences
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflectionSentence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

def closedAtomicTruthFormula : Semisentence ℒₛₑₜ 4 :=
  “v r t u. ∃ e, !isEmpty e ∧ !InternalSetAtomicTruth.dfn e v r t u”

/-- One truth step over L for a candidate with arguments (assignment,
formula code). This is an expanded-language formula, not a satisfaction
predicate for an unbounded class. -/
def constructibleTruthStepFormula (φ : Semisentence L[E] 2) : Semisentence L[E] 2 :=
  let ι := Language.toSetWithRelations E
  let R := internalSetRel.dfn.lMap ι
  let N := internalSetNRel.dfn.lMap ι
  let T := internalSetVerum.dfn.lMap ι
  let A := internalSetAnd.dfn.lMap ι
  let O := internalSetOr.dfn.lMap ι
  let U := internalSetAll.dfn.lMap ι
  let S := internalSetExs.dfn.lMap ι
  let AT := closedAtomicTruthFormula.lMap ι
  let C := isConstructibleFormula.lMap ι
  let P := internalSetIntrinsicPrepend.dfn.lMap ι
  “v p.
    (∃ r t u, !R p r t u ∧ !AT v r t u) ∨
    (∃ r t u, !N p r t u ∧ ¬ !AT v r t u) ∨
    !T p ∨
    (∃ a b, !A p a b ∧ !φ v a ∧ !φ v b) ∨
    (∃ a b, !O p a b ∧ (!φ v a ∨ !φ v b)) ∨
    (∃ a, !U p a ∧ ∀ w, !C w → ∃ q, !P q w v ∧ !φ q a) ∨
    (∃ a, !S p a ∧ ∃ w, !C w ∧ ∃ q, !P q w v ∧ !φ q a)”

/-- Rank coherence, as a formula in just the rank bound. -/
def constructibleTruthCoherentFormula (φ : Semisentence L[E] 2) : Semisentence L[E] 1 :=
  let rk := rank.dfn.lMap (Language.toSetWithRelations E)
  “α. ∀ v p r, !rk r p → r ∈ α → (!φ v p ↔ !(constructibleTruthStepFormula φ) v p)”

def constructibleTruthCoherentSuccSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  let O := IsOrdinal.dfn.lMap (Language.toSetWithRelations E)
  let S := succ.dfn.lMap (Language.toSetWithRelations E)
  “∀ α β, !O α → !S β α → !(constructibleTruthCoherentFormula φ) α →
    !(constructibleTruthCoherentFormula (constructibleTruthStepFormula φ)) β”

variable {V : Type*} [s : Structure L[E] V]

private def binaryValue (φ : Semisentence L[E] 2) (v p : V) : Prop :=
  Semiformula.Evalbm V ![v,p] φ

private theorem binaryValue_defined (φ : Semisentence L[E] 2) :
    L[E]-relation[V] (binaryValue φ) via φ :=
  ⟨fun e ↦ (congrArg (fun u ↦ Semiformula.Evalbm V u φ)
    (show e = ![e 0,e 1] from Matrix.fun_eq_vec_two)).to_iff⟩

variable [Nonempty V] [SetStructure V] [Structure.Eq L[E] V] [Structure.Mem L[E] V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit s [Structure.Eq L[E] V] [Structure.Mem L[E] V] [V ⊧ₘ* 𝗭𝗙] in
private theorem closedAtomicTruth_eval (e : Fin 4 → V) :
    Semiformula.Evalbm V e closedAtomicTruthFormula ↔
      InternalSetAtomicTruth (∅ : V) (e 0) (e 1) (e 2) (e 3) := by
  simp [closedAtomicTruthFormula,isEmpty_iff_eq_empty]
  rfl

theorem eval_constructibleTruthStepFormula (φ : Semisentence L[E] 2) (e : Fin 2 → V) :
    Semiformula.Evalbm V e (constructibleTruthStepFormula φ) ↔
      nativePartialTruthStep IsConstructible (∅ : V)
        (fun v p ↦ Semiformula.Evalbm V ![v,p] φ) (e 0) (e 1) := by
  have hred := expandedSetZF_reduct_standard (E := E) (M := V)
  letI := binaryValue_defined (V := V) φ
  simp [constructibleTruthStepFormula,nativePartialTruthStep,Semiformula.eval_substs,
    Semiformula.eval_lMap,hred,closedAtomicTruth_eval,eval_isConstructibleFormula]

theorem eval_constructibleTruthCoherentFormula (φ : Semisentence L[E] 2) (e : Fin 1 → V) :
    Semiformula.Evalbm V e (constructibleTruthCoherentFormula φ) ↔
      NativePartialTruthCoherent IsConstructible (∅ : V)
        (fun v p ↦ Semiformula.Evalbm V ![v,p] φ) (e 0) := by
  have hred := expandedSetZF_reduct_standard (E := E) (M := V)
  letI := binaryValue_defined (V := V) φ
  simp [constructibleTruthCoherentFormula,NativePartialTruthCoherent,
    Semiformula.eval_substs,Semiformula.eval_lMap,hred,eval_constructibleTruthStepFormula]

/-- A single derivation works with every binary predicate supplied as a
symbol, without a soundness or a well-formedness assumption on its extension. -/
theorem expandedZF_proves_constructibleTruthCoherentSucc (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ constructibleTruthCoherentSuccSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,constructibleTruthCoherentSuccSentence,Semiformula.eval_substs,
    Semiformula.eval_lMap,hred,eval_constructibleTruthCoherentFormula]
  intro α hα h
  have he : (fun v p ↦ Semiformula.Evalbm M ![v,p] (constructibleTruthStepFormula φ)) =
      nativePartialTruthStep IsConstructible (∅ : M) (fun v p ↦ Semiformula.Evalbm M ![v,p] φ) :=
    funext₂ fun v p ↦ propext (eval_constructibleTruthStepFormula φ ![v,p])
  rw [he]
  exact h.succ hα

/-- The generator accepts a native predicate matrix, not just the code of
some externally fixed formula. -/
theorem nativeZFProvable_constructibleTruthCoherentSucc {M : Type*} [SetStructure M] [Nonempty M]
    [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] {p : M} (hp : IsInternalSetFormula (∅ : M) (2 : M) p) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value
      (constructibleTruthCoherentSuccSentence schematicWitnessRelation : SyntacticFormula _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleTruthCoherentSucc _)

/-- ZF proves the uniform proof generator with the code of the candidate
bound by an object-language quantifier. -/
theorem zf_proves_schematicConstructibleTruthCoherentSucc :
    𝗭𝗙 ⊢ schematicZFReplaySentence (constructibleTruthCoherentSuccSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleTruthCoherentSucc _)

end LO.FirstOrder.SetTheory
