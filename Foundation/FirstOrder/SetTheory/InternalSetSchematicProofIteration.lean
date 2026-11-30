module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicPredicateIteration
public import Foundation.FirstOrder.SetTheory.InternalSetTaitImplication

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {r : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- Interpreting an implication of closed schematic sentences gives the literal
native implication, so native modus ponens applies to the resulting codes. -/
theorem NativeSetRelationAssignment.value_sentence_imp {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) (σ τ : Sentence L) :
    I.value ((σ ➝ τ : Sentence L) : SyntacticFormula L) =
      internalSetImp (I.value (σ : SyntacticFormula L)) (I.value (τ : SyntacticFormula L)) := by
  change I.value (Rew.emb ▹ (∼σ ⋎ τ)) = _
  simp only [LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_neg]
  exact congrArg₂ internalSetOr (I.value_neg _) rfl

/-- Proof existence is a *definable* induction property. Proofs of a
base and each one-step implication yield proofs at every *internal* index,
not just those reached by an external Lean iteration. -/
theorem provable_along_schematicPredicateIteration
    (F : Semisentence S[r] r) (H : Sentence S[r]) {b : V}
    (hb : IsInternalSetFormula (∅ : V) (r : V) b)
    (h0 : InternalSetZFProvable (schematicPredicateStep H b))
    (hnext : ∀ x : V, IsInternalSetFormula (∅ : V) (r : V) x →
      InternalSetZFProvable (internalSetImp (schematicPredicateStep H x) (schematicPredicateStep H (schematicPredicateStep F x)))) :
    ∀ k ∈ (ω : V), InternalSetZFProvable (schematicPredicateStep H (value (schematicPredicateIteration F b) k)) := by
  let g := schematicPredicateIteration F b
  have hg := schematicPredicateIteration_spec F b
  apply naturalNumber_induction (P := fun k ↦ InternalSetZFProvable (schematicPredicateStep H (value g k))) (by
    exact Language.DefinablePred.comp (P := InternalSetZFProvable)
      (Language.DefinableFunction₁.comp (F := schematicPredicateStep H)
        (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0))))
  · simpa only [g,hg.2.2.1] using h0
  · intro k hk ih
    change InternalSetZFProvable (schematicPredicateStep H (value (schematicPredicateIteration F b) (succ k)))
    rw [hg.2.2.2 k hk]
    exact (hnext _ (schematicPredicateIteration_typed F hb k hk)).modusPonens ih

/-- The seed template may itself have a native predicate parameter. A
single object-language quantifier covers the whole native iteration. -/
def schematicProgramInvariantSentence (seed step : Semisentence S[r] r) (test : Sentence S[r]) : Sentence ℒₛₑₜ := f“
  ∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p →
    ∀ k ∈ !isω, !InternalSetZFProvable.dfn (!(schematicPredicateStep.dfn test)
      (!value.dfn (!(schematicPredicateIteration.dfn step) (!(schematicPredicateStep.dfn seed) p)) k))”

theorem models_schematicProgramInvariantSentence (seed step : Semisentence S[r] r) (test : Sentence S[r]) :
    V ⊧ₘ schematicProgramInvariantSentence seed step test ↔
    ∀ p : V, IsInternalSetFormula (∅ : V) (r : V) p → ∀ k ∈ (ω : V),
      InternalSetZFProvable (schematicPredicateStep test (value
        (schematicPredicateIteration step (schematicPredicateStep seed p)) k)) := by
  simp [schematicProgramInvariantSentence,models_iff]

end LO.FirstOrder.SetTheory
