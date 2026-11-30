module

public import Foundation.FirstOrder.SetTheory.InternalSetExpandedLanguage
public import Foundation.FirstOrder.SetTheory.InternalSetRelationalProofReplay
public import Foundation.FirstOrder.SetTheory.InternalSetZFOpenSchemaProofs

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- Instantiate a fixed set-theoretic formula pattern with a formula
of the expanded language (which may itself mention the new predicates). -/
def InternalSetFormulaTemplate.instantiateExpanded {E : ℕ → Type} {n : ℕ} :
    {m : ℕ} → InternalSetFormulaTemplate n m →
    SyntacticSemiformula (Language.setWithRelations E) n → SyntacticSemiformula (Language.setWithRelations E) m
  | _, .rel R i j, _ => .rel (Sum.inl R) ![#i,#j]
  | _, .hole σ, p => Rew.subst (fun i ↦ #(σ i)) ▹ p
  | _, .neg a, p => ∼(a.instantiateExpanded p)
  | _, .and a b, p => a.instantiateExpanded p ⋏ b.instantiateExpanded p
  | _, .or a b, p => a.instantiateExpanded p ⋎ b.instantiateExpanded p
  | _, .all a, p => ∀⁰ (a.instantiateExpanded p)
  | _, .exs a, p => ∃⁰ (a.instantiateExpanded p)

/-- A schematic proof may cite a pure ZF axiom or instances of the two
schemas in the expanded language. We use their open matrices; in
particular no assumption about preservation of a *least* parameter
bound is made when a substituted predicate ignores an argument. -/
inductive ExpandedSetZFSchema (E : ℕ → Type) : SyntacticFormula (Language.setWithRelations E) → Prop where
  | pure (θ : Sentence ℒₛₑₜ) (hθ : θ ∈ (𝗭𝗙 : Theory ℒₛₑₜ)) :
    ExpandedSetZFSchema E (Semiformula.lMap (Language.toSetWithRelations E) (θ : SyntacticFormula ℒₛₑₜ))
  | separation (φ : SyntacticSemiformula (Language.setWithRelations E) 1) :
    ExpandedSetZFSchema E (separationTemplate.instantiateExpanded φ)
  | replacement (φ : SyntacticSemiformula (Language.setWithRelations E) 2) :
    ExpandedSetZFSchema E (replacementTemplate.instantiateExpanded φ)

/-- The source theory at the level of open proof schemata. -/
def expandedSetZFAxioms (E : ℕ → Type) : Schema (Language.setWithRelations E) :=
  ExpandedSetZFSchema E

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {E : ℕ → Type} (P : {r : ℕ} → E r → V)
    (hP : ∀ {r} (e : E r), IsInternalSetFormula (∅ : V) (r : V) (P e))

/-- The bound-variable rearrangements in a template commute even with
predicates of nonstandard native depth. -/
theorem NativeSetRelationAssignment.value_boundRename {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n m : ℕ} (σ : Fin n → Fin m) (φ : SyntacticSemiformula L n) :
    I.value (Rew.subst (fun i ↦ #(σ i)) ▹ φ) = internalSetBoundRename σ (I.value φ) := by
  symm
  apply I.substAt_value φ (Rew.subst (fun i ↦ #(σ i))) (Rew.subst (fun i ↦ #(σ i))) zero_mem_ω
  · simpa only [internalSetSubstContextAt_zero] using ofNat_mem_ω (V := V) m
  · simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero]
      using (internalSetBoundRenamingMap_certificate (V := V) σ)
  · intro t
    cases t with
    | bvar => rfl
    | fvar => rfl
    | func f => exact isEmptyElim f

theorem InternalSetFormulaTemplate.value_instantiateExpanded {n m : ℕ} (a : InternalSetFormulaTemplate n m)
    (φ : SyntacticSemiformula (Language.setWithRelations E) n) :
    (nativeSetExpansion P hP).value (a.instantiateExpanded φ) =
      a.nativeValue ((nativeSetExpansion P hP).value φ) := by
  induction a with
  | rel R i j =>
    exact nativeSetExpansion_value_rel P hP R ![#i,#j]
  | hole σ => exact (nativeSetExpansion P hP).value_boundRename σ φ
  | neg a ih => exact ((nativeSetExpansion P hP).value_neg _).trans (congrArg internalSetNeg ih)
  | and a b ih jh => exact congrArg₂ internalSetAnd ih jh
  | or a b ih jh => exact congrArg₂ internalSetOr ih jh
  | all a ih => exact congrArg internalSetAll ih
  | exs a ih => exact congrArg internalSetExs ih

/-- A single native proof of the image of every *usable* axiom of the
schematic source, including the two schemas for expanded formulas. -/
theorem ExpandedSetZFSchema.provable_value {θ : SyntacticFormula (Language.setWithRelations E)}
    (hθ : ExpandedSetZFSchema E θ) : InternalSetZFProvable ((nativeSetExpansion P hP).value θ) := by
  cases hθ with
  | pure θ hθ =>
    rw [nativeSetExpansion_value_lMap,quoteFormula_coe_sentence]
    exact internalSetZFProvable_of_provable (Entailment.by_axm _ hθ)
  | separation φ =>
    rw [InternalSetFormulaTemplate.value_instantiateExpanded]
    exact IsInternalSetZFSchemaMatrix.zfProvable (Or.inl ⟨_,(nativeSetExpansion P hP).value_formula φ,rfl⟩)
  | replacement φ =>
    rw [InternalSetFormulaTemplate.value_instantiateExpanded]
    exact IsInternalSetZFSchemaMatrix.zfProvable (Or.inr ⟨_,(nativeSetExpansion P hP).value_formula φ,rfl⟩)

/-- A fixed proof over the enriched language is a uniform proof generator
for arbitrary well-typed native predicate bodies; there is no hypothesis
about provability of its individual interpreted schema instances. -/
theorem expandedSetZFSchema_replay [∀ n, DecidableEq (E n)]
    {θ : SyntacticFormula (Language.setWithRelations E)} (hθ : expandedSetZFAxioms E ⊢ θ) :
    InternalSetZFProvable ((nativeSetExpansion P hP).value θ) := by
  apply (nativeSetExpansion P hP).proofInterpretation.replay_singleton
    (S := expandedSetZFAxioms E) _ (provable_iff_derivable2.mp hθ)
  exact fun _ h ↦ ExpandedSetZFSchema.provable_value P hP h

/-- Sentence version: the source theory consists of the universal closures
of the open axioms. Close each axiom *in the source calculus*, where the
ordinary free-variable calculation is valid, before interpreting it. -/
theorem expandedSetZFTheory_replay [∀ n, DecidableEq (E n)]
    {σ : Sentence (Language.setWithRelations E)} (hσ : (expandedSetZFAxioms E).toTheory ⊢ σ) :
    InternalSetZFProvable ((nativeSetExpansion P hP).value (σ : SyntacticFormula _)) := by
  apply (nativeSetExpansion P hP).instantiate_proof (T := (internalSetZFAxioms : V)) _ hσ
  rintro _ ⟨φ,hφ,rfl⟩
  apply expandedSetZFSchema_replay P hP
  rw [Semiformula.coe_univCl_eq_univCl']
  exact Derivation.toClose! (Entailment.by_axm _ hφ)

theorem expandedSinglePredicateZF_replay {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    {σ : Sentence (Language.setWithRelations (Language.SingleSetRelation r))}
    (hσ : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ σ) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value (σ : SyntacticFormula _)) :=
  expandedSetZFTheory_replay (fun _ ↦ p) (fun a ↦ a.down ▸ hp) hσ

end LO.FirstOrder.SetTheory
