module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaMatrices
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedSchemaTemplates

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedSchema
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- References to a local binder and to one of the three fixed parameters,
respectively, below m binders of a schema. -/
def localSlot {m : ℕ} (i : Fin m) : Fin (3+m) := ⟨i.val,by omega⟩
def paramSlot (m : ℕ) (i : Fin 3) : Fin (3+m) := i.addNat m

def unaryOccurrence {m : ℕ} (σ : Fin 1 → Fin m) : Semisentence S₄ (3+m) :=
  rankTaggedSchemaUnary.subst ![#(paramSlot m 0),#(localSlot (σ 0)),#(paramSlot m 2)]
def binaryOccurrence {m : ℕ} (σ : Fin 2 → Fin m) : Semisentence S₄ (3+m) :=
  rankTaggedSchemaBinary.subst ![#(paramSlot m 0),#(localSlot (σ 0)),#(localSlot (σ 1)),#(paramSlot m 2)]

/-- Build the externally fixed, constructibly guarded schema, leaving
the order and number of occurrences of its native predicate explicit. -/
def outerLayout {n : ℕ} (H : {m : ℕ} → (Fin n → Fin m) → Semisentence S₄ (3+m)) :
    {m : ℕ} → InternalSetFormulaTemplate n m → Semisentence S₄ (3+m)
  | _, .rel r i j => .rel (.inl r) ![#(localSlot i),#(localSlot j)]
  | _, .hole σ => H σ
  | _, .neg z => ∼ outerLayout H z
  | _, .and x y => outerLayout H x ⋏ outerLayout H y
  | _, .or x y => outerLayout H x ⋎ outerLayout H y
  | m, .all z => ∀⁰ (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (3+m+1))]) ➝ outerLayout H z)
  | m, .exs z => ∃⁰ (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (3+m+1))]) ⋏ outerLayout H z)

theorem separationAt_layout : rankTaggedSeparationAt = outerLayout (@unaryOccurrence) separationTemplate := by rfl
theorem replacementAt_layout : rankTaggedReplacementAt = outerLayout (@binaryOccurrence) replacementTemplate := by rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def unaryHoles (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 1 → Fin m) : V :=
  I.value (unaryOccurrence σ : SyntacticSemiformula S₄ (3+m))
noncomputable def binaryHoles (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 2 → Fin m) : V :=
  I.value (binaryOccurrence σ : SyntacticSemiformula S₄ (3+m))

end LO.FirstOrder.SetTheory.RankTaggedSchema
