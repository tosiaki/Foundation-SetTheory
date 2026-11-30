module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicAtomNames
public import Foundation.FirstOrder.SetTheory.InternalSetExpandedSchemaReplay
public import Foundation.FirstOrder.SetTheory.InternalSetNegationDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

def unaryCodeGraph (f a : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  f“q p. ∃ x, !a x p ∧ !f q x”

def binaryCodeGraph (f : Semisentence ℒₛₑₜ 3) (a b : Semisentence ℒₛₑₜ 2) :
    Semisentence ℒₛₑₜ 2 := f“q p. ∃ x y, !a x p ∧ !b y p ∧ !f q x y”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {r : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- A parameter-free graph for interpreting a fixed schematic formula. The
recursion here is on the outer template only: p is a variable *of set theory*,
never an externally decoded formula. -/
def schematicFormulaGraph : {n : ℕ} → SyntacticSemiformula S[r] n → Semisentence ℒₛₑₜ 2
  | _, .rel a v => schematicAtomGraph a v
  | _, .nrel a v => unaryCodeGraph internalSetNeg.dfn (schematicAtomGraph a v)
  | _, .verum => f“q p. !internalSetVerum.dfn q”
  | _, .falsum => f“q p. !internalSetFalsum.dfn q”
  | _, .and a b => binaryCodeGraph internalSetAnd.dfn (schematicFormulaGraph a) (schematicFormulaGraph b)
  | _, .or a b => binaryCodeGraph internalSetOr.dfn (schematicFormulaGraph a) (schematicFormulaGraph b)
  | _, .all a => unaryCodeGraph internalSetAll.dfn (schematicFormulaGraph a)
  | _, .exs a => unaryCodeGraph internalSetExs.dfn (schematicFormulaGraph a)

theorem eval_schematicFormulaGraph {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    {n} (φ : SyntacticSemiformula S[r] n) (q : V) :
    V ⊧/![q,p] (schematicFormulaGraph φ) ↔ q = (nativeSetPredicateExpansion hp).value φ := by
  induction φ generalizing q with
  | rel a v => exact eval_schematicAtomGraph hp a v ![q,p] rfl
  | nrel a v =>
    have h (x : V) := eval_schematicAtomGraph hp a v ![x,p] rfl
    simp only [Matrix.cons_val_zero] at h
    simp [schematicFormulaGraph,unaryCodeGraph,h,NativeSetRelationAssignment.value]
  | verum => simp [schematicFormulaGraph,NativeSetRelationAssignment.value]
  | falsum => simp [schematicFormulaGraph,NativeSetRelationAssignment.value]
  | and a b ha hb => simp [schematicFormulaGraph,binaryCodeGraph,ha,hb,NativeSetRelationAssignment.value]
  | or a b ha hb => simp [schematicFormulaGraph,binaryCodeGraph,ha,hb,NativeSetRelationAssignment.value]
  | all a ha => simp [schematicFormulaGraph,unaryCodeGraph,ha,NativeSetRelationAssignment.value]
  | exs a ha => simp [schematicFormulaGraph,unaryCodeGraph,ha,NativeSetRelationAssignment.value]

/-- Uniform native proof existence after filling a relation symbol in σ.
The quantifier on p includes every well-formed native body of the indicated
arity, not only quotations of formulas of an externally fixed depth. -/
def schematicZFReplaySentence (σ : Sentence S[r]) : Sentence ℒₛₑₜ :=
  let G := schematicFormulaGraph (σ : SyntacticFormula S[r])
  f“∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p →
    ∃ q, !G q p ∧ !InternalSetZFProvable.dfn q”

theorem models_schematicZFReplaySentence (σ : Sentence S[r]) :
    V ⊧ₘ schematicZFReplaySentence σ ↔
      ∀ p : V, ∀ hp : IsInternalSetFormula (∅ : V) (r : V) p,
        InternalSetZFProvable ((nativeSetPredicateExpansion hp).value (σ : SyntacticFormula _)) := by
  simp [schematicZFReplaySentence,models_iff]
  constructor
  · intro h p hp
    obtain ⟨q,hq,hpr⟩ := h p hp
    exact (eval_schematicFormulaGraph hp _ q).mp hq ▸ hpr
  · intro h p hp
    exact ⟨_,(eval_schematicFormulaGraph hp _ _).mpr rfl,h p hp⟩

/-- The single object-theoretic ZF theorem corresponding to schematic
proof replay. No consistency, soundness, or ω-standardness assumption. -/
theorem zf_proves_schematicZFReplaySentence {σ : Sentence S[r]}
    (hσ : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ σ) :
    𝗭𝗙 ⊢ schematicZFReplaySentence σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (models_schematicZFReplaySentence σ).mpr (fun _ hp ↦ expandedSinglePredicateZF_replay hp hσ)

end LO.FirstOrder.SetTheory
