module

public import Foundation.FirstOrder.SetTheory.InternalSetNameConstructors
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics
public import Foundation.FirstOrder.SetTheory.TransitiveSetPrimitiveEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A direct output-first membership graph for insertion. Its literal
universal quantifier is not asserted to be membership-bounded syntax. -/
def isInsert : Semisentence ℒₛₑₜ 3 :=
  “z x y. ∀ w, w ∈ z ↔ w = x ∨ w ∈ y”

/-- The exact fixed external formula pattern used by the native
constructor below. The calls retain their actual graph-argument wrappers. -/
def setInsertName (a b : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 1 :=
  f“z. ∃ x y, !a x ∧ !b y ∧ !isInsert z x y”

/-- Total fixed graph of the native insertion-name syntax constructor. -/
def internalSetInsertName.dfn : Semisentence ℒₛₑₜ 3 := f“y a b.
  !internalSetExs.dfn y
    (!internalSetExs.dfn
      (!internalSetAnd.dfn
        (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![1]) a)
        (!internalSetAnd.dfn
          (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![0]) b)
          (!(internalSetClosedGraphCall.dfn (n := 3) (m := 3) ![2, 1, 0])
            (!((setFormulaCodeExpr isInsert).name))))))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance isInsert.defined :
    ℒₛₑₜ-function₂[V] insert via isInsert :=
  ⟨fun v ↦ by
    simpa [isInsert] using
      (mem_ext_iff (x := v 0) (y := insert (v 1) (v 2))).symm⟩

/-- The direct insertion graph is absolute on any transitive induced
class. No closure assumptions or axioms on the class are required. -/
theorem eval_isInsert_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 3 → U) :
    U ⊧/e isInsert ↔ (e 0).val = insert (e 1).val (e 2).val := by
  have hEval : U ⊧/e isInsert ↔
      ∀ w : U, w ∈ e 0 ↔ w = e 1 ∨ w ∈ e 2 := by simp [isInsert]
  rw [hEval]
  constructor
  · intro h
    apply transitiveSubtype_val_eq_of_mem_iff hU
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (e 1).property
      · exact hU _ (e 2).property w hw
    · intro w
      simpa only [mem_insert, Subtype.ext_iff] using h w
  · intro h w
    change w.val ∈ (e 0).val ↔ _
    rw [h]
    simp only [mem_insert, Subtype.ext_iff, submodel_mem_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Relative evaluation of the fixed direct graph has its actual ambient
meaning, with no internal model or union-closure premise on A. -/
theorem internalSetEval_quote_isInsert {A : V} (hA : IsTransitive A)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence isInsert) ↔
        e 0 = insert (e 1) (e 2) := by
  rw [internalSetEval_quoteSetSemisentence_iff A isInsert e he,
    evalInSet_closed_subtype_iff A isInsert e he]
  exact eval_isInsert_subtype_iff (fun a ha b hb ↦ hA.transitive a ha b hb) _

/-- Build a closed unary name for insertion from two closed unary native
formula codes. This operation is total on arbitrary raw native inputs. -/
noncomputable def internalSetInsertName (a b : V) : V :=
  internalSetExs (internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 3) ![1] a)
    (internalSetAnd
      (internalSetClosedGraphCall (n := 1) (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence isInsert)))))

instance internalSetInsertName.defined :
    ℒₛₑₜ-function₂[V] internalSetInsertName via internalSetInsertName.dfn :=
  ⟨fun v ↦ by simp [internalSetInsertName.dfn, internalSetInsertName]⟩

instance internalSetInsertName.definable :
    ℒₛₑₜ-function₂[V] internalSetInsertName :=
  internalSetInsertName.defined.to_definable

theorem IsInternalSetFormula.insertName {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetInsertName a b) := by
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 2, ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  refine ⟨ha.closedGraphCall ![1], ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  exact ⟨hb.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall ![2, 1, 0]⟩

theorem internalSetInsertName_quote (a b : Semisentence ℒₛₑₜ 1) :
    internalSetInsertName (SetSyntaxQuotation.quoteSetSemisentence (V := V) a)
      (SetSyntaxQuotation.quoteSetSemisentence b) =
      SetSyntaxQuotation.quoteSetSemisentence (setInsertName a b) := by
  unfold internalSetInsertName
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote,
    internalSetClosedGraphCall_quote]
  rfl

/-- Native insertion-name semantics. Child formulas may be internally
nonstandard; transitivity alone suffices for the direct insertion graph. -/
theorem internalSetEval_insertName {A a b z : V} (hA : IsTransitive A)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetInsertName a b) ↔
      ∃ x ∈ A, ∃ y ∈ A,
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x]) a ∧
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y]) b ∧ z = insert x y := by
  have hv := quoteInternalAssignment_valid (A := A) ![z] (by simp [hz])
  have hCallA : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![1] a) := ha.closedGraphCall ![1]
  have hCallB : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![0] b) := hb.closedGraphCall ![0]
  have hInsert := isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert
  have hCallI := hInsert.closedGraphCall (m := 3) ![2, 1, 0]
  have hBC := isInternalSetFormula_and_iff.mpr ⟨hCallB, hCallI⟩
  have hBody := isInternalSetFormula_and_iff.mpr ⟨hCallA, hBC⟩
  rw [internalSetInsertName, internalSetEval_exs hv
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hBody⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have hxz : ∀ i : Fin 2, (![x, z] : Fin 2 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x, z])
    (internalSetExs _) ↔ _
  rw [internalSetEval_exs (quoteInternalAssignment_valid ![x, z] hxz) hBody]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have he : ∀ i : Fin 3, (![y, x, z] : Fin 3 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hy, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y, x, z])
      (internalSetAnd _ (internalSetAnd _ _)) ↔ _
  have hv3 := quoteInternalAssignment_valid ![y, x, z] he
  rw [internalSetEval_and hv3 hCallA hBC, internalSetEval_and hv3 hCallB hCallI,
    internalSetEval_closedGraphCall_quoteAssignment ![1] ha ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![0] hb ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![2, 1, 0] hInsert ![y, x, z] he]
  simp only [Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_eq]
  rw [internalSetEval_quote_isInsert hA ![z, x, y]
    (by simp [Fin.forall_fin_succ, hz, hx, hy])]
  rfl

end LO.FirstOrder.SetTheory

