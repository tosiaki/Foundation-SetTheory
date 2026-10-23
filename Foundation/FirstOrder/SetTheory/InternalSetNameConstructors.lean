module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenaming

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed parameter-free graph of the empty-set naming formula's code. -/
def internalSetEmptyName.dfn : Semisentence ℒₛₑₜ 1 :=
  (setFormulaCodeExpr isEmpty).name

/-- These graph formulas describe total native syntax operations, not just
their restrictions to quotations or well-formed formula codes. -/
def internalSetSuccName.dfn : Semisentence ℒₛₑₜ 2 := f“y a.
  !internalSetExs.dfn y
    (!internalSetAnd.dfn
      (!(internalSetClosedGraphCall.dfn (n := 1) (m := 2) ![0]) a)
      (!(internalSetClosedGraphCall.dfn (n := 2) (m := 2) ![1, 0])
        (!((setFormulaCodeExpr isSucc).name))))”

def internalSetPairName.dfn : Semisentence ℒₛₑₜ 3 := f“y a b.
  !internalSetExs.dfn y
    (!internalSetExs.dfn
      (!internalSetAnd.dfn
        (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![1]) a)
        (!internalSetAnd.dfn
          (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![0]) b)
          (!(internalSetClosedGraphCall.dfn (n := 3) (m := 3) ![2, 1, 0])
            (!((setFormulaCodeExpr kpair.dfn).name))))))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def internalSetEmptyName : V :=
  SetSyntaxQuotation.quoteSetSemisentence isEmpty

instance internalSetEmptyName.defined :
    ℒₛₑₜ-function₀[V] (internalSetEmptyName : V) via internalSetEmptyName.dfn :=
  ⟨fun v ↦ by simp [internalSetEmptyName.dfn, internalSetEmptyName]⟩

instance internalSetEmptyName.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetEmptyName : V) :=
  internalSetEmptyName.defined.to_definable

theorem internalSetEmptyName_quote :
    (internalSetEmptyName : V) =
      SetSyntaxQuotation.quoteSetSemisentence SetCodeExpr.empty.name := rfl

variable [V ⊧ₘ* 𝗭𝗙]

/-- Build exactly the host successor-name AST, including the graph-call
wrappers on the child name and on the successor relation. -/
noncomputable def internalSetSuccName (a : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 2) ![0] a)
    (internalSetClosedGraphCall (n := 2) (m := 2) ![1, 0]
      (SetSyntaxQuotation.quoteSetSemisentence isSucc)))

/-- Build exactly the host ordered-pair-name AST, in the context
y,x,z inside its two existential binders. -/
noncomputable def internalSetPairName (a b : V) : V :=
  internalSetExs (internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 3) ![1] a)
    (internalSetAnd
      (internalSetClosedGraphCall (n := 1) (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence kpair.dfn)))))

instance internalSetSuccName.defined :
    ℒₛₑₜ-function₁[V] internalSetSuccName via internalSetSuccName.dfn :=
  ⟨fun v ↦ by simp [internalSetSuccName.dfn, internalSetSuccName]⟩

instance internalSetPairName.defined :
    ℒₛₑₜ-function₂[V] internalSetPairName via internalSetPairName.dfn :=
  ⟨fun v ↦ by simp [internalSetPairName.dfn, internalSetPairName]⟩

instance internalSetSuccName.definable : ℒₛₑₜ-function₁[V] internalSetSuccName :=
  internalSetSuccName.defined.to_definable

instance internalSetPairName.definable : ℒₛₑₜ-function₂[V] internalSetPairName :=
  internalSetPairName.defined.to_definable

theorem internalSetEmptyName_formula :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetEmptyName : V) :=
  isInternalSetFormula_quoteSetSemisentence (∅ : V) isEmpty

theorem IsInternalSetFormula.succName {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetSuccName a) := by
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  exact ⟨ha.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall ![1, 0]⟩

theorem IsInternalSetFormula.pairName {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetPairName a b) := by
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 2, ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  refine ⟨ha.closedGraphCall ![1], ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  exact ⟨hb.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall ![2, 1, 0]⟩

/-- Literal quotation compatibility, rather than semantic equivalence. -/
theorem internalSetSuccName_quote (a : SetCodeExpr) :
    internalSetSuccName (SetSyntaxQuotation.quoteSetSemisentence (V := V) a.name) =
      SetSyntaxQuotation.quoteSetSemisentence (SetCodeExpr.succ a).name := by
  unfold internalSetSuccName
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote]
  rfl

theorem internalSetPairName_quote (a b : SetCodeExpr) :
    internalSetPairName (SetSyntaxQuotation.quoteSetSemisentence (V := V) a.name)
      (SetSyntaxQuotation.quoteSetSemisentence b.name) =
      SetSyntaxQuotation.quoteSetSemisentence (SetCodeExpr.pair a b).name := by
  unfold internalSetPairName
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote,
    internalSetClosedGraphCall_quote]
  rfl

end LO.FirstOrder.SetTheory

