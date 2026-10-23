module

public import Foundation.FirstOrder.SetTheory.InternalSetCodeTree
public import Foundation.FirstOrder.SetTheory.InternalSetNameConstructors
public import Foundation.FirstOrder.SetTheory.RankRecursionDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The fixed graph of the total code-name compiler step. Only natural
ordinal leaves and Kuratowski pairs are recognized; every other raw input
has an explicit empty-name default. The history is an internal set. -/
def internalSetCodeNameStep.dfn : Semisentence ℒₛₑₜ 3 := f“y p h.
  (!isEmpty p ∧ !internalSetEmptyName.dfn y) ∨
  (¬!isEmpty p ∧ p ∈ !isω ∧
    !internalSetSuccName.dfn y (!value.dfn h (!sUnion.dfn p))) ∨
  (¬!isEmpty p ∧ p ∉ !isω ∧ !IsKPair.dfn p ∧
    !internalSetPairName.dfn y (!value.dfn h (!kpair.π₁.dfn p))
      (!value.dfn h (!kpair.π₂.dfn p))) ∨
  (¬!isEmpty p ∧ p ∉ !isω ∧ ¬!IsKPair.dfn p ∧ !internalSetEmptyName.dfn y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A rank-recursion step on native sets, not a recursion on external Lean
syntax. Malformed inputs are covered by the same fixed graph. -/
noncomputable def internalSetCodeNameStep (p h : V) : V := by
  classical
  exact if p = ∅ then internalSetEmptyName else
    if p ∈ (ω : V) then internalSetSuccName (h ‘ (⋃ˢ p)) else
    if IsKPair p then internalSetPairName (h ‘ (kpair.π₁ p)) (h ‘ (kpair.π₂ p)) else
    internalSetEmptyName

instance internalSetCodeNameStep.defined :
    ℒₛₑₜ-function₂[V] internalSetCodeNameStep via internalSetCodeNameStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetCodeNameStep.dfn, isEmpty_iff_eq_empty]
  unfold internalSetCodeNameStep
  split_ifs <;> simp_all

instance internalSetCodeNameStep.definable :
    ℒₛₑₜ-function₂[V] internalSetCodeNameStep := internalSetCodeNameStep.defined.to_definable

/-- Uniform compilation of a native finite set-tree to a formula naming
that set. Correctness below is asserted only on canonical code trees;
the operation itself is total on every native set. -/
noncomputable def internalSetCodeName (p : V) : V :=
  rankRecursion internalSetCodeNameStep internalSetCodeNameStep.definable p

def internalSetCodeName.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetCodeNameStep.dfn

instance internalSetCodeName.defined :
    ℒₛₑₜ-function₁[V] internalSetCodeName via internalSetCodeName.dfn := by
  unfold internalSetCodeName internalSetCodeName.dfn
  infer_instance

instance internalSetCodeName.definable :
    ℒₛₑₜ-function₁[V] internalSetCodeName := internalSetCodeName.defined.to_definable

@[simp] theorem internalSetCodeName_empty :
    internalSetCodeName (∅ : V) = internalSetEmptyName := by
  rw [internalSetCodeName, rankRecursion_eq]
  simp [internalSetCodeNameStep]

/-- The graph describes the actual total default, not just the behavior
on well-formed syntax quotations. -/
theorem internalSetCodeName_of_invalid {p : V} (h0 : p ≠ ∅) (hn : p ∉ (ω : V))
    (hp : ¬ IsKPair p) : internalSetCodeName p = internalSetEmptyName := by
  rw [internalSetCodeName, rankRecursion_eq]
  simp [internalSetCodeNameStep, h0, hn, hp]

/-- The successor equation is native: its argument need not be an external
standard natural number. -/
theorem internalSetCodeName_succ {n : V} (hn : n ∈ (ω : V)) :
    internalSetCodeName (succ n) = internalSetSuccName (internalSetCodeName n) := by
  rw [internalSetCodeName, rankRecursion_eq]
  have htr : IsTransitive n := (IsOrdinal.nat hn).toIsTransitive
  simp only [internalSetCodeNameStep, succ_ne_empty, if_false, ω_succ_closed hn, if_true,
    htr.sUnion_succ]
  rw [rankRecursion_history_value _ _ (rank_lt_of_mem (mem_succ_self n))]
  rfl

@[simp] theorem internalSetCodeName_kpair (x y : V) :
    internalSetCodeName ⟨x, y⟩ₖ =
      internalSetPairName (internalSetCodeName x) (internalSetCodeName y) := by
  rw [internalSetCodeName, rankRecursion_eq]
  have hp : IsKPair (⟨x, y⟩ₖ : V) := isKPair_kpair x y
  have hn : (⟨x, y⟩ₖ : V) ∉ (ω : V) := fun h ↦ hp.not_isOrdinal (IsOrdinal.nat h)
  simp only [internalSetCodeNameStep, hp.ne_empty, if_false, hn, hp, if_true,
    kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_left x y),
    rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- Canonical natural-number expressions, rather than arbitrary applications
of successor to nonordinals, are the leaves used in syntax quotation. -/
theorem internalSetCodeName_nat (n : ℕ) :
    internalSetCodeName (n : V) =
      SetSyntaxQuotation.quoteSetSemisentence ((SetCodeExpr.nat n).name) := by
  induction n with
  | zero => simpa only [cast_zero_def, SetCodeExpr.nat, SetCodeExpr.name] using
      (internalSetCodeName_empty (V := V)).trans internalSetEmptyName_quote
  | succ n ih =>
    rw [num_succ_def, internalSetCodeName_succ (ofNat_mem_ω n), ih]
    exact internalSetSuccName_quote (SetCodeExpr.nat n)

/-- Exact syntax equality for the canonical finite set constructions used
by quotations. This is not an external decoding claim about native codes. -/
theorem internalSetCodeName_quoteTree {e : SetCodeExpr} (he : e.IsTree) :
    internalSetCodeName (V := V) e.value = SetSyntaxQuotation.quoteSetSemisentence e.name := by
  induction he with
  | nat n => simpa only [SetCodeExpr.value_nat] using internalSetCodeName_nat (V := V) n
  | pair ha hb iha ihb =>
    simp only [SetCodeExpr.value, internalSetCodeName_kpair, iha, ihb]
    exact internalSetPairName_quote _ _

theorem internalSetCodeName_quoteFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    internalSetCodeName (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSemisentence (setFormulaCodeExpr φ).name := by
  simpa only [value_setFormulaCodeExpr] using
    internalSetCodeName_quoteTree (V := V) (setFormulaCodeExpr_isTree φ)

end LO.FirstOrder.SetTheory
