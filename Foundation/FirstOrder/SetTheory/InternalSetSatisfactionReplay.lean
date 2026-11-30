module

public import Foundation.FirstOrder.SetTheory.InternalSetSatisfactionRecursion
public import Foundation.FirstOrder.SetTheory.InternalSetNativeTupleInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionNegation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Instantiate a fixed matrix by an internal tuple of open terms.
Parameter labels of those terms need not be external numerals. -/
noncomputable def nativeRuleInstance {n : ℕ} (b : V) (φ : Semisentence ℒₛₑₜ n) : V :=
  internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (quoteSetSemisentence φ)

theorem nativeRuleInstance_imp {n : ℕ} (b : V) (φ ψ : Semisentence ℒₛₑₜ n) :
    nativeRuleInstance b (φ ➝ ψ) = internalSetImp (nativeRuleInstance b φ) (nativeRuleInstance b ψ) := by
  have hc : quoteSetSemisentence (V := V) (φ ➝ ψ) =
    internalSetImp (quoteSetSemisentence φ) (quoteSetSemisentence ψ) :=
    (internalSetImp_quoteFormula Empty.elim φ ψ).symm
  unfold nativeRuleInstance
  rw [hc]
  change internalSetSubstAt _ _ _ _ (0 : V) (internalSetOr (internalSetNeg _) _) = _
  rw [internalSetSubstAt_or zero_mem_ω,
    internalSetSubstAt_neg (isInternalSetFormula_quoteSetSemisentence (ω : V) φ) zero_mem_ω]
  rfl

theorem nativeRuleInstance_and {n : ℕ} (b : V) (φ ψ : Semisentence ℒₛₑₜ n) :
    nativeRuleInstance b (φ ⋏ ψ) = internalSetAnd (nativeRuleInstance b φ) (nativeRuleInstance b ψ) :=
  internalSetSubstAt_and zero_mem_ω

/-- Use a fixed ZF derivation with arbitrary actual native terms under an
unchanged native side context, without decomposing its terms as quotations. -/
theorem nativeZFRule_replay {n : ℕ} {Γ b : V} (φ : Semisentence ℒₛₑₜ n)
    (h : 𝗭𝗙 ⊢ ∀⁰* φ) (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b φ) Γ) := by
  have hp := isInternalSetFormula_quoteSetSemisentence (ω : V) φ
  have hs := internalSetZFProvable_of_provable (V := V) h
  have hc : quoteSetSentence (V := V) (∀⁰* φ) =
      internalSetAllClosure (quoteSetSemisentence φ) (n : V) :=
    (internalSetAllClosure_quoteFormula Empty.elim φ).symm
  change InternalSetTaitProvable _ ({quoteSetSentence (∀⁰* φ)} : V) at hs
  have hs' := hs.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hs.sequent)) (by
    intro p hp
    exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hp)))
  rw [hc] at hs'
  exact hs'.allClosure_elim_terms hp hb

/-- The operands are set variables, not quotations of the actual formulas.
Thus a proof of the constructor graph (for example from HF names) suffices
to identify the parent. A single layout A,X,E,n,v,parent,r,t,u is used;
unused slots may be filled with any open term. -/
inductive SetSatisfactionNode
  | rel | nrel | verum | falsum | and | or | all | exs

namespace SetSatisfactionNode

def common : Semisentence ℒₛₑₜ 9 := f“A X E n v p r t u. n ∈ !isω ∧ v ∈ !function.dfn A n”

def nodeData : SetSatisfactionNode → Semisentence ℒₛₑₜ 9
  | .rel => f“A X E n v p r t u. !internalSetRel.dfn p r t u ∧ r ∈ !((SetCodeExpr.nat 2).name) ∧ !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”
  | .nrel => f“A X E n v p r t u. !internalSetNRel.dfn p r t u ∧ r ∈ !((SetCodeExpr.nat 2).name) ∧ !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”
  | .verum => f“A X E n v p r t u. !internalSetVerum.dfn p”
  | .falsum => f“A X E n v p r t u. !internalSetFalsum.dfn p”
  | .and => f“A X E n v p r t u. !internalSetAnd.dfn p t u ∧ !IsInternalSetFormula.dfn X n t ∧ !IsInternalSetFormula.dfn X n u”
  | .or => f“A X E n v p r t u. !internalSetOr.dfn p t u ∧ !IsInternalSetFormula.dfn X n t ∧ !IsInternalSetFormula.dfn X n u”
  | .all => f“A X E n v p r t u. !internalSetAll.dfn p u ∧ !IsInternalSetFormula.dfn X (!succ.dfn n) u”
  | .exs => f“A X E n v p r t u. !internalSetExs.dfn p u ∧ !IsInternalSetFormula.dfn X (!succ.dfn n) u”

def guard (k : SetSatisfactionNode) := common ⋏ k.nodeData

def source : Semisentence ℒₛₑₜ 9 := f“A X E n v p r t u. v ∈ !internalSetTruthAssignments.dfn A X E p”

def reduct : SetSatisfactionNode → Semisentence ℒₛₑₜ 9
  | .rel => “A X E n v p r t u. !InternalSetAtomicTruth.dfn E v r t u”
  | .nrel => “A X E n v p r t u. ¬ !InternalSetAtomicTruth.dfn E v r t u”
  | .verum => ⊤
  | .falsum => ⊥
  | .and => f“A X E n v p r t u. v ∈ !internalSetTruthAssignments.dfn A X E t ∧ v ∈ !internalSetTruthAssignments.dfn A X E u”
  | .or => f“A X E n v p r t u. v ∈ !internalSetTruthAssignments.dfn A X E t ∨ v ∈ !internalSetTruthAssignments.dfn A X E u”
  | .all => f“A X E n v p r t u. ∀ x ∈ A, !assignmentPrepend.dfn A n x v ∈ !internalSetTruthAssignments.dfn A X E u”
  | .exs => f“A X E n v p r t u. ∃ x ∈ A, !assignmentPrepend.dfn A n x v ∈ !internalSetTruthAssignments.dfn A X E u”

theorem zf_proves_step (k : SetSatisfactionNode) :
    𝗭𝗙 ⊢ ∀⁰* (k.guard ➝ (source ⭤ k.reduct)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  cases k <;> simp only [models_iff,Semiformula.eval_allClosure] <;> intro e
  all_goals simp [guard,common,nodeData,source,reduct]
  · rintro hn hv he hr ht hu
    rw [he]
    exact internalSetEval_rel (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩) (by simpa using hr) ht hu
  · rintro hn hv he hr ht hu
    rw [he]
    exact internalSetEval_nrel (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩) (by simpa using hr) ht hu
  · rintro hn hv he
    rw [he]
    exact internalSetEval_verum (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩)
  · rintro _ _ he
    rw [he]
    exact internalSetEval_falsum _ _ _ _
  · rintro hn hv he ht hu
    rw [he]
    exact internalSetEval_and (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩) ht hu
  · rintro hn hv he ht hu
    rw [he]
    exact internalSetEval_or (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩) ht hu
  · rintro hn hv he hu
    rw [he]
    exact internalSetEval_all (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩) hu
  · rintro hn hv he hu
    rw [he]
    exact internalSetEval_exs (show IsInternalAssignment _ _ _ from ⟨hn,hv⟩) hu

/-- A bidirectional *proof transformation*, not a semantic equivalence.
The proof of the typed constructor and assignment facts uses the same
native terms and context as both the input and the returned proof. -/
theorem replay {Γ b : V} (k : SetSatisfactionNode)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((9 : ℕ) : V))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b k.guard) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b source) Γ) ↔
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b k.reduct) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hg.sequent.subset (by intro q hq; simp [hq])
  have h := nativeZFRule_replay _ k.zf_proves_step hΓ hb
  change InternalSetTaitProvable _ (insert (nativeRuleInstance b
    (k.guard ➝ ((source ➝ k.reduct) ⋏ (k.reduct ➝ source)))) Γ) at h
  rw [nativeRuleInstance_imp,nativeRuleInstance_and,nativeRuleInstance_imp,nativeRuleInstance_imp] at h
  have both := h.modusPonens_context hg
  exact ⟨fun h ↦ both.and_elim_left_context.modusPonens_context h,
    fun h ↦ both.and_elim_right_context.modusPonens_context h⟩

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
