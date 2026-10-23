module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics
public import Foundation.FirstOrder.SetTheory.InternalSetPropositionalRules

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem schema_function_ext {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D) (h : ∀ x ∈ D, f ‘ x = g ‘ x) : f = g := by
  letI := IsFunction.of_mem hg
  apply function_ext hf hg
  intro x hx y _ hxy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hx)).mp
  exact (h x hx).symm.trans (value_eq_of_kpair_mem hf hxy)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Evaluating the native free identity map leaves a valid free
assignment unchanged in every native bound context. -/
theorem internalSetSubstitutionValues_freeIdentity_context {A ε n v : V}
    (hε : ε ∈ A ^ (ω : V)) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v internalSetFreeIdentityMap = ε := by
  have hf := internalSetFreeIdentityMap_mem_function_context hv.1
  apply schema_function_ext
    (internalSetSubstitutionValues_mem_function hf hε hv) hε
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε hv hi,
    internalSetFreeIdentityMap_value hi,internalSetTermValue_fvar]

/-- Native bound-renaming semantics preserves all free natural names.
Only the finite renaming tuple is external; the formula code is arbitrary. -/
theorem internalSetEval_boundRename {A ε p : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hε : ε ∈ A ^ (ω : V)) (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (ω : V) ε (quoteInternalAssignment A e)
      (internalSetBoundRename σ p) ↔
    InternalSetEval A (ω : V) ε
      (quoteInternalAssignment A (fun i ↦ e (σ i))) p := by
  have hv := quoteInternalAssignment_valid e he
  have hb := internalSetBoundRenamingMap_mem_function (V := V) σ
  have hValues : internalSetSubstitutionValues A ε (quoteInternalAssignment A e)
      (internalSetBoundRenamingMap σ) =
      quoteInternalAssignment A (fun i ↦ e (σ i)) := by
    apply (internalSetSubstitutionValues_assignment (ofNat_mem_ω n) hb hε hv).ext_fin
      (quoteInternalAssignment_valid _ (fun i ↦ he (σ i)))
    intro i
    rw [internalSetSubstitutionValues_value hb hε hv
      ((mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩),
      internalSetBoundRenamingMap_value σ i,internalSetTermValue_bvar,
      quoteInternalAssignment_value_fin e he,
      quoteInternalAssignment_value_fin _ (fun i ↦ he (σ i))]
  unfold internalSetBoundRename
  rw [internalSetEval_subst hp (ofNat_mem_ω m) hb
    (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m)) hε hv,
    internalSetSubstitutionValues_freeIdentity_context hε hv,hValues]

namespace InternalSetFormulaTemplate

/-- Semantic interpretation of a fixed finite template with an arbitrary
relation in its hole. This recursion is on the template, not on a native
formula code or its internally finite depth. -/
def EvalWith {n : ℕ} (A : V) (P : (Fin n → V) → Prop) :
    {m : ℕ} → InternalSetFormulaTemplate n m → (Fin m → V) → Prop
  | _,.rel .eq i j,e => e i = e j
  | _,.rel .mem i j,e => e i ∈ e j
  | _,.hole σ,e => P (fun i ↦ e (σ i))
  | _,.neg a,e => ¬ EvalWith A P a e
  | _,.and a b,e => EvalWith A P a e ∧ EvalWith A P b e
  | _,.or a b,e => EvalWith A P a e ∨ EvalWith A P b e
  | _,.all a,e => ∀ x ∈ A, EvalWith A P a (x :> e)
  | _,.exs a,e => ∃ x ∈ A, EvalWith A P a (x :> e)

/-- Uniform interpretation of an instantiated native template. The
source formula can be nonstandard; only its grammar is used. -/
theorem eval_nativeValue {n m : ℕ} (a : InternalSetFormulaTemplate n m)
    {A ε p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hε : ε ∈ A ^ (ω : V)) (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (ω : V) ε (quoteInternalAssignment A e) (a.nativeValue p) ↔
      a.EvalWith A (fun u ↦ InternalSetEval A (ω : V) ε
        (quoteInternalAssignment A u) p) e := by
  induction a with
  | @rel m r i j =>
    have hi : IsInternalSetTerm (ω : V) (m : V) (internalSetBvar (i.val : V)) :=
      isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (mem_natCast_iff_exists_fin m _).mpr ⟨i,rfl⟩⟩
    have hj : IsInternalSetTerm (ω : V) (m : V) (internalSetBvar (j.val : V)) :=
      isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (mem_natCast_iff_exists_fin m _).mpr ⟨j,rfl⟩⟩
    cases r <;>
      simp only [nativeValue,SetSyntaxQuotation.setRelCode,EvalWith,
        internalSetEval_rel (quoteInternalAssignment_valid e he)
          (by simp : (0 : V) ∈ (2 : V)) hi hj,
        internalSetEval_rel (quoteInternalAssignment_valid e he)
          (by simp : (1 : V) ∈ (2 : V)) hi hj,
        internalSetAtomicTruth_eq,internalSetAtomicTruth_mem,internalSetTermValue_bvar,
        quoteInternalAssignment_value_fin e he]
  | hole σ => exact internalSetEval_boundRename σ hp hε e he
  | neg a ih =>
    rw [nativeValue,internalSetEval_neg (quoteInternalAssignment_valid e he) (a.formula hp),ih e he]
    rfl
  | and a b iha ihb =>
    rw [nativeValue,internalSetEval_and (quoteInternalAssignment_valid e he) (a.formula hp) (b.formula hp),
      iha e he,ihb e he]
    rfl
  | or a b iha ihb =>
    rw [nativeValue,internalSetEval_or (quoteInternalAssignment_valid e he) (a.formula hp) (b.formula hp),
      iha e he,ihb e he]
    rfl
  | @all m a ih =>
    rw [nativeValue,internalSetEval_all (quoteInternalAssignment_valid e he)
      (by simpa only [num_succ_def] using a.formula hp)]
    change (∀ x ∈ A, InternalSetEval A (ω : V) ε
      (quoteInternalAssignment A (x :> e)) (a.nativeValue p)) ↔ _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    exact ih (x :> e) (fun i ↦ Fin.cases hx (fun j ↦ he j) i)
  | @exs m a ih =>
    rw [nativeValue,internalSetEval_exs (quoteInternalAssignment_valid e he)
      (by simpa only [num_succ_def] using a.formula hp)]
    change (∃ x ∈ A, InternalSetEval A (ω : V) ε
      (quoteInternalAssignment A (x :> e)) (a.nativeValue p)) ↔ _
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    exact ih (x :> e) (fun i ↦ Fin.cases hx (fun j ↦ he j) i)

end InternalSetFormulaTemplate

/-- Exact semantic separation matrix for an arbitrary native formula
and a valid native free-parameter assignment. -/
theorem internalSetEval_separationMatrix {A ε p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetSeparationMatrix p) ↔
      ∀ X ∈ A, ∃ Y ∈ A, ∀ z ∈ A,
        z ∈ Y ↔ z ∈ X ∧
          InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![z]) p := by
  have h := separationTemplate.eval_nativeValue hp hε (![] : Fin 0 → V) (fun i ↦ Fin.elim0 i)
  simpa only [internalSetSeparationMatrix,separationTemplate,InternalSetFormulaTemplate.iff,
    InternalSetFormulaTemplate.imp,InternalSetFormulaTemplate.EvalWith,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,quoteInternalAssignment_empty,
    ← imp_iff_not_or,iff_def] using h

/-- Exact semantic replacement matrix, retaining the global functionality
premise of the literal native replacement schema. -/
theorem internalSetEval_replacementMatrix {A ε p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetReplacementMatrix p) ↔
      ((∀ x ∈ A, ∃ y ∈ A,
          InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p ∧
          ∀ z ∈ A, InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,z]) p → z = y) →
        ∀ X ∈ A, ∃ Y ∈ A, ∀ y ∈ A,
          y ∈ Y ↔ ∃ x ∈ A, x ∈ X ∧
            InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p) := by
  have h := replacementTemplate.eval_nativeValue hp hε (![] : Fin 0 → V) (fun i ↦ Fin.elim0 i)
  simpa only [internalSetReplacementMatrix,replacementTemplate,InternalSetFormulaTemplate.iff,
    InternalSetFormulaTemplate.imp,InternalSetFormulaTemplate.EvalWith,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    quoteInternalAssignment_empty,← imp_iff_not_or,iff_def] using h

end LO.FirstOrder.SetTheory
