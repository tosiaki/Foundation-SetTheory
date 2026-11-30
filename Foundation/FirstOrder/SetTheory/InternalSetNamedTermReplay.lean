module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeRuleProjection
public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Instantiate a fixed rule at a finite list of actual native open
terms. The free labels of the terms need not be externally standard. -/
noncomputable def nativeRuleAt {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    {n : ℕ} (w : Fin n → V) (φ : Semisentence ℒₛₑₜ n) : V :=
  nativeRuleInstance (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) w) φ

def projectRuleFormula {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) :
    Semisentence ℒₛₑₜ m := Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm ℒₛₑₜ m)) ▹ φ

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem nativeRuleAt_project {n m : ℕ} (w : Fin m → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (w i)) (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) :
    nativeRuleAt w (projectRuleFormula σ φ) = nativeRuleAt (w ∘ σ) φ := by
  let ht := fun i ↦ mem_internalSetTerms.mpr (hw i)
  let hs := fun i ↦ ht (σ i)
  apply nativeRuleInstance_project σ φ (quoteInternalAssignment_valid w ht).2
    (quoteInternalAssignment_valid (w ∘ σ) hs).2
  intro i
  exact (quoteInternalAssignment_value w ht (σ i)).trans (quoteInternalAssignment_value (w ∘ σ) hs i).symm

/-- In the set language the only terms are free and bound variables. -/
inductive NamedTermKind | bound | free

namespace NamedTermKind

noncomputable def code (k : NamedTermKind) (i : V) : V :=
  match k with
  | .bound => internalSetBvar i
  | .free => internalSetFvar i

def tag : NamedTermKind → ℕ | .bound => 0 | .free => 1

def stored : Fin 2 → Fin 5 := ![3,4]
def lookup : NamedTermKind → Fin 3 → Fin 5
  | .bound => ![0,2,4]
  | .free => ![0,1,4]
def termValue : Fin 4 → Fin 5 := ![0,1,2,3]

def ctor (k : NamedTermKind) : Semisentence ℒₛₑₜ 2 := boundedTaggedKPairGraph k.tag #0 #1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_ctor (k : NamedTermKind) (e : Fin 2 → V) :
    V ⊧/e k.ctor ↔ e 0 = k.code (e 1) := by
  cases k <;> simp [ctor,tag,code,eval_boundedTaggedKPairGraph_iff,internalSetBvar,internalSetFvar]

/-- A term witness in slot 3 denotes its payload index in slot 4.
Bound variables read v, free variables read ε. Lookup is total, so no
extra object-level assumption on either assignment is needed. -/
theorem zf_lookup (k : NamedTermKind) :
    𝗭𝗙 ⊢ ∀⁰* (projectRuleFormula stored k.ctor ➝ (projectRuleFormula k.lookup value.dfn ➝
      projectRuleFormula termValue internalSetTermValue.dfn)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  cases k <;> simp only [models_iff,Semiformula.eval_allClosure] <;> intro e
  all_goals
    simp [projectRuleFormula,stored,lookup,termValue,eval_ctor,code]
    intro h
    rw [h]
    simp

/-- Replay at (out,ε,v,storedTerm,index), retaining the entire side
context. The conclusion is the four-argument term-value atom, with
no index carried into its argument list. -/
theorem replay (k : NamedTermKind) (w : Fin 5 → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (w i)) {Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hCtor : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (w ∘ stored) k.ctor) Γ))
    (hRead : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (w ∘ k.lookup) value.dfn) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ termValue) internalSetTermValue.dfn) Γ) := by
  let b := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) w
  have hb := (quoteInternalAssignment_valid w (fun i ↦ mem_internalSetTerms.mpr (hw i))).2
  have h := nativeZFRule_replay _ k.zf_lookup hΓ hb
  rw [nativeRuleInstance_imp,nativeRuleInstance_imp] at h
  change InternalSetTaitProvable _ (insert (internalSetImp (nativeRuleAt w (projectRuleFormula stored k.ctor))
    (internalSetImp (nativeRuleAt w (projectRuleFormula k.lookup value.dfn))
      (nativeRuleAt w (projectRuleFormula termValue internalSetTermValue.dfn)))) Γ) at h
  rw [nativeRuleAt_project w hw stored,nativeRuleAt_project w hw k.lookup,
    nativeRuleAt_project w hw termValue] at h
  exact (h.modusPonens_context hCtor).modusPonens_context hRead

/-- Two supplied positive HF names identify the stored syntax and its
index. All other terms, including the value and both assignments, are
unrestricted; the assignment read itself must be an actual native proof. -/
theorem replay_of_names (k : NamedTermKind) (w : Fin 5 → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (w i)) {Γ : V} (hΓ : IsInternalSetSequent Γ)
    {ct ci : V} (hc : internalSetHFDecode ct = k.code (internalSetHFDecode ci))
    (ht : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w 3) (internalSetHFName ct)) Γ))
    (hi : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w 4) (internalSetHFName ci)) Γ))
    (hRead : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (w ∘ k.lookup) value.dfn) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ termValue) internalSetTermValue.dfn) Γ) := by
  apply k.replay w hw hΓ _ hRead
  apply internalSetZFProvable_hf_membershipBounded_instances
    (boundedTaggedKPairGraph_membershipBounded k.tag #0 #1) ![ct,ci] (w ∘ stored)
    ((k.eval_ctor _).mpr hc) (fun j ↦ hw (stored j)) hΓ
  intro j
  exact Fin.cases ht (fun j ↦ Fin.cases hi (fun j ↦ Fin.elim0 j) j) j

end NamedTermKind
end LO.FirstOrder.SetTheory
