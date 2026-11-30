module

public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignmentPrepend
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedSchemas

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace RealizedAssignment

private def numeralTest (j : ℕ) : Semisentence ℒₛₑₜ 2 :=
  ∀⁰ (projectRuleFormula (fun _ : Fin 1 ↦ (0 : Fin 3)) (SetCodeExpr.nat j).name ➝ readBody)

private theorem tuple_entry_rule {m : ℕ} (j : Fin m) :
    𝗭𝗙 ⊢ ∀⁰* (quoteNativeTuple.dfn m ➝ projectRuleFormula ![j.succ,0] (numeralTest j)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have pEval {n k : ℕ} (σ : Fin n → Fin k) (φ : Semisentence ℒₛₑₜ n) (f : Fin k → M) :
    M ⊧/f (projectRuleFormula σ φ) ↔ M ⊧/(f ∘ σ) φ := Semiformula.eval_substs _ _
  have hB (f : Fin 3 → M) : M ⊧/f readBody ↔ f 0 ∈ domain (f 2) ∧ f 1 = (f 2) ‘ (f 0) := by simp [readBody]
  have hN (f : Fin 2 → M) : M ⊧/f (numeralTest j) ↔ (j.val : M) ∈ domain (f 1) ∧ f 0 = (f 1) ‘ (j.val : M) := by
    simp [numeralTest,pEval,hB]
  simp [models_iff,pEval,hN]
  intro e he
  rw [he]
  let v := fun i : Fin m ↦ e i.succ
  have hv : quoteNativeTuple v ∈ range (quoteNativeTuple v) ^ (m : M) :=
    mem_function_range_of_mem_function (quoteNativeTuple_mem_function v (fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  exact ⟨(domain_eq_of_mem_function hv).symm ▸ (mem_natCast_iff_exists_fin m _).mpr ⟨j,rfl⟩,(quoteNativeTuple_value v j).symm⟩

private theorem tuple_finite_rule (m : ℕ) :
    𝗭𝗙 ⊢ ∀⁰* (quoteNativeTuple.dfn m ➝ projectRuleFormula ![0] finiteAssignment) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hpr (f : Fin (m+1) → M) : M ⊧/f (projectRuleFormula ![0] finiteAssignment) ↔ M ⊧/(f ∘ ![0]) finiteAssignment :=
    Semiformula.eval_substs _ _
  have hf (f : Fin 1 → M) : M ⊧/f finiteAssignment ↔ ∃ k ∈ (ω : M), f 0 ∈ range (f 0) ^ k := by simp [finiteAssignment]
  simp [models_iff,hpr,hf]
  intro e he
  rw [he]
  let v := fun i : Fin m ↦ e i.succ
  exact ⟨m,ofNat_mem_ω m, mem_function_range_of_mem_function (quoteNativeTuple_mem_function v (fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))⟩

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem quote_numeralTest (j : ℕ) :
    quoteSetSemisentence (V := V) (numeralTest j) = matrix (internalSetCodeName (j : V)) := by
  unfold matrix
  rw [internalSetCodeName_nat,internalSetClosedBoundRename_quote]
  exact congrArg internalSetAll (internalSetImp_quoteFormula Empty.elim _ _).symm

end RealizedAssignment

namespace InternalSetRealizedAssignment
open RealizedAssignment
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual tuple graph used by the schema's existential supplies all
initial index certificates, as well as the finite-domain proof for binders.
In particular m=1 is Separation and m=2 is Replacement. -/
theorem of_tupleGraph {Γ v : V} {m : ℕ} (w : Fin m → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i)) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
      (quoteNativeTuple (v :> w)) (quoteNativeTuple.dfn m)) Γ)) :
    InternalSetRealizedAssignment Γ (m : V) (quoteNativeTuple w) v ∧
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance (quoteNativeTuple ![v]) finiteAssignment) Γ) := by
  let W := v :> w
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := Fin.cases hv hw
  have ht := quoteNativeTuple_mem_function w (fun i ↦ mem_internalSetTerms.mpr (hw i))
  have hΓ := hg.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have A := (quoteInternalAssignment_valid W (fun i ↦ mem_internalSetTerms.mpr (hW i))).2
  rw [native_rule_at_eq W hW] at hg
  have run {k : ℕ} (p : Semisentence ℒₛₑₜ k) (σ : Fin k → Fin (m+1))
      (h : 𝗭𝗙 ⊢ ∀⁰* (quoteNativeTuple.dfn m ➝ projectRuleFormula σ p)) :
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (W ∘ σ) p) Γ) := by
    have H := nativeZFRule_replay _ h hΓ A
    rw [nativeRuleInstance_imp] at H
    have HH := H.modusPonens_context hg
    change InternalSetTaitProvable _ (insert (nativeRuleAt W (projectRuleFormula σ p)) Γ) at HH
    rwa [nativeRuleAt_project W hW σ] at HH
  constructor
  · refine ⟨hΓ,ofNat_mem_ω m,ht,hv,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin m i).mp hi
    rw [quoteNativeTuple_value]
    have H := run _ _ (tuple_entry_rule j)
    have P : W ∘ (![j.succ,0] : Fin 2 → Fin (m+1)) = ![w j,v] := Matrix.fun_eq_vec_two
    rw [P,← native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro (hw j) hv)] at H
    change InternalSetTaitProvable _ (insert (internalSetSubst _ _ _ _ (quoteSetSemisentence (numeralTest j))) Γ) at H
    rwa [quote_numeralTest j] at H
  · have H := run _ _ (tuple_finite_rule m)
    have P : W ∘ (![0] : Fin 1 → Fin (m+1)) = ![v] := Matrix.fun_eq_vec_one
    rwa [P,← native_rule_at_eq _ (by simpa)] at H

end InternalSetRealizedAssignment
end LO.FirstOrder.SetTheory
