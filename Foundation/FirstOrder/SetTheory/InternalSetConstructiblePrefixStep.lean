module

public import Foundation.FirstOrder.SetTheory.InternalSetRealizedFreeEnvironment
public import Foundation.FirstOrder.SetTheory.InternalSetConservativeEigenContext

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace RealizedAssignment

def prefixSeed : Semisentence ℒₛₑₜ 1 := finiteAssignment ⋏ constructibleRange
def prefixStep : Semisentence ℒₛₑₜ 3 := internalSetIntrinsicPrepend.dfn ⋏ projectRuleFormula ![0] constructibleRange

theorem zf_prefixSeed : 𝗭𝗙 ⊢ (∃⁰ prefixSeed : Sentence ℒₛₑₜ) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  suffices h : M ⊧/![(∅ : M)] prefixSeed by
    simp only [models_iff,Semiformula.eval_ex] 
    exact ⟨∅,h⟩
  simp [prefixSeed,finiteAssignment,constructibleRange]
  exact ⟨0,zero_mem_ω,(IsInternalAssignment.empty _).2⟩

theorem zf_prefixStep : 𝗭𝗙 ⊢ ∀⁰* (projectRuleFormula (![0] : Fin 1 → Fin 2) isConstructibleFormula ➝
    (projectRuleFormula ![1] finiteAssignment ➝ (projectRuleFormula ![1] constructibleRange ➝ (∃⁰ prefixStep)))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula := ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  have hp {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) (e : Fin m → M) :
    M ⊧/e (projectRuleFormula σ φ) ↔ M ⊧/(e ∘ σ) φ := Semiformula.eval_substs _ _
  have hc (e : Fin 1 → M) : M ⊧/e constructibleRange ↔ ∀ z ∈ range (e 0), IsConstructible z := by simp [constructibleRange]
  have hf (e : Fin 1 → M) : M ⊧/e finiteAssignment ↔ ∃ k ∈ (ω : M), e 0 ∈ range (e 0) ^ k := by simp [finiteAssignment]
  have hs (e : Fin 3 → M) : M ⊧/e prefixStep ↔
      e 0 = internalSetIntrinsicPrepend (e 1) (e 2) ∧ ∀ z ∈ range (e 0), IsConstructible z := by simp [prefixStep,hp,hc]
  simp [models_iff,hp,hf,hc,hs]
  intro e hw k hk hv hr z hz
  let A := insert (e 0) (range (e 1))
  have ha : e 0 ∈ A := mem_insert.mpr (.inl rfl)
  have ht : IsInternalAssignment A k (e 1) :=
    ⟨hk,mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  rw [internalSetIntrinsicPrepend_eq ht ha] at hz
  rcases mem_insert.mp (range_subset_of_mem_function (ht.prepend ha).2 z hz) with rfl | h
  · exact hw
  · exact hr _ h

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem ctx_shift_at {Γ Δ : V} {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ m) (hΔ : IsInternalSetSequent Δ) (hsub : internalSetShiftSequent Γ ⊆ Δ)
    (h : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w φ) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (fun i ↦ internalSetTermFreeShift (w i)) φ) Δ) := by
  have H := h.shift
  rw [internalSetShiftSequent_insert,shift_at w hw] at H
  exact H.weaken (hΔ.insert (H.sequent.2 _ (by simp))) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert.mpr (.inl rfl)
    · exact mem_insert.mpr (.inr (hsub x hx)))

theorem native_prefixStep {Γ w v : V} (hw : IsInternalSetTerm (ω : V) 0 w) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hΓ : IsInternalSetSequent Γ)
    (hC : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst w (quoteSetSemisentence isConstructibleFormula)) Γ))
    (hF : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v] finiteAssignment) Γ))
    (hR : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v] constructibleRange) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![w,v] (∃⁰ prefixStep)) Γ) := by
  let W : Fin 2 → V := ![w,v]
  have hW : ∀ j, IsInternalSetTerm (ω : V) 0 (W j) := by simpa [W,Fin.forall_fin_succ] using And.intro hw hv
  have H := nativeZFRule_replay _ zf_prefixStep hΓ (quoteInternalAssignment_valid W (fun j ↦ mem_internalSetTerms.mpr (hW j))).2
  rw [nativeRuleInstance_imp,nativeRuleInstance_imp,nativeRuleInstance_imp] at H
  change InternalSetTaitProvable _ (insert (internalSetImp (nativeRuleAt W (projectRuleFormula _ _)) (internalSetImp
    (nativeRuleAt W (projectRuleFormula _ _)) (internalSetImp (nativeRuleAt W (projectRuleFormula _ _)) _))) _) at H
  rw [nativeRuleAt_project W hW,nativeRuleAt_project W hW,nativeRuleAt_project W hW] at H
  have he0 : W ∘ (![0] : Fin 1 → Fin 2) = ![w] := Matrix.fun_eq_vec_one
  have he1 : W ∘ (![1] : Fin 1 → Fin 2) = ![v] := Matrix.fun_eq_vec_one
  rw [he0,he1] at H
  rw [internalSetSyntacticSubst_eq_quoteAssignment hw] at hC
  exact ((H.modusPonens_context hC).modusPonens_context hF).modusPonens_context hR

end RealizedAssignment

namespace IsConservativeEigenContext
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem shifted_cons {Γ Δ σ n t b : V} (h : IsConservativeEigenContext Γ Δ σ)
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm (ω : V) 0 t) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    nativeOpenTupleAction (internalSetFreeShiftTuple σ) (internalSetBoundCons n t b) =
      internalSetBoundCons n (internalSetTermFreeShift (nativeOpenTermAction σ t))
        (internalSetFreeShiftTuple (nativeOpenTupleAction σ b)) := by
  have hB := internalSetBoundCons_mem_function hn hb ht
  let hs := internalSetFreeShiftTuple_mem_function h.2.2.1
  have hB' := internalSetFreeShiftTuple_mem_function (h.tuple_typed hb)
  have ht' := (h.term_typed ht).termFreeShift
  apply nativeFunction_eq_of_values (internalSetTermSubstMap_mem_function hB (IsInternalAssignment.empty _).2 hs)
    (internalSetBoundCons_mem_function hn hB' ht')
  intro j hj
  rw [tuple_value hB hj]
  rcases mem_ω_eq_zero_or_eq_succ (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hj) with rfl | ⟨i,_,rfl⟩
  · rw [internalSetBoundCons_zero hn hb ht,internalSetBoundCons_zero hn hB' ht',h.shift_term ht]
  · have hi : i ∈ n := by
      rcases mem_succ_iff.mp hj with eq | lt
      · exact eq ▸ mem_succ_self i
      · exact (IsOrdinal.nat hn).transitive _ lt _ (mem_succ_self i)
    have hm := mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
    rw [internalSetBoundCons_succ hn hb ht hi,internalSetBoundCons_succ hn hB' ht' hi,
      internalSetFreeShiftTuple_value (h.tuple_typed hb) hi,tuple_value hb hi,h.shift_term hm]

end IsConservativeEigenContext
end LO.FirstOrder.SetTheory
