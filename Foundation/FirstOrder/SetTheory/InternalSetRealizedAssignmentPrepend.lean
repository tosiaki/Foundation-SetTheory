module

public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignment
public import Foundation.FirstOrder.SetTheory.InternalSetQuantifierTupleRules

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace RealizedAssignment

def finiteAssignment : Semisentence ℒₛₑₜ 1 := f“v. ∃ k ∈ !isω, v ∈ !function.dfn (!range.dfn v) k”

/-- The semantic finite domain has a witness, but the caller never needs to name it. -/
theorem finite_graph_rules : 𝗭𝗙 ⊢ ∀⁰* (projectRuleFormula (![0] : Fin 1 → Fin 3) finiteAssignment ➝
    (projectRuleFormula ![2,1,0] internalSetIntrinsicPrepend.dfn ➝
      (projectRuleFormula ![2] finiteAssignment ⋏ (∃⁰ nativeBinderAssignmentGuard)))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hf (f : Fin 1 → M) : M ⊧/f finiteAssignment ↔ ∃ k ∈ (ω : M), f 0 ∈ range (f 0) ^ k := by simp [finiteAssignment]
  have hg (f : Fin 4 → M) : M ⊧/f nativeBinderAssignmentGuard ↔
      f 0 ∈ (ω : M) ∧ f 1 ∈ range (f 1) ^ (f 0) ∧ f 3 = internalSetIntrinsicPrepend (f 2) (f 1) := by
    simp [nativeBinderAssignmentGuard]
  have hpr {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) (e : Fin m → M) :
      M ⊧/e (projectRuleFormula σ φ) ↔ M ⊧/(e ∘ σ) φ := Semiformula.eval_substs _ _
  simp [models_iff,hpr,hf,hg]
  intro e k hk hv hq
  refine ⟨?_,⟨k,hk,hv,hq⟩⟩
  let A := insert (e 1) (range (e 0))
  have ht : IsInternalAssignment A k (e 0) :=
    ⟨hk,mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  have hw : e 1 ∈ A := mem_insert.mpr (.inl rfl)
  rw [hq,internalSetIntrinsicPrepend_eq ht hw]
  exact ⟨succ k,ω_succ_closed hk,mem_function_range_of_mem_function (ht.prepend hw).2⟩

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem native_rule_at_eq {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ m) :
    nativeRuleInstance (quoteNativeTuple w) φ = nativeRuleAt w φ := by
  rw [quoteNativeTuple_eq_quoteInternalAssignment w (fun i ↦ mem_internalSetTerms.mpr (hw i))]
  rfl

theorem shift_at {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ m) :
    internalSetSyntacticShift (nativeRuleAt w φ) = nativeRuleAt (fun i ↦ internalSetTermFreeShift (w i)) φ :=
  internalSetSyntacticShift_subst_quote w (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) hw

private theorem graph_consequences {Γ v w q : V}
    (hv : IsInternalSetTerm (ω : V) 0 v) (hw : IsInternalSetTerm (ω : V) 0 w) (hq : IsInternalSetTerm (ω : V) 0 q)
    (hFinite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance (quoteNativeTuple ![v]) finiteAssignment) Γ))
    (hGraph : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![q,w,v]) internalSetIntrinsicPrepend.dfn) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance (quoteNativeTuple ![q]) finiteAssignment) Γ) ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v,w,q] (∃⁰ nativeBinderAssignmentGuard)) Γ) := by
  let W : Fin 3 → V := ![v,w,q]
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by simpa [W,Fin.forall_fin_succ] using And.intro hv (And.intro hw hq)
  have A := (quoteInternalAssignment_valid W (fun i ↦ mem_internalSetTerms.mpr (hW i))).2
  have hΓ := hFinite.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have h := nativeZFRule_replay _ finite_graph_rules hΓ A
  rw [nativeRuleInstance_imp,nativeRuleInstance_imp,nativeRuleInstance_and] at h
  change InternalSetTaitProvable _ (insert (internalSetImp (nativeRuleAt W (projectRuleFormula _ _))
    (internalSetImp (nativeRuleAt W (projectRuleFormula _ _)) (internalSetAnd (nativeRuleAt W (projectRuleFormula _ _)) _))) Γ) at h
  rw [nativeRuleAt_project W hW,nativeRuleAt_project W hW,nativeRuleAt_project W hW] at h
  have h1 : W ∘ (![0] : Fin 1 → Fin 3) = ![v] := Matrix.fun_eq_vec_one
  have h2 : W ∘ (![2,1,0] : Fin 3 → Fin 3) = ![q,w,v] := Matrix.fun_eq_vec_three
  have h3 : W ∘ (![2] : Fin 1 → Fin 3) = ![q] := Matrix.fun_eq_vec_one
  rw [h1,h2,h3] at h
  rw [native_rule_at_eq _ (by simpa)] at hFinite ⊢
  rw [native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro hq (And.intro hw hv))] at hGraph
  have h' := (h.modusPonens_context hFinite).modusPonens_context hGraph
  exact ⟨h'.and_elim_left_context,h'.and_elim_right_context⟩

/-- Eliminate the fresh witness of a contextual existential, while conserving
an arbitrary native goal independent of that witness. -/
theorem elim_exists_at {Γ target : V} {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ (m+1)) (hΓ : IsInternalSetSequent Γ) (ht : IsInternalSetOpenFormula target)
    (hEx : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w (∃⁰ φ)) Γ))
    (caseProof : let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
      let g := nativeRuleAt y φ
      let Δ := insert (internalSetNeg g) (internalSetShiftSequent Γ)
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ) →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticShift target) Δ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert target Γ) := by
  let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
  let g := nativeRuleAt y φ
  let Δ := insert (internalSetNeg g) (internalSetShiftSequent Γ)
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) :=
    Fin.cases (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) (fun i ↦ (hw i).termFreeShift)
  have hop : IsInternalSetOpenFormula g := (isInternalSetFormula_quoteSetSemisentence (ω : V) φ).subst
    zero_mem_ω (quoteInternalAssignment_valid y (fun i ↦ mem_internalSetTerms.mpr (hy i))).2 internalSetFreeIdentityMap_mem_function
  have hΔ := hΓ.shift.insert hop.neg
  have had : InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ) :=
    internalSetTaitProvable_closed (p := g) (hΔ.insert hop) (by exact mem_insert.mpr (.inl rfl))
      (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))
  have hcase := caseProof had
  have H : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w (∃⁰ φ)) (insert target Γ)) :=
    hEx.weaken ((hΓ.insert ht).insert (hEx.sequent.2 _ (by simp))) (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert.mpr (.inl rfl)
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  apply H.exs_elim_subst_quote (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) hw (hΓ.insert ht)
  rw [internalSetShiftSequent_insert]
  convert hcase using 1
  ext x
  simp [nativeRuleAt,nativeRuleInstance,quoteSetSemisentence,or_left_comm]

end RealizedAssignment

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem internalSetFreeShiftTuple_boundCons {n b w : V} (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hw : IsInternalSetTerm (ω : V) 0 w) :
    internalSetFreeShiftTuple (internalSetBoundCons n w b) =
      internalSetBoundCons n (internalSetTermFreeShift w) (internalSetFreeShiftTuple b) := by
  have hB := internalSetBoundCons_mem_function hn hb hw
  have hS := internalSetFreeShiftTuple_mem_function hb
  apply nativeFunction_eq_of_values (internalSetFreeShiftTuple_mem_function hB) (internalSetBoundCons_mem_function hn hS hw.termFreeShift)
  intro j hj
  rw [internalSetFreeShiftTuple_value hB hj]
  rcases mem_ω_eq_zero_or_eq_succ (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hj) with rfl | ⟨i,_,rfl⟩
  · rw [internalSetBoundCons_zero hn hS hw.termFreeShift,internalSetBoundCons_zero hn hb hw]
  · have hi : i ∈ n := by
      rcases mem_succ_iff.mp hj with eq | lt
      · exact eq ▸ mem_succ_self i
      · exact (IsOrdinal.nat hn).transitive _ lt _ (mem_succ_self i)
    rw [internalSetBoundCons_succ hn hS hw.termFreeShift hi,internalSetBoundCons_succ hn hb hw hi,internalSetFreeShiftTuple_value hb hi]

namespace InternalSetRealizedAssignment
open RealizedAssignment

/-- Push a graph witness without requiring an open term that names the
previous length. The length witness exists only inside the native proof. -/
theorem prepend_graph {Γ n b v w q : V} (h : InternalSetRealizedAssignment Γ n b v)
    (hw : IsInternalSetTerm (ω : V) 0 w) (hq : IsInternalSetTerm (ω : V) 0 q)
    (hFinite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance (quoteNativeTuple ![v]) finiteAssignment) Γ))
    (hGraph : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![q,w,v]) internalSetIntrinsicPrepend.dfn) Γ)) :
    InternalSetRealizedAssignment Γ (succ n) (internalSetBoundCons n w b) q ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance (quoteNativeTuple ![q]) finiteAssignment) Γ) := by
  have hv := h.2.2.2.1
  obtain ⟨hF,hG⟩ := graph_consequences hv hw hq hFinite hGraph
  have hB := internalSetBoundCons_mem_function h.2.1 h.2.2.1 hw
  refine ⟨⟨h.1,ω_succ_closed h.2.1,hB,hq,?_⟩,hF⟩
  intro j hj
  let out := (internalSetBoundCons n w b) ‘ j
  have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hB _ (value_mem_range hB hj))
  have hopen : IsInternalSetOpenFormula (entry j out q) := ((matrix_typed j).mono_free (empty_subset (ω : V))).subst
    zero_mem_ω (quoteNativeTuple_mem_function ![out,q] (by simpa [Fin.forall_fin_succ] using And.intro (mem_internalSetTerms.mpr ht) (mem_internalSetTerms.mpr hq))) internalSetFreeIdentityMap_mem_function
  let W : Fin 3 → V := ![v,w,q]
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by simpa [W,Fin.forall_fin_succ] using And.intro hv (And.intro hw hq)
  apply elim_exists_at W hW nativeBinderAssignmentGuard h.1 hopen hG
  dsimp only []
  intro g
  let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (W i)
  let Δ := insert (internalSetNeg (nativeRuleAt y nativeBinderAssignmentGuard)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := g.sequent.subset (show Δ ⊆ insert _ Δ by intro t ht'; simp [ht'])
  have h' := h.shift.weaken hΔ (show internalSetShiftSequent Γ ⊆ Δ by intro t ht'; exact mem_insert.mpr (.inr ht'))
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) :=
    Fin.cases (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) (fun i ↦ (hW i).termFreeShift)
  have hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance (quoteNativeTuple y) nativeBinderAssignmentGuard) Δ) := by
    rw [native_rule_at_eq y hy]; exact g
  have eqy : y = ![internalSetFvar (0 : V),internalSetTermFreeShift v,internalSetTermFreeShift w,internalSetTermFreeShift q] := Matrix.fun_eq_vec_four
  rw [eqy] at hg
  have hh := h'.prepend (hy 0) hw.termFreeShift hq.termFreeShift hg
  have HR := hh.2.2.2.2 j hj
  rw [← internalSetFreeShiftTuple_boundCons h.2.1 h.2.2.1 hw,internalSetFreeShiftTuple_value hB hj] at HR
  rw [shift_entry j ht hq]
  exact HR

end InternalSetRealizedAssignment
end LO.FirstOrder.SetTheory
