module

public import Foundation.FirstOrder.SetTheory.InternalSetHFBoundedConsequences
public import Foundation.FirstOrder.SetTheory.InternalSetHFQuantifierFreeProofs
public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_index_mem {n : ℕ} (i : Fin n) : ((i : ℕ) : V) ∈ (n : V) :=
  (mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩

private theorem setTerm_exists_bvar {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    ∃ i : Fin n, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i,rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact f.elim

private theorem raw_prepend_values {n : ℕ} (c d : V) :
    (fun i : Fin (n + 1) ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ ((i : ℕ) : V))) =
      (internalSetHFDecode d :> fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.val_zero,cast_zero_def,Matrix.cons_val_zero] using
      congrArg internalSetHFDecode (internalSetRawAssignmentPrepend_zero
        (d := d) (c := c) (ofNat_mem_ω n))
  · change internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ (succ ((j : ℕ) : V))) = _
    rw [internalSetRawAssignmentPrepend_succ (ofNat_mem_ω n) (native_index_mem j)]
    rfl

private theorem compile_bounded_aux {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ) :
    ∀ (ε : ξ → Empty) (c : V),
      V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V)))
        (Rew.rewriteMap ε ▹ φ) →
      InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
        (internalSetHFNameAssignment (n : V) c)
        (SetSyntaxQuotation.quoteSetSemisentence (Rew.rewriteMap ε ▹ φ)) := by
  induction hφ with
  | verum => intro ε c _; exact .verum _ _ _
  | falsum => intro ε c hEval; exact False.elim hEval
  | rel r v =>
    intro ε c hEval
    exact internalSetZFNamedConsequences_hf_quantifierFree
      (.rel r (Rew.rewriteMap ε ∘ v)) c hEval
  | nrel r v =>
    intro ε c hEval
    exact internalSetZFNamedConsequences_hf_quantifierFree
      (.nrel r (Rew.rewriteMap ε ∘ v)) c hEval
  | and _ _ ihφ ihψ =>
    intro ε c hEval
    exact (ihφ ε c hEval.1).and (ihψ ε c hEval.2)
  | or _ _ ihφ ihψ =>
    intro ε c hEval
    rcases hEval with hEval | hEval
    · exact (ihφ ε c hEval).or_left (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)
    · exact (ihψ ε c hEval).or_right (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)
  | @ball ξ n t φ _ ih =>
    intro ε c hEval
    rw [rew_membershipBall,Rew.q_rewriteMap] at hEval ⊢
    obtain ⟨i,hi⟩ := setTerm_exists_bvar (Rew.rewriteMap ε t)
    rw [hi] at hEval ⊢
    rw [eval_membershipBall] at hEval
    have hp : IsInternalSetFormula (∅ : V) (succ (n : V))
        (SetSyntaxQuotation.quoteSetSemisentence (Rew.rewriteMap ε ▹ φ)) :=
      isInternalSetFormula_quoteSetSemisentence (∅ : V) _
    rw [quoteSetSemisentence_membershipBall]
    apply InternalSetNamedConsequences.membershipBall_hf (native_index_mem i) hp
    · apply internalSetHFMemberConsequences_of_body hp
      intro d hd
      apply ih ε (internalSetRawAssignmentPrepend (n : V) d c)
      rw [raw_prepend_values]
      exact hEval (internalSetHFDecode d) hd
    · exact internalSetZF_hfMembersCoverage (c ‘ ((i : ℕ) : V))
  | @bex ξ n t φ _ ih =>
    intro ε c hEval
    rw [rew_membershipBex,Rew.q_rewriteMap] at hEval ⊢
    obtain ⟨i,hi⟩ := setTerm_exists_bvar (Rew.rewriteMap ε t)
    rw [hi] at hEval ⊢
    rw [eval_membershipBex] at hEval
    obtain ⟨x,hx,hBody⟩ := hEval
    have hxHF : x ∈ cumulativeHierarchy (ω : V) :=
      (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _
        (internalSetHFDecode_mem_cumulativeHierarchy_omega _) x hx
    obtain ⟨d,_hd,hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hxHF
    have hMem : internalSetHFDecode d ∈ internalSetHFDecode (c ‘ ((i : ℕ) : V)) := by
      rw [hDecode]
      exact hx
    have hp : IsInternalSetFormula (∅ : V) (succ (n : V))
        (SetSyntaxQuotation.quoteSetSemisentence (Rew.rewriteMap ε ▹ φ)) :=
      isInternalSetFormula_quoteSetSemisentence (∅ : V) _
    rw [quoteSetSemisentence_membershipBex]
    apply InternalSetNamedConsequences.membershipBex_hf (native_index_mem i) hp
    · apply ih ε (internalSetRawAssignmentPrepend (n : V) d c)
      rw [raw_prepend_values,hDecode]
      exact hBody
    · exact internalSetZFNameRel_hfName_mem hMem
    · exact internalSetZFProvable_hfName_exists d

/-- Truth of one fixed external membership-bounded formula compiles to
an actual signed native consequence at arbitrary raw HF presentations.
External induction is used only on the given external formula; native
rank induction handles the possibly nonstandard bounding presentations. -/
theorem internalSetZFNamedConsequences_hf_membershipBounded {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence φ) := by
  simpa only [Rew.rewriteMap_id,ReflectiveRewriting.id_app] using
    compile_bounded_aux hφ id c (by
      simpa only [Rew.rewriteMap_id,ReflectiveRewriting.id_app] using hEval)

/-- Falsehood of the fixed bounded formula gives its literal native
negative consequence, by external bounded negation and exact quotation. -/
theorem internalSetZFNamedConsequences_hf_membershipBounded_neg {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : ¬ V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  change InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
    (internalSetHFNameAssignment (n : V) c)
    (internalSetNeg (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode Empty.elim φ))
  rw [internalSetNeg_quoteFormula]
  apply internalSetZFNamedConsequences_hf_membershipBounded hφ.neg c
  simpa using hEval

private theorem unary_instances {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (c : V)
    (hEval : V ⊧/![internalSetHFDecode c] φ) :
    ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable (internalSetZFAxioms : V)
        (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
          ({internalSetSyntacticSubst t (SetSyntaxQuotation.quoteSetSemisentence φ)} : V)) := by
  let C : V := quoteInternalAssignment ({c} : V) ![c]
  have hC : C ‘ (0 : V) = c := by
    simpa only [C,Fin.val_zero,cast_zero_def,Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![c] (by simp : ∀ i : Fin 1, (![c] i) ∈ ({c} : V)) (0 : Fin 1)
  have he : (fun i : Fin 1 ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) =
      ![internalSetHFDecode c] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Fin.val_zero,cast_zero_def,hC,Matrix.cons_val_zero]
  have hNamed := internalSetZFNamedConsequences_hf_membershipBounded hφ C
    (by simpa only [he] using hEval)
  intro t ht
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t]
  let A : V := internalSetSyntacticSubst t (internalSetHFName c)
  let P : V := internalSetSyntacticSubst t (SetSyntaxQuotation.quoteSetSemisentence φ)
  let Γ : V := {internalSetNeg A}
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst ht
  have hP : IsInternalSetOpenFormula P :=
    ((isInternalSetFormula_quoteSetSemisentence (∅ : V) φ).mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hA.neg
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms,ht])).2
  have hB : b ‘ (0 : V) = t := by
    simpa only [b,Fin.val_zero,cast_zero_def,Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![t] (by simp [mem_internalSetTerms,ht]) (0 : Fin 1)
  have hNames : ∀ i ∈ (1 : V), internalSetNeg
      (internalSetSyntacticSubst (b ‘ i) ((internalSetHFNameAssignment (1 : V) C) ‘ i)) ∈ Γ := by
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
    subst i
    rw [hB,internalSetHFNameAssignment_value hi,hC]
    simp [Γ,A]
  have hProof := hNamed b Γ hb hΓ hNames
  rw [← internalSetSyntacticSubst_eq_quoteAssignment ht] at hProof
  exact hProof.weaken ((isInternalSetSequent_singleton_iff.mpr hP).insert hA.neg)
    (by intro q hq; simpa only [Γ,P,mem_insert,mem_singleton_iff,or_comm] using hq)

/-- A true fixed external bounded unary predicate at any decoded raw
presentation has an actual native proof of its named application. -/
theorem internalSetZFProvable_hfNamedApply_membershipBounded
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : V ⊧/![internalSetHFDecode c] φ) :
    InternalSetZFProvable (internalSetHFNamedApply φ c) := by
  exact internalSetTaitProvable_apply_of_exists_instances
    (internalSetZFProvable_hfName_exists c) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    (unary_instances hφ c hEval)
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Falsehood gives an actual native refutation of named application.
There is no unrestricted truth reflection, assumed proof conclusion,
or external standardness requirement on presentations or derivations. -/
theorem internalSetZFProvable_hfNamedApply_membershipBounded_neg
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : ¬ V ⊧/![internalSetHFDecode c] φ) :
    InternalSetZFProvable (internalSetNeg (internalSetHFNamedApply φ c)) := by
  apply internalSetTaitProvable_not_apply_of_instances (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
  · intro t ht
    have hNeg := unary_instances hφ.neg c (by simpa using hEval) t ht
    change InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
        ({internalSetSyntacticSubst t
          (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
            SetSyntaxQuotation.setRelCode Empty.elim (∼φ))} : V)) at hNeg
    rw [← internalSetNeg_quoteFormula] at hNeg
    change InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
        ({internalSetSyntacticSubst t
          (internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence φ))} : V)) at hNeg
    rw [internalSetSyntacticSubst_neg t
      (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)] at hNeg
    exact hNeg
  · exact quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl)

end LO.FirstOrder.SetTheory
