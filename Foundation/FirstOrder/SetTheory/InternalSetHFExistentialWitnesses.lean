module

public import Foundation.FirstOrder.SetTheory.InternalSetHFBoundedInstances
public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationTransport
public import Foundation.FirstOrder.SetTheory.InternalSetQuantifierTupleRules

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

/-- The external fixed-arity environment corresponding to native raw
prepend. Repeated or malformed presentations are not identified or
discarded; only their existing total decoded reads are used. -/
theorem internalSetHFDecode_rawPrepend_values {n : ℕ} (c d : V) :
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
    rw [internalSetRawAssignmentPrepend_succ (ofNat_mem_ω n)
      ((mem_natCast_iff_exists_fin n _).mpr ⟨j,rfl⟩)]
    rfl

/-- A real HF-name witness introduces an unrestricted existential.
The premise is an actual consequence proof, not a semantic assertion
about an arbitrary native body. Opening the witness shifts the entire
old context and every old term; the raw parameter reads are preserved
by the existing raw prepend rather than a typed-code filter. -/
theorem InternalSetNamedConsequences.exs_hf {T n c p d : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : InternalSetNamedConsequences T (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p)
    (hExists : InternalSetTaitProvable T ({internalSetExs (internalSetHFName d)} : V)) :
    InternalSetNamedConsequences T n (internalSetHFNameAssignment n c) (internalSetExs p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hSource : IsInternalSetFormula (∅ : V) n (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨hn,hp⟩
  intro b Γ hb hΓ hNames
  let R : V := internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p)
  let Θ : V := insert R Γ
  let A : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ : V := insert (internalSetNeg A) (internalSetShiftSequent Θ)
  let b' : V := internalSetFreeShiftTuple b
  have hR : IsInternalSetOpenFormula R :=
    (hSource.mono_free (empty_subset _)).subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context hExists (internalSetHFName_formula d) hΘ
  change InternalSetTaitProvable T Δ
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hA.neg
  have hb' : b' ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
    internalSetFreeShiftTuple_mem_function hb
  have hCons := internalSetBoundCons_mem_function hn hb' fresh_term
  have hOldIncl : internalSetShiftSequent Γ ⊆ Δ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ,hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hShiftNames := internalSetShiftSequent_name_guards hb
    (fun j hj ↦ internalSetHFNameAssignment_formula (c := c) hj) hNames
  have hNewNames : ∀ j ∈ succ n, internalSetNeg
      (internalSetSyntacticSubst
        ((internalSetBoundCons n (internalSetFvar (0 : V)) b') ‘ j)
        ((internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ j)) ∈ Δ := by
    intro j hj
    rcases internalAssignmentIndex_cases hn hj with rfl | ⟨k,hk,rfl⟩
    · rw [internalSetBoundCons_zero hn hb' fresh_term,
        internalSetHFNameAssignment_rawPrepend_zero hn]
      simp [Δ,A]
    · rw [internalSetBoundCons_succ hn hb' fresh_term hk,
        internalSetHFNameAssignment_rawPrepend_succ hn hk]
      have hOld := hShiftNames k hk
      rw [internalSetHFNameAssignment_value hk] at hOld
      exact hOldIncl _ hOld
  have hPred := hBody (internalSetBoundCons n (internalSetFvar (0 : V)) b') Δ hCons hΔ hNewNames
  have hIntro := InternalSetTaitProvable.exs_intro_subst (hp.mono_free (empty_subset _))
    hb' fresh_term hΔ hPred
  have hShiftR : InternalSetTaitProvable T (insert (internalSetSyntacticShift R) Δ) := by
    change InternalSetTaitProvable T (insert (internalSetSyntacticShift
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p))) Δ)
    rw [internalSetSyntacticShift_subst_closed hSource hb]
    exact hIntro
  have hPresent : internalSetSyntacticShift R ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R,by simp [Θ],rfl⟩
    exact mem_insert.mpr (.inr hh)
  exact hShiftR.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

/-- Concrete ZF supplies the actual name-existence premise. This may
be applied repeatedly, including when the body already has unrestricted
existential prefixes and is no longer membership-bounded. -/
theorem internalSetZFNamedConsequences_exs_hf {n c p d : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : InternalSetNamedConsequences (internalSetZFAxioms : V) (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) n
      (internalSetHFNameAssignment n c) (internalSetExs p) :=
  hBody.exs_hf hp (internalSetZFProvable_hfName_exists d)

/-- Turn arbitrary actual unary HF-named consequences into an actual
application. No boundedness, external decoding, uniqueness, or semantic
truth is assumed for the native predicate. -/
theorem InternalSetNamedConsequences.hf_apply {T c p : V}
    (h : InternalSetNamedConsequences T (1 : V) (internalSetHFNameAssignment (1 : V) c) p)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hExists : InternalSetTaitProvable T
      ({internalSetExs (internalSetHFName (c ‘ (0 : V)))} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      ({internalSetApply (internalSetHFName (c ‘ (0 : V))) p} : V) := by
  apply internalSetTaitProvable_apply_of_exists_instances hExists (internalSetHFName_formula _) hp
    ?_ hRefl hSymm hRel
  intro t ht
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t]
  let A : V := internalSetSyntacticSubst t (internalSetHFName (c ‘ (0 : V)))
  let P : V := internalSetSyntacticSubst t p
  let Γ : V := {internalSetNeg A}
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula _).mono_free (empty_subset _)).syntacticSubst ht
  have hP : IsInternalSetOpenFormula P :=
    (hp.mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hA.neg
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms,ht])).2
  have hB : b ‘ (0 : V) = t := by
    simpa only [b,Fin.val_zero,cast_zero_def,Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![t] (by simp [mem_internalSetTerms,ht]) (0 : Fin 1)
  have hNames : ∀ i ∈ (1 : V), internalSetNeg
      (internalSetSyntacticSubst (b ‘ i) ((internalSetHFNameAssignment (1 : V) c) ‘ i)) ∈ Γ := by
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
    subst i
    rw [hB,internalSetHFNameAssignment_value hi]
    simp [Γ,A]
  have hProof := h b Γ hb hΓ hNames
  rw [← internalSetSyntacticSubst_eq_quoteAssignment ht] at hProof
  exact hProof.weaken ((isInternalSetSequent_singleton_iff.mpr hP).insert hA.neg)
    (by intro q hq; simpa only [Γ,P,mem_insert,mem_singleton_iff,or_comm] using hq)

/-- Concrete ZF supplies the actual HF-name witness and equality
axioms for the terminal application rule, even for a nonquoted native
predicate containing arbitrary unrestricted existential prefixes. -/
theorem internalSetZFProvable_hfApply_of_namedConsequences {c p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (h : InternalSetNamedConsequences (internalSetZFAxioms : V) (1 : V)
      (internalSetHFNameAssignment (1 : V) c) p) :
    InternalSetZFProvable (internalSetApply (internalSetHFName (c ‘ (0 : V))) p) :=
  h.hf_apply hp (internalSetZFProvable_hfName_exists _)
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Fixed external syntax notation for the terminal rule. Its premise
is actual named consequence derivability, so bounded matrices may first
be extended by any separately introduced existential prefixes. -/
theorem internalSetZFProvable_hfNamedApply_of_namedConsequences
    {φ : Semisentence ℒₛₑₜ 1} {c : V}
    (h : InternalSetNamedConsequences (internalSetZFAxioms : V) (1 : V)
      (internalSetHFNameAssignment (1 : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence φ)) :
    InternalSetZFProvable (internalSetHFNamedApply φ (c ‘ (0 : V))) :=
  internalSetZFProvable_hfApply_of_namedConsequences
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) h

/-- A fixed external bounded matrix can be compiled at a chosen raw HF
witness and immediately generalized by one unrestricted existential.
Only this fixed matrix uses semantic evaluation; the preceding closure
and terminal rules manipulate actual native proofs. -/
theorem internalSetZFNamedConsequences_exs_hf_of_membershipBounded {n : ℕ}
    {φ : Semisentence ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ) (c d : V)
    (hEval : V ⊧/(fun i ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ ((i.val : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence (Semiformula.exs φ)) := by
  have hBody := internalSetZFNamedConsequences_hf_membershipBounded hφ
    (internalSetRawAssignmentPrepend (n : V) d c) hEval
  have hp : IsInternalSetFormula (∅ : V) (succ (n : V))
      (SetSyntaxQuotation.quoteSetSemisentence φ) := by
    simpa only [num_succ_def,cast_zero_def] using
      isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  apply internalSetZFNamedConsequences_exs_hf hp
  simpa only [num_succ_def,cast_zero_def] using hBody

end LO.FirstOrder.SetTheory
