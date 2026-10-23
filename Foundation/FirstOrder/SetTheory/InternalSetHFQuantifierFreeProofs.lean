module

public import Foundation.FirstOrder.SetTheory.InternalSetHFNameAssignments
public import Foundation.FirstOrder.SetTheory.InternalSetNamedConsequences
public import Foundation.FirstOrder.SetTheory.InternalSetHFAtomicDiagrams
public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationFromInstances
public import Foundation.FirstOrder.SetTheory.InternalSetHFNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameExistence

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The external quantifier-free fragment of set-theoretic syntax. This
predicate does not classify arbitrary native formula codes as standard. -/
inductive IsSetQuantifierFree {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | verum : IsSetQuantifierFree (⊤ : Semiformula ℒₛₑₜ ξ n)
  | falsum : IsSetQuantifierFree (⊥ : Semiformula ℒₛₑₜ ξ n)
  | rel (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsSetQuantifierFree (.rel r v)
  | nrel (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsSetQuantifierFree (.nrel r v)
  | and {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsSetQuantifierFree φ → IsSetQuantifierFree ψ → IsSetQuantifierFree (φ ⋏ ψ)
  | or {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsSetQuantifierFree φ → IsSetQuantifierFree ψ → IsSetQuantifierFree (φ ⋎ ψ)

theorem IsSetQuantifierFree.neg {φ : Semiformula ℒₛₑₜ ξ n}
    (h : IsSetQuantifierFree φ) : IsSetQuantifierFree (∼φ) := by
  induction h with
  | verum => exact .falsum
  | falsum => exact .verum
  | rel r v => exact .nrel r v
  | nrel r v => exact .rel r v
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂

theorem IsSetQuantifierFree.imp {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsSetQuantifierFree φ) (hψ : IsSetQuantifierFree ψ) :
    IsSetQuantifierFree (φ ➝ ψ) := .or hφ.neg hψ

theorem IsSetQuantifierFree.iff {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsSetQuantifierFree φ) (hψ : IsSetQuantifierFree ψ) :
    IsSetQuantifierFree (φ ⭤ ψ) := .and (hφ.imp hψ) (hψ.imp hφ)

/-- The quantifier-free fragment embeds in the existing external
membership-bounded fragment. -/
theorem IsSetQuantifierFree.membershipBounded {φ : Semiformula ℒₛₑₜ ξ n}
    (h : IsSetQuantifierFree φ) : IsMembershipBounded φ := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r v
  | nrel r v => exact .nrel r v
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

private theorem setTerm_exists_bvar {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    ∃ i : Fin n, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i,rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact f.elim

private theorem setTerm_pair_bvars {n : ℕ} (v : Fin 2 → Semiterm ℒₛₑₜ Empty n) :
    ∃ i j : Fin n, v = ![Semiterm.bvar i,Semiterm.bvar j] := by
  obtain ⟨i,hi⟩ := setTerm_exists_bvar (v 0)
  obtain ⟨j,hj⟩ := setTerm_exists_bvar (v 1)
  refine ⟨i,j,?_⟩
  funext k
  refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun m ↦ Fin.elim0 m) l) k
  · exact hi
  · exact hj

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_index_mem {n : ℕ} (i : Fin n) : ((i : ℕ) : V) ∈ (n : V) :=
  (mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩

/-- A proof compiler for one fixed external quantifier-free formula.
The presentation graph, its HF entries, the term assignment and resulting
native derivations can all be internally nonstandard. No native syntax
is decoded into external syntax, and no semantic completeness is invoked. -/
theorem internalSetZFNamedConsequences_hf_quantifierFree {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence φ) := by
  induction hφ with
  | verum =>
    exact InternalSetNamedConsequences.verum _ _ _
  | falsum =>
    exact False.elim hEval
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨i,j,rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) =
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameRel_hfName_eq hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.rel hi hj hAtom
    | mem =>
      obtain ⟨i,j,rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) ∈
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameRel_hfName_mem hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.rel hi hj hAtom
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨i,j,rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) ≠
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameNRel_hfName_ne hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.nrel hi hj hAtom
    | mem =>
      obtain ⟨i,j,rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) ∉
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameNRel_hfName_not_mem hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.nrel hi hj hAtom
  | and _ _ ihφ ihψ =>
    exact (ihφ hEval.1).and (ihψ hEval.2)
  | or hφ hψ ihφ ihψ =>
    rcases hEval with hEval | hEval
    · exact (ihφ hEval).or_left (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)
    · exact (ihψ hEval).or_right (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)

/-- Falsehood of the fixed external quantifier-free formula compiles to
an actual native proof of its literal negation. -/
theorem internalSetZFNamedConsequences_hf_quantifierFree_neg {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : ¬ V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  change InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
    (internalSetHFNameAssignment (n : V) c)
    (internalSetNeg (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode Empty.elim φ))
  rw [internalSetNeg_quoteFormula]
  apply internalSetZFNamedConsequences_hf_quantifierFree hφ.neg c
  simpa using hEval

private theorem unary_instances {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsSetQuantifierFree φ) (c : V)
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
  have hNamed := internalSetZFNamedConsequences_hf_quantifierFree hφ C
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

/-- Truth of a fixed quantifier-free unary predicate at any decoded HF
presentation gives an actual native proof of its named application. -/
theorem internalSetZFProvable_hfNamedApply_quantifierFree
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsSetQuantifierFree φ) (c : V)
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

/-- Falsehood yields an actual native refutation of named application.
This uses signed instances, not a semantic-to-proof reflection principle
or a hypothesis asserting that the native syntax is externally standard. -/
theorem internalSetZFProvable_hfNamedApply_quantifierFree_neg
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsSetQuantifierFree φ) (c : V)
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
    have hSubNeg := internalSetSyntacticSubst_neg t
      (p := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (Empty.elim : Empty → V) φ)
      (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    rw [hSubNeg] at hNeg
    exact hNeg
  · exact quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl)

end LO.FirstOrder.SetTheory
