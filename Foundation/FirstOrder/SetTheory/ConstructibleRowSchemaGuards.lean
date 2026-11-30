module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowRealizedTerms
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetNaturalFreeFormulaBounded
public import Foundation.FirstOrder.SetTheory.InternalSetHFWitnessedInstances

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- A local, named grammar certificate for a native schema body. Neither
the support nor the parse certificate has to occur in the context. -/
def schemaBodyCertificateMatrix (n : ℕ) : Semisentence ℒₛₑₜ 2 :=
  (boundedInternalSetNaturalFreeFormulaWitness n).subst ![#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_schemaBodyCertificateMatrix (n : ℕ) (e : Fin 2 → V) :
    V ⊧/e (schemaBodyCertificateMatrix n) ↔ V ⊧/![e 1,e 0] (boundedInternalSetNaturalFreeFormulaWitness n) := by
  rw [schemaBodyCertificateMatrix,Semiformula.eval_substs]
  apply Eq.to_iff
  apply congrArg (fun u ↦ Semiformula.Evalbm V u (boundedInternalSetNaturalFreeFormulaWitness n))
  exact Matrix.fun_eq_vec_two

private theorem schemaBodyCertificate_sound (n : ℕ) :
    𝗭𝗙 ⊢ ∀⁰* ((∃⁰ (schemaBodyCertificateMatrix n)) ➝ nativeSchemaBodyFormula n) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [models_iff,Semiformula.eval_allClosure,LogicalConnective.HomClass.map_imply,
    Semiformula.eval_ex,eval_schemaBodyCertificateMatrix]
  intro e h
  obtain ⟨W,hW⟩ := h
  exact ((nativeSchemaBodyFormula.defined n).iff e).mpr (boundedInternalSetNaturalFreeFormulaWitness_sound n hW)

/-- Supply the *native proof* that a named body is grammatical, as required
by the actual Separation and Replacement row clauses. Its bound arity is
fixed, but its formula depth and free-variable support may be nonstandard. -/
theorem rowSchemaBody_of_name (n : ℕ) {Γ c t : V} (ht : IsInternalSetTerm (ω : V) 0 t)
    (hp : IsInternalSetFormula (ω : V) (n : V) (internalSetHFDecode c)) (hn : RowHFNameIn Γ t c) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![t] (nativeSchemaBodyFormula n)) Γ) := by
  obtain ⟨W,hW,hpW⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWitness n hp
  have hΓ := hn.sequent.subset (show Γ ⊆ insert _ Γ by intro u hu; simp [hu])
  have cert : HFWitnessedInstance V (∃⁰ (schemaBodyCertificateMatrix n)) ![internalSetHFDecode c] :=
    .exs hW (.bounded ((boundedInternalSetNaturalFreeFormulaWitness_membershipBounded n).subst _)
      ((eval_schemaBodyCertificateMatrix n _).mpr hpW))
  let b : Fin 1 → V := ![t]
  have hb : ∀ i, b i ∈ internalSetTerms (ω : V) 0 :=
    Fin.cases (mem_internalSetTerms.mpr ht) (fun j ↦ Fin.elim0 j)
  have H := (quoteInternalAssignment_valid b hb).2
  have nz : (quoteInternalAssignment (internalSetTerms (ω : V) 0) b) ‘ (0 : V) = t :=
    quoteInternalAssignment_value b hb 0
  have hc := cert.nativeRule ![c] (Fin.cases rfl (fun j ↦ Fin.elim0 j)) H hΓ
    (Fin.cases ((nz.symm ▸ hn) : RowHFNameIn Γ ((quoteInternalAssignment _ b) ‘ (0 : V)) c) (fun j ↦ Fin.elim0 j))
  have h := nativeZFRule_replay _ (schemaBodyCertificate_sound n) hΓ H
  rw [nativeRuleInstance_imp] at h
  exact h.modusPonens_context hc

end LO.FirstOrder.SetTheory
