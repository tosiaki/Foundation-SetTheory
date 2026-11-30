module

public import Foundation.FirstOrder.SetTheory.ConstructibleTaggedSchemaDisquotation
public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaMatrices
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedPrefixEnvironment
public import Foundation.FirstOrder.SetTheory.InternalSetSchemaFreeSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)
local notation "sm" => internalSetFreeShiftTuple
local notation "sf" => internalSetTermFreeShift
local notation "S" => internalSetSyntacticShift
local notation "z" => internalSetFvar (0 : V)

theorem InternalSetSignedEquivalenceIn.positive_mp {T Γ P Q : V}
    (h : InternalSetSignedEquivalenceIn T Γ P Q) (left : InternalSetTaitProvable T (insert P Γ)) :
    InternalSetTaitProvable T (insert Q Γ) := by
  have hΔ : IsInternalSetSequent (insert Q Γ) := h.forward.sequent.subset (fun _ h ↦ mem_insert.mpr (.inr h))
  have hp := left.sequent.2 P (by simp)
  exact (left.weaken (hΔ.insert hp) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))).cut h.forward hΔ hp

namespace RankTaggedSchema

/-- The actual native schema matrix before its prefix of universal closures. -/
noncomputable def nativeMatrix (replacement : Bool) (q : V) : V :=
  if replacement then internalSetReplacementMatrix q else internalSetSeparationMatrix q

private theorem env_shift_hf {Θ ε : V} (hΘ : IsInternalSetSequent Θ) (he : Term ε) (c : V)
    (h : Proves (insert (nativeRuleAt ![ε] nativeSchemaEnvironmentFormula) Θ)) :
    Proves (insert (nativeRuleAt ![sf ε] nativeSchemaEnvironmentFormula) (rowHFGuard c Θ)) := by
  have hh := h.shift
  rw [internalSetShiftSequent_insert,nativeRuleAt_shift _ _ (by simpa using he),
    show (fun i ↦ sf ((![ε] : Fin 1 → V) i)) = ![sf ε] from Matrix.fun_eq_vec_one] at hh
  exact hh.weaken ((rowHFGuard_sequent c hΘ).insert (hh.sequent.2 _ (by simp))) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))

private theorem shift_action {D p f : V} (hp : IsInternalSetFormula D 0 p)
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) :
    S (nativeOpenAction f p) = nativeOpenAction (sm f) p := by
  have hem := (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  have e : sm (∅ : V) = ∅ := nativeFunction_eq_of_values (internalSetFreeShiftTuple_mem_function hem) hem
    (fun _ hi ↦ (not_mem_empty hi).elim)
  exact (internalSetSyntacticShift_subst_on hp hem hf).trans (by rw [e])

/-- The only remaining input here is a congruence for the fixed outer
schema pattern. The native body, its rank name, and the environment for
its (possibly nonstandard finite) support are all constructed and
discharged, not left as assumptions on the original guarded context. -/
theorem guarded_matrix_of_comparison (repl : Bool) {q k : V}
    (hq : IsInternalSetFormula (ω : V) (arity repl : V) q)
    (hk : IsInternalSetLeastFreeBound 0 (nativeMatrix repl q) k)
    (compare : ∀ {a Γ ε A p c f : V} (ha : a ∈ (ω : V)), rank q ∈ a →
      IsInternalSetFormula k (arity repl : V) q → Term A → Term p →
      RowFreeReadbacks k Γ f ε → internalSetHFDecode c = q → RowHFNameIn Γ p c →
      EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
        (quoteNativeTuple ![ε,A,p]) (matrix repl))
        (nativeOpenAction f (internalSetRelativize G (nativeMatrix repl q)))) :
    Proves (insert (internalSetRelativize G (nativeMatrix repl q)) (internalSetGuardPrefix G k)) := by
  have hK := IsOrdinal.ω.transitive _ hk.1
  have hp : IsInternalSetFormula k (arity repl : V) q := by
    cases repl
    · exact hk.separation_parameter hq
    · exact hk.replacement_parameter hq
  let Φ := internalSetRelativize G (nativeMatrix repl q)
  have hΦ : IsInternalSetFormula k 0 Φ :=
    hk.2.1.relativize (isInternalSetFormula_quoteSetSemisentence k isConstructibleFormula)
  apply GuardedPrefix.prove_from_total hk.1 (hΦ.mono_free hK)
  intro Θ τ ε ctx hReal env
  have hΘ := ctx.2.1
  have free : RowFreeReadbacks k Θ (τ ↾ k) ε :=
    ⟨hReal.2.2.1,hReal.2.2.2.1,fun i hi ↦ ⟨hK _ hi,hReal.2.2.2.2 i hi⟩⟩
  have hε := free.2.1
  have Henv := (GuardedPrefix.slotProof_iff _ hε).mp env
  have hf := free.1
  have hem := (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  have eqAct : nativeOpenAction τ Φ = nativeOpenAction (τ ↾ k) Φ := by
    apply internalSetSubst_eq_of_agree hΦ zero_mem_ω zero_mem_ω hem hem ctx.2.2.1 hf hK (subset_refl _) (fun _ _ ↦ rfl)
    intro i hi
    obtain ⟨y,_,hiy⟩ := exists_of_mem_function ctx.2.2.1 i (hK i hi)
    exact (value_eq_of_kpair_mem ctx.2.2.1 hiy).trans
      (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mpr ⟨hiy,hi⟩)).symm
  change Proves (insert (nativeOpenAction τ Φ) Θ)
  rw [eqAct]
  have hact := hΦ.subst zero_mem_ω hem hf
  obtain ⟨c,_,hc⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hq.mem_cumulativeHierarchy_omega
  let a := succ (rank q)
  have ha : a ∈ (ω : V) := hq.constructibleTruthRow_certificates.1
  have hr : rank q ∈ a := mem_succ_self _
  obtain ⟨ca,_,hca⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega (mem_cumulativeHierarchy_omega_of_mem_omega ha)
  let Θ' := rowHFGuard c Θ
  let Δ := rowHFGuard ca Θ'
  have hΘ' := rowHFGuard_sequent c hΘ
  have hΔ := rowHFGuard_sequent ca hΘ'
  have hz : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have name : RowHFNameIn Δ (sf z) c := (rowHFGuard_name c hΘ).shiftGuard hz ca
  have marker : RowHFNameIn Δ z ca := rowHFGuard_name ca hΘ'
  have free' := free.shift_weaken hΘ' (fun _ h ↦ mem_insert.mpr (.inr h))
  have free'' := free'.shift_weaken hΔ (fun _ h ↦ mem_insert.mpr (.inr h))
  have env'' := env_shift_hf hΘ' hε.termFreeShift ca (env_shift_hf hΘ hε c Henv)
  apply rowHFGuard_eliminate c hΘ hact
  apply rowHFGuard_eliminate ca hΘ' hact.syntacticShift
  rw [shift_action hΦ hf,shift_action hΦ free'.1]
  apply (compare ha hr hp hz hz.termFreeShift free'' hc name).positive_mp
  apply matrix_proof repl ha hca (hc ▸ hq) (hc ▸ hr) free''.2.1 hz hz.termFreeShift marker name env''

end RankTaggedSchema
end LO.FirstOrder.SetTheory
