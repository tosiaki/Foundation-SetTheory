module

public import Foundation.FirstOrder.SetTheory.InternalSetRelationalInterpretation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable (I : NativeSetRelationAssignment L V)
local notation "qt" => quoteTerm setFuncCode (natCode (V := V))

/-- For relational languages it is enough to give the two actions on
variables. The correctness of the simultaneous action beneath any number
of quantifiers follows from substitution fusion on the native bodies. -/
theorem subst_value_of_actions {n l : ℕ} (R : SyntacticRew L n l) (p : SyntacticSemiformula L n)
    {b f : V} (hb : b ∈ internalSetTerms (ω : V) (l : V) ^ (n : V))
    (hf : f ∈ internalSetTerms (ω : V) (l : V) ^ (ω : V))
    (hB : ∀ i : Fin n, b ‘ (i.val : V) = qt (setVariableTerm (R (.bvar i))))
    (hF : ∀ x : ℕ, f ‘ (x : V) = qt (setVariableTerm (R (.fvar x)))) :
    internalSetSubst (ω : V) (l : V) b f (I.value p) = I.value (R ▹ p) := by
  let S : SyntacticRew ℒₛₑₜ n l := Rew.bind
    (fun i ↦ setVariableTerm (R (.bvar i))) (fun x ↦ setVariableTerm (R (.fvar x)))
  have hRS (t : SyntacticSemiterm L n) : setVariableTerm (R t) = S (setVariableTerm t) := by
    cases t with
    | bvar => rfl
    | fvar => rfl
    | func g => exact isEmptyElim g
  have hS : IsInternalSetRewQuotation (ω : V) ω (l : V) natCode natCode S b f :=
    ⟨ofNat_mem_ω,hb,hf,hB,hF⟩
  exact I.substAt_value p R S zero_mem_ω (by simp) hS.at_zero hRS

/-- The actual Tait interpretation, including the eigenvariable, free-name
shift and term instantiation laws; there are no obligations on a relation
assignment other than typing its native bodies. -/
noncomputable def proofInterpretation : NativeSetProofInterpretation L V where
  formula := I.value
  term := fun t ↦ qt (setVariableTerm t)
  open_formula := I.value_formula
  open_term := fun t ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm t)
  map_neg := I.value_neg
  map_verum := rfl
  map_and _ _ := rfl
  map_or _ _ := rfl
  map_all _ := rfl
  map_exs _ := rfl
  map_shift p := by
    symm
    apply I.subst_value_of_actions Rew.shift p (IsInternalAssignment.empty _).2
      internalSetFreeShiftMap_mem_function (fun i ↦ Fin.elim0 i)
    intro x
    exact internalSetFreeShiftMap_value (ofNat_mem_ω x)
  map_free p := by
    symm
    apply I.subst_value_of_actions Rew.free p
      (internalSetBoundSingletonMap_mem_function (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩))
      internalSetFreeShiftMap_mem_function
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      exact internalSetBoundSingletonMap_value _
    · intro x
      exact internalSetFreeShiftMap_value (ofNat_mem_ω x)
  map_subst p t := by
    symm
    apply I.subst_value_of_actions (Rew.subst ![t]) p
      (internalSetBoundSingletonMap_mem_function (IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm t)))
      internalSetFreeIdentityMap_mem_function
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      exact internalSetBoundSingletonMap_value _
    · intro x
      exact internalSetFreeIdentityMap_value (ofNat_mem_ω x)

/-- Uniform proof instantiation: the source proof is fixed but every
interpretation of its predicate symbols may have nonstandard logical depth. -/
theorem instantiate_proof [L.DecidableEq] {S : Theory L} {T : V} {σ : Sentence L}
    (hS : ∀ θ ∈ S, InternalSetTaitProvable T ({I.value (θ : SyntacticFormula L)} : V))
    (hσ : S ⊢ σ) : InternalSetTaitProvable T ({I.value (σ : SyntacticFormula L)} : V) :=
  I.proofInterpretation.replay_theorem hS hσ

end NativeSetRelationAssignment
end LO.FirstOrder.SetTheory
