module

public import Foundation.FirstOrder.SetTheory.InternalSetPredicateCalls
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicProofReplay
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionNegation
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- Changing the relation symbols does not change a variable term. -/
def setVariableTerm {L : Language} [L.Relational] {ξ : Type*} {n : ℕ} :
    Semiterm L ξ n → Semiterm ℒₛₑₜ ξ n
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .func f _ => isEmptyElim f

private theorem setVariableTerm_bShift {L : Language} [L.Relational] {ξ : Type*} {n : ℕ}
    (t : Semiterm L ξ n) : setVariableTerm (Rew.bShift t) = Rew.bShift (setVariableTerm t) := by
  cases t with
  | bvar => rfl
  | fvar => rfl
  | func f => exact isEmptyElim f

private theorem setVariableTerm_q {L : Language} [L.Relational] {ξ ζ : Type*} {n l : ℕ}
    (R : Rew L ξ n ζ l) (S : Rew ℒₛₑₜ ξ n ζ l)
    (h : ∀ t, setVariableTerm (R t) = S (setVariableTerm t))
    (t : Semiterm L ξ (n+1)) : setVariableTerm (R.q t) = S.q (setVariableTerm t) := by
  cases t with
  | bvar i =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · change setVariableTerm (R.q (.bvar j.succ)) = S.q (.bvar j.succ)
      rw [Rew.q_bvar_succ,Rew.q_bvar_succ,setVariableTerm_bShift,h]
      rfl
  | fvar i =>
    change setVariableTerm (R.q (.fvar i)) = S.q (.fvar i)
    rw [Rew.q_fvar,Rew.q_fvar,setVariableTerm_bShift,h]
    rfl
  | func f => exact isEmptyElim f

/-- Relations are given by native formulas with the indicated arguments
and no implicit free names. All parameters of a schematic proof must be
passed as arguments: an eigenvariable must never shift a hidden name. -/
structure NativeSetRelationAssignment (L : Language) (V : Type*) [SetStructure V]
    [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] where
  body : {r : ℕ} → L.Rel r → V
  typed : ∀ {r : ℕ} (a : L.Rel r), IsInternalSetFormula (∅ : V) (r : V) (body a)

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational]
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "qt" => quoteTerm setFuncCode (natCode (V := V))

noncomputable def value (I : NativeSetRelationAssignment L V) :
    {n : ℕ} → SyntacticSemiformula L n → V
  | n,.rel a v => internalSetPredicateCall (ω : V) (n : V) (I.body a) (fun i ↦ qt (setVariableTerm (v i)))
  | n,.nrel a v => internalSetNeg (internalSetPredicateCall (ω : V) (n : V) (I.body a) (fun i ↦ qt (setVariableTerm (v i))))
  | _,.verum => internalSetVerum
  | _,.falsum => internalSetFalsum
  | _,.and p q => internalSetAnd (I.value p) (I.value q)
  | _,.or p q => internalSetOr (I.value p) (I.value q)
  | _,.all p => internalSetAll (I.value p)
  | _,.exs p => internalSetExs (I.value p)

variable (I : NativeSetRelationAssignment L V)

theorem value_formula {n : ℕ} (p : SyntacticSemiformula L n) : IsInternalSetFormula (ω : V) (n : V) (I.value p) := by
  induction p with
  | @rel n r a v => exact (I.typed a).predicateCall (ofNat_mem_ω n) (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
  | @nrel n r a v => exact ((I.typed a).predicateCall (ofNat_mem_ω n) (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))).neg
  | verum => exact isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω _)
  | falsum => exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω _)
  | and p q hp hq => exact isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  | or p q hp hq => exact isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  | all p hp => exact isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω _,hp⟩
  | exs p hp => exact isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω _,hp⟩

theorem value_neg {n : ℕ} (p : SyntacticSemiformula L n) :
    I.value (∼p) = internalSetNeg (I.value p) := by
  induction p with
  | rel => rfl
  | nrel a v => exact (internalSetNeg_neg (I.value_formula (.rel a v))).symm
  | verum => exact internalSetNeg_verum.symm
  | falsum => exact internalSetNeg_falsum.symm
  | and p q hp hq => exact (congrArg₂ internalSetOr hp hq).trans (internalSetNeg_and _ _).symm
  | or p q hp hq => exact (congrArg₂ internalSetAnd hp hq).trans (internalSetNeg_or _ _).symm
  | all p hp => exact (congrArg internalSetExs hp).trans (internalSetNeg_all _).symm
  | exs p hp => exact (congrArg internalSetAll hp).trans (internalSetNeg_exs _).symm

/-- Simultaneous substitution commutes with interpreting predicates even
below quantifiers. The formula in a predicate slot is never decoded. -/
theorem substAt_value {n l : ℕ} (p : SyntacticSemiformula L n) (R : SyntacticRew L n l)
    (S : SyntacticRew ℒₛₑₜ n l) {m b f k : V} (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt ω m b f k ∈ (ω : V))
    (hR : IsInternalSetRewQuotation (ω : V) ω (internalSetSubstContextAt ω m b f k)
      natCode natCode S (internalSetSubstBoundAt ω m b f k) (internalSetSubstFreeAt ω m b f k))
    (hRS : ∀ t, setVariableTerm (R t) = S (setVariableTerm t)) :
    internalSetSubstAt (ω : V) m b f k (I.value p) = I.value (R ▹ p) := by
  induction p generalizing l k with
  | @rel n r a v =>
    apply internalSetSubstAt_predicateCall (I.typed a) (ofNat_mem_ω n) hk hm (ofNat_mem_ω l)
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (R (v i)))) hR.bound hR.free
    exact fun i ↦ (hR.term (setVariableTerm (v i))).trans (congrArg _ (hRS (v i))).symm
  | @nrel n r a v =>
    change internalSetSubstAt _ _ _ _ _ (internalSetNeg (I.value (.rel a v))) = internalSetNeg _
    rw [internalSetSubstAt_neg (I.value_formula (.rel a v)) hk]
    apply congrArg internalSetNeg
    apply internalSetSubstAt_predicateCall (I.typed a) (ofNat_mem_ω n) hk hm (ofNat_mem_ω l)
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (R (v i)))) hR.bound hR.free
    exact fun i ↦ (hR.term (setVariableTerm (v i))).trans (congrArg _ (hRS (v i))).symm
  | verum => exact internalSetSubstAt_verum hk
  | falsum => exact internalSetSubstAt_falsum hk
  | and p q hp hq => exact (internalSetSubstAt_and hk).trans (congrArg₂ internalSetAnd (hp R S hk hm hR hRS) (hq R S hk hm hR hRS))
  | or p q hp hq => exact (internalSetSubstAt_or hk).trans (congrArg₂ internalSetOr (hp R S hk hm hR hRS) (hq R S hk hm hR hRS))
  | all p ih =>
    apply (internalSetSubstAt_all hk).trans
    apply congrArg internalSetAll
    exact ih R.q S.q (ω_succ_closed hk)
      (by rw [internalSetSubstContextAt_succ _ _ _ _ hk]; exact ω_succ_closed hm)
      (hR.at_succ hk hm) (setVariableTerm_q R S hRS)
  | exs p ih =>
    apply (internalSetSubstAt_exs hk).trans
    apply congrArg internalSetExs
    exact ih R.q S.q (ω_succ_closed hk)
      (by rw [internalSetSubstContextAt_succ _ _ _ _ hk]; exact ω_succ_closed hm)
      (hR.at_succ hk hm) (setVariableTerm_q R S hRS)

end NativeSetRelationAssignment
end LO.FirstOrder.SetTheory
