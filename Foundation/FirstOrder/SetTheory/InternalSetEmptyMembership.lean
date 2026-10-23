module

public import Foundation.FirstOrder.SetTheory.InternalSetNameExistenceSeeds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitPatternInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed direct empty-set membership theorem. The empty predicate is
literal, so the equality/membership atoms carry no extra graph wrappers. -/
def setEmptyMembershipSentence : Sentence ℒₛₑₜ :=
  “∀ x y, (∀ w, w ∉ y) → x ∉ y”

theorem zf_provable_emptyMembershipSentence : 𝗭𝗙 ⊢ setEmptyMembershipSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setEmptyMembershipSentence
  intro M _ _ _
  simp [setEmptyMembershipSentence,models_iff]
  intro _ _ hy
  exact hy _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An actual native derivation of this one fixed external theorem. -/
theorem internalSetZFProvable_emptyMembershipSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence) :=
  internalSetZFProvable_of_provable zf_provable_emptyMembershipSentence

/-- Fixed-pattern native instantiation at arbitrary native term indices;
the supplied terms need not be externally quoted syntax. -/
theorem internalSetTaitProvable_empty_not_mem_instance {T w y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    InternalSetTaitProvable T ({internalSetImp
      (internalSetSyntacticSubst y internalSetEmptyName)
      (internalSetNRel (1 : V) w y)} : V) := by
  obtain ⟨i,hi,rfl⟩ := hw.exists_fvar_of_zero
  obtain ⟨j,hj,rfl⟩ := hy.exists_fvar_of_zero
  let c : Fin 2 → V := ![i,j]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c,Fin.forall_fin_succ,hi,hj]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 := “y x. (∀ w, w ∉ y) → x ∉ y”
  let ψ : Semiformula ℒₛₑₜ (Fin 2) 1 := “y. ∀ w, w ∉ y”
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) =
      internalSetImp
        (internalSetSyntacticSubst (internalSetFvar j) (internalSetEmptyName : V))
        (internalSetNRel (1 : V) (internalSetFvar i) (internalSetFvar j)) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((ψ/[(&1 : Semiterm ℒₛₑₜ (Fin 2) 0)]) ➝
        (“&0 ∉ &1” : Semiformula ℒₛₑₜ (Fin 2) 0)) = _
    rw [← internalSetImp_quoteFormula,
      ← internalSetSyntacticSubst_quoteFormulaWithCode c hc
        (&1 : Semiterm ℒₛₑₜ (Fin 2) 0) ψ]
    rfl
  exact hCode ▸ hInst

/-- An actual contextual empty-name instance gives nonmembership by
native modus ponens, not by evaluating a name in a semantic carrier. -/
theorem InternalSetTaitProvable.empty_not_mem_context {T Γ w y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hEmpty : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst y internalSetEmptyName) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel (1 : V) w y) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hEmpty.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_empty_not_mem_instance hSeed hw hy
  have hInst' := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)
  exact hInst'.modusPonens_context hEmpty

end LO.FirstOrder.SetTheory
