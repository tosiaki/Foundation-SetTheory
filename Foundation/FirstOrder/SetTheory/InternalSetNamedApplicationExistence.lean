module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameExistence
public import Foundation.FirstOrder.SetTheory.InternalSetHFNamedApplication

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- One fixed external predicate, used below only through the equality
reflexivity axiom. This is not a bounded truth-to-provability principle. -/
def setReflexiveUnary : Semisentence ℒₛₑₜ 1 := “x. x = x”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual native existence of a name and an actual universally quantified
native proof of a predicate yield its named application. The fresh witness
is introduced by proof rules, not by selecting or quoting a denoted set. -/
theorem InternalSetTaitProvable.apply_of_exists_all {T a p : V}
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hP : InternalSetTaitProvable T ({internalSetAll p} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetApply a p} : V) := by
  let G : V := internalSetApply a p
  let t : V := internalSetFvar (0 : V)
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t a)) ({G} : V)
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hG' := hG.mono_free (empty_subset (ω : V))
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hp' := hp.mono_free (empty_subset (ω : V))
  have hAt := ha'.syntacticSubst ht
  have hPt := hp'.syntacticSubst ht
  have hΔ : IsInternalSetSequent Δ :=
    (isInternalSetSequent_singleton_iff.mpr hG').insert hAt.neg
  have hApos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
      (hΔ.insert hAt) (by simp) (by simp [Δ])
  have hPpos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Δ) :=
    (hP.all_elim hp' ht).weaken (hΔ.insert hPt) (by simp)
  have hCase : InternalSetTaitProvable T Δ :=
    (InternalSetTaitProvable.apply_intro ha hp ht hApos hPpos hRefl hSymm hRel).weaken
      hΔ (by simp [Δ,G])
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro q hq; exact (mem_singleton_iff.mp hq) ▸ hG)]
  exact hCase

/-- A concrete first named-application proof for every raw HF presentation.
The predicate is the fixed reflexivity formula and the proof uses its
actual native equality axiom. Nothing is inferred from semantic evaluation. -/
theorem internalSetZFProvable_hfNamedApply_refl (c : V) :
    InternalSetZFProvable (internalSetHFNamedApply setReflexiveUnary c) := by
  have hRefl := quoteSetSentence_mem_internalSetZFAxioms (V := V)
    (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl)
  have hAll : InternalSetTaitProvable (internalSetZFAxioms : V)
      ({internalSetAll (SetSyntaxQuotation.quoteSetSemisentence setReflexiveUnary)} : V) :=
    internalSetTaitProvable_axiom
      (isInternalSetSequent_singleton_iff.mpr
        (isInternalSetFormula_quoteSetSemisentence (ω : V) (Theory.Eq.refl ℒₛₑₜ)))
      (by exact mem_singleton_iff.mpr rfl) hRefl
  exact (internalSetZFProvable_hfName_exists c).apply_of_exists_all hAll
    (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) setReflexiveUnary)
    hRefl
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Theory monotonicity, not an ambient choice assumption. -/
theorem internalSetZFCProvable_hfNamedApply_refl (c : V) :
    InternalSetZFCProvable (internalSetHFNamedApply setReflexiveUnary c) :=
  (internalSetZFProvable_hfNamedApply_refl c).to_zfc

/-- The inaccessible extension inherits the same actual native proof. -/
theorem internalSetZFIProvable_hfNamedApply_refl (c : V) :
    InternalSetZFIProvable (internalSetHFNamedApply setReflexiveUnary c) :=
  (internalSetZFProvable_hfNamedApply_refl c).to_zfi

/-- No inaccessible cardinal or choice is assumed in the ambient model. -/
theorem internalSetZFCIProvable_hfNamedApply_refl (c : V) :
    InternalSetZFCIProvable (internalSetHFNamedApply setReflexiveUnary c) :=
  (internalSetZFProvable_hfNamedApply_refl c).to_zfi.to_zfci

end LO.FirstOrder.SetTheory
