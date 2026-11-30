module

public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignmentPrepend

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable abbrev nativeOpenAction (σ p : V) : V := internalSetSubst (ω : V) 0 ∅ σ p
noncomputable abbrev nativeOpenTermAction (σ t : V) : V := internalSetTermSubst ∅ σ t
noncomputable abbrev nativeOpenTupleAction (σ b : V) : V := internalSetTermSubstMap ∅ σ b

/-- Γ and Δ prove exactly the same open formulas after transporting free
variables along σ. The assertion quantifies over native formula codes. -/
def IsConservativeEigenContext (Γ Δ σ : V) : Prop :=
  IsInternalSetSequent Γ ∧ IsInternalSetSequent Δ ∧ σ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) ∧
    ∀ p : V, IsInternalSetOpenFormula p →
      (InternalSetTaitProvable (internalSetZFAxioms : V) (insert p Γ) ↔
       InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeOpenAction σ p) Δ))

instance IsConservativeEigenContext.definable : ℒₛₑₜ-relation₃[V] IsConservativeEigenContext := by
  unfold IsConservativeEigenContext
  apply Language.Definable.and
  · exact Language.DefinablePred.comp (P := IsInternalSetSequent) (.projection 0)
  apply Language.Definable.and
  · exact Language.DefinablePred.comp (P := IsInternalSetSequent) (.projection 1)
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · exact Language.DefinableRel₃.comp (P := IsInternalSetFormula) (.const (ω : V)) (.const 0) (.projection 0)
  apply Language.Definable.biconditional
  · exact Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
      (Language.DefinableFunction₂.comp (F := insert) (.projection 0) (.projection 1))
  · exact Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
      (Language.DefinableFunction₂.comp (F := insert) (Language.DefinableFunction₅.comp (F := internalSetSubst)
        (.const (ω : V)) (.const 0) (.const ∅) (.projection 3) (.projection 0)) (.projection 2))

namespace IsConservativeEigenContext
variable {Γ Δ σ p : V}

theorem refl (hΓ : IsInternalSetSequent Γ) : IsConservativeEigenContext Γ Γ internalSetFreeIdentityMap := by
  refine ⟨hΓ,hΓ,internalSetFreeIdentityMap_mem_function,?_⟩
  intro p hp
  change _ ↔ InternalSetTaitProvable _ (insert (internalSetSubst _ _ _ _ p) Γ)
  rw [internalSetSubst_eq_self hp (D := (ω : V)) ⟨zero_mem_ω,(IsInternalAssignment.empty _).2,
    internalSetFreeIdentityMap_mem_function,subset_refl _,fun _ h ↦ (not_mem_empty h).elim,
    fun _ h ↦ internalSetFreeIdentityMap_value h⟩]

theorem open_typed (h : IsConservativeEigenContext Γ Δ σ) (hp : IsInternalSetOpenFormula p) : IsInternalSetOpenFormula (nativeOpenAction σ p) :=
  hp.subst zero_mem_ω (IsInternalAssignment.empty _).2 h.2.2.1

theorem term_typed (h : IsConservativeEigenContext Γ Δ σ) {t : V} (ht : IsInternalSetTerm (ω : V) 0 t) :
    IsInternalSetTerm (ω : V) 0 (nativeOpenTermAction σ t) :=
  ht.subst (IsInternalAssignment.empty _).2 h.2.2.1

theorem tuple_typed (h : IsConservativeEigenContext Γ Δ σ) {n b : V} (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    nativeOpenTupleAction σ b ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
  internalSetTermSubstMap_mem_function hb (IsInternalAssignment.empty _).2 h.2.2.1

theorem tuple_value {n b i : V} (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    (nativeOpenTupleAction σ b) ‘ i = nativeOpenTermAction σ (b ‘ i) :=
  internalSetTermSubstMap_value ((domain_eq_of_mem_function hb).symm ▸ hi)

theorem shift_action (h : IsConservativeEigenContext Γ Δ σ) (hp : IsInternalSetOpenFormula p) :
    internalSetSyntacticShift (nativeOpenAction σ p) = nativeOpenAction (internalSetFreeShiftTuple σ) p := by
  apply internalSetSubst_comp hp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V)) (Y := (ω : V))
  exact ⟨zero_mem_ω,zero_mem_ω,zero_mem_ω,(IsInternalAssignment.empty _).2,h.2.2.1,(IsInternalAssignment.empty _).2,
    internalSetFreeShiftMap_mem_function,(IsInternalAssignment.empty _).2,internalSetFreeShiftTuple_mem_function h.2.2.1,
    subset_refl _,subset_refl _,subset_refl _,fun _ hx ↦ (not_mem_empty hx).elim,fun i hi ↦ (internalSetFreeShiftTuple_value h.2.2.1 hi).symm⟩

theorem shift_term (h : IsConservativeEigenContext Γ Δ σ) {t : V} (ht : IsInternalSetTerm (ω : V) 0 t) :
    internalSetTermFreeShift (nativeOpenTermAction σ t) = nativeOpenTermAction (internalSetFreeShiftTuple σ) t :=
  internalSetTermSubst_comp ht (fun _ hx ↦ (not_mem_empty hx).elim) (fun _ hi ↦ (internalSetFreeShiftTuple_value h.2.2.1 hi).symm)

theorem action_closed_instance (h : IsConservativeEigenContext Γ Δ σ) {m b p : V}
    (hp : IsInternalSetFormula (∅ : V) m p) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ m) :
    nativeOpenAction σ (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) =
      internalSetSubst (ω : V) 0 (nativeOpenTupleAction σ b) internalSetFreeIdentityMap p := by
  apply internalSetSubst_comp hp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V)) (Y := (ω : V))
  exact ⟨zero_mem_ω,zero_mem_ω,zero_mem_ω,hb,internalSetFreeIdentityMap_mem_function,(IsInternalAssignment.empty _).2,h.2.2.1,
    h.tuple_typed hb,internalSetFreeIdentityMap_mem_function,empty_subset _,subset_refl _,empty_subset _,
    fun i hi ↦ (tuple_value hb hi).symm,fun _ hx ↦ (not_mem_empty hx).elim⟩

theorem action_unary (h : IsConservativeEigenContext Γ Δ σ) {t G : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (ht : IsInternalSetTerm (ω : V) 0 t) :
    nativeOpenAction σ (internalSetSyntacticSubst t G) = internalSetSyntacticSubst (nativeOpenTermAction σ t) G := by
  apply internalSetSubst_comp hG (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V)) (Y := (ω : V))
  refine ⟨zero_mem_ω,zero_mem_ω,zero_mem_ω,internalSetBoundSingletonMap_mem_function ht,internalSetFreeIdentityMap_mem_function,
    (IsInternalAssignment.empty _).2,h.2.2.1,internalSetBoundSingletonMap_mem_function (h.term_typed ht),internalSetFreeIdentityMap_mem_function,
    empty_subset _,subset_refl _,empty_subset _,?_,fun _ hx ↦ (not_mem_empty hx).elim⟩
  intro i hi
  obtain rfl : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
  rw [internalSetBoundSingletonMap_value,internalSetBoundSingletonMap_value]

/-- Introducing a witness for a proved existential is conservative on *all*
old formulas after free-name transport. This property can itself be iterated
by induction over a nonstandard finite tuple. -/
theorem open_exists (h : IsConservativeEigenContext Γ Δ σ) {m : ℕ} (w : Fin m → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i)) (φ : Semisentence ℒₛₑₜ (m+1))
    (hEx : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w (∃⁰ φ)) Δ)) :
    let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
    let g := nativeRuleAt y φ
    let Δ' := insert (internalSetNeg g) (internalSetShiftSequent Δ)
    IsConservativeEigenContext Γ Δ' (internalSetFreeShiftTuple σ) ∧
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ') := by
  let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
  let g := nativeRuleAt y φ
  let Δ' := insert (internalSetNeg g) (internalSetShiftSequent Δ)
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) := Fin.cases
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) (fun i ↦ (hw i).termFreeShift)
  have hg : IsInternalSetOpenFormula g := (isInternalSetFormula_quoteSetSemisentence (ω : V) φ).subst zero_mem_ω
    (quoteInternalAssignment_valid y (fun i ↦ mem_internalSetTerms.mpr (hy i))).2 internalSetFreeIdentityMap_mem_function
  have hΔ : IsInternalSetSequent Δ' := h.2.1.shift.insert hg.neg
  refine ⟨⟨h.1,hΔ,internalSetFreeShiftTuple_mem_function h.2.2.1,?_⟩,internalSetTaitProvable_closed
    (p := g) (hΔ.insert hg) (mem_insert.mpr (.inl rfl)) (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))⟩
  intro p hp
  rw [← h.shift_action hp, h.2.2.2 p hp]
  constructor
  · intro H
    have Hs := H.shift
    rw [internalSetShiftSequent_insert] at Hs
    exact Hs.weaken (hΔ.insert (Hs.sequent.2 _ (by simp))) (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert.mpr (.inl rfl)
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  · intro H
    exact RealizedAssignment.elim_exists_at w hw φ h.2.1 (h.open_typed hp) hEx (by dsimp only []; intro _; exact H)

end IsConservativeEigenContext
end LO.FirstOrder.SetTheory
