module

public import Foundation.FirstOrder.SetTheory.InternalSetNameRelations
public import Foundation.FirstOrder.SetTheory.InternalSetInsertNameUniqueness
public import Foundation.FirstOrder.SetTheory.InternalSetInsertMembership
public import Foundation.FirstOrder.SetTheory.InternalSetEmptyMembership

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_zero : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_one : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (1 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω 1⟩

private noncomputable def shiftTerm2 (t : V) : V :=
  internalSetTermFreeShift (internalSetTermFreeShift t)

private theorem shift_instance_twice {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSyntacticSubst t p)) =
      internalSetSyntacticSubst (shiftTerm2 t) p := by
  rw [internalSetSyntacticShift_subst_of_closed hp ht,
    internalSetSyntacticShift_subst_of_closed hp ht.termFreeShift]
  rfl

private theorem mem_shift_twice {p Γ : V} (hp : p ∈ Γ) :
    internalSetSyntacticShift (internalSetSyntacticShift p) ∈
      internalSetShiftSequent (internalSetShiftSequent Γ) :=
  mem_internalSetShiftSequent.mpr
    ⟨internalSetSyntacticShift p,mem_internalSetShiftSequent.mpr ⟨p,hp,rfl⟩,rfl⟩

private theorem shift_rel_twice (r s t : V) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetRel r s t)) =
      internalSetRel r (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_rel,internalSetSyntacticShift_rel]
  rfl

private theorem shift_nrel_twice (r s t : V) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetNRel r s t)) =
      internalSetNRel r (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_nrel,internalSetSyntacticShift_nrel]
  rfl

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

/-- One uniform proof construction handles both signed atomic outputs.
The callback sees genuine child instances after the two native witnesses
are opened; all old terms and all original side formulas shift twice. -/
private theorem insert_relation_context {T Γ a c b s t : V} (R : V → V → V)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hInsert : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t (internalSetInsertName c b)) Γ))
    (hR : IsInternalSetOpenFormula (R s t))
    (hShift : internalSetSyntacticShift (internalSetSyntacticShift (R s t)) =
      R (shiftTerm2 s) (shiftTerm2 t))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (shiftTerm2 s) a) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) c) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) →
      InternalSetTaitProvable T (insert (internalSetInsertGraph (shiftTerm2 t)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Δ) →
      InternalSetTaitProvable T (insert (R (shiftTerm2 s) (shiftTerm2 t)) Δ)) :
    InternalSetTaitProvable T (insert (R s t) Γ) := by
  let Δ : V := insert (R s t) Γ
  let K : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) c))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 t)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Δ))))
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro p hp; simp [hp])
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hR
  have hC := (hc.mono_free (empty_subset (ω : V))).syntacticSubst fresh_one
  have hB := (hb.mono_free (empty_subset (ω : V))).syntacticSubst fresh_zero
  have hI : IsInternalSetOpenFormula (internalSetInsertGraph (shiftTerm2 t)
      (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) :=
    internalSetInsertGraph_formula ht.termFreeShift.termFreeShift fresh_one fresh_zero
  have hK : IsInternalSetSequent K :=
    ((hΔ.shift.shift.insert hI.neg).insert hB.neg).insert hC.neg
  have hInsertForm := hInsert.sequent.2
    (internalSetSyntacticSubst t (internalSetInsertName c b)) (by simp)
  have hInsert' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t (internalSetInsertName c b)) Δ) :=
    hInsert.weaken (hΔ.insert hInsertForm) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hp))))
  apply hInsert'.insertName_elim hc hb ht hRefl
  change InternalSetTaitProvable T K
  have hCpos := identity_of_neg_mem (T := T) hK hC (by simp [K])
  have hBpos := identity_of_neg_mem (T := T) hK hB (by simp [K])
  have hIpos := identity_of_neg_mem (T := T) hK hI (by simp [K])
  have hAshift := hA.shift.shift
  rw [internalSetShiftSequent_insert,internalSetShiftSequent_insert,
    shift_instance_twice ha hs] at hAshift
  have hSub : Γ ⊆ Δ := by intro p hp; simp [Δ,hp]
  have hSub2 := internalSetShiftSequent_mono (internalSetShiftSequent_mono hSub)
  have hApos : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (shiftTerm2 s) a) K) :=
    hAshift.weaken (hK.insert
      ((ha.mono_free (empty_subset _)).syntacticSubst hs.termFreeShift.termFreeShift)) (by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · simp
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
            (mem_insert.mpr (.inr (hSub2 p hp)))))))))
  have hOut := hBuild K hK hApos hCpos hBpos hIpos
  have hOutMem : R (shiftTerm2 s) (shiftTerm2 t) ∈ K := by
    have hh := mem_shift_twice (Γ := Δ) (p := R s t) (by simp [Δ])
    rw [hShift] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  apply hOut.weaken hK
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact hOutMem
  · exact hp

/-- Equality with the inserted child yields membership in the insertion
name, by actual native atom and witness derivations. -/
theorem InternalSetNameRel.mem_insert_of_eq {T a c b : V}
    (hEq : InternalSetNameRel T (0 : V) a c)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameRel T (1 : V) a (internalSetInsertName c b) := by
  apply InternalSetNameRel.of_context_rule ha (hc.insertName hb) (by simp)
  intro s t Γ hs ht hA hInsert
  apply insert_relation_context (fun s t ↦ internalSetRel (1 : V) s t)
    ha hc hb hs ht hA hInsert
    (isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩)
    (shift_rel_twice 1 s t) hRefl
  intro Δ _hΔ hA2 hC _hB hI
  exact InternalSetTaitProvable.insert_mem_of_eq hSeed hs.termFreeShift.termFreeShift
    ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hEq.of_instances hs.termFreeShift.termFreeShift fresh_one hA2 hC)

/-- Existing membership in the second child is preserved by insertion. -/
theorem InternalSetNameRel.mem_insert_of_mem {T a c b : V}
    (hMem : InternalSetNameRel T (1 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameRel T (1 : V) a (internalSetInsertName c b) := by
  apply InternalSetNameRel.of_context_rule ha (hc.insertName hb) (by simp)
  intro s t Γ hs ht hA hInsert
  apply insert_relation_context (fun s t ↦ internalSetRel (1 : V) s t)
    ha hc hb hs ht hA hInsert
    (isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩)
    (shift_rel_twice 1 s t) hRefl
  intro Δ _hΔ hA2 _hC hB hI
  exact InternalSetTaitProvable.insert_mem_of_mem hSeed hs.termFreeShift.termFreeShift
    ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hMem.of_instances hs.termFreeShift.termFreeShift fresh_zero hA2 hB)

/-- Inequality with the inserted child and nonmembership in the second
child give nonmembership in the insertion name. -/
theorem InternalSetNameNRel.not_mem_insert {T a c b : V}
    (hNEq : InternalSetNameNRel T (0 : V) a c)
    (hNMem : InternalSetNameNRel T (1 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameNRel T (1 : V) a (internalSetInsertName c b) := by
  apply InternalSetNameNRel.of_context_rule ha (hc.insertName hb) (by simp)
  intro s t Γ hs ht hA hInsert
  apply insert_relation_context (fun s t ↦ internalSetNRel (1 : V) s t)
    ha hc hb hs ht hA hInsert
    (isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩)
    (shift_nrel_twice 1 s t) hRefl
  intro Δ _hΔ hA2 hC hB hI
  exact InternalSetTaitProvable.insert_not_mem hSeed hs.termFreeShift.termFreeShift
    ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hNEq.of_instances hs.termFreeShift.termFreeShift fresh_one hA2 hC)
    (hNMem.of_instances hs.termFreeShift.termFreeShift fresh_zero hA2 hB)

/-- Every grammatical native name is disjoint from the empty name in
the membership relation. No denotation or existence premise is needed. -/
theorem internalSetNameNRel_emptyName_right {T a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V)) :
    InternalSetNameNRel T (1 : V) a (internalSetEmptyName : V) := by
  apply InternalSetNameNRel.of_context_rule ha internalSetEmptyName_formula (by simp)
  intro s t Γ hs ht _hA hEmpty
  exact InternalSetTaitProvable.empty_not_mem_context hSeed hs ht hEmpty

/-- Concrete ZF equality-to-inserted-child membership rule. -/
theorem internalSetZFNameRel_mem_insert_of_eq {a c b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hEq : InternalSetNameRel (internalSetZFAxioms : V) (0 : V) a c) :
    InternalSetNameRel (internalSetZFAxioms : V) (1 : V) a (internalSetInsertName c b) :=
  hEq.mem_insert_of_eq ha hc hb internalSetZFProvable_insertMembershipSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

/-- Concrete ZF membership-preservation rule for insertion. -/
theorem internalSetZFNameRel_mem_insert_of_mem {a c b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hMem : InternalSetNameRel (internalSetZFAxioms : V) (1 : V) a b) :
    InternalSetNameRel (internalSetZFAxioms : V) (1 : V) a (internalSetInsertName c b) :=
  hMem.mem_insert_of_mem ha hc hb internalSetZFProvable_insertMembershipSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

/-- Concrete ZF nonmembership constructor rule. -/
theorem internalSetZFNameNRel_not_mem_insert {a c b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hNEq : InternalSetNameNRel (internalSetZFAxioms : V) (0 : V) a c)
    (hNMem : InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) a b) :
    InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) a (internalSetInsertName c b) :=
  hNEq.not_mem_insert hNMem ha hc hb internalSetZFProvable_insertMembershipSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

/-- Concrete native ZF nonmembership in the empty name. -/
theorem internalSetZFNameNRel_emptyName_right {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) :
    InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) a (internalSetEmptyName : V) :=
  internalSetNameNRel_emptyName_right ha internalSetZFProvable_emptyMembershipSentence

end LO.FirstOrder.SetTheory
