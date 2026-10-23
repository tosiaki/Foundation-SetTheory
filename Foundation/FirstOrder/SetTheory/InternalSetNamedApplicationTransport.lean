module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetHFNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetNameRelations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A directed native name implication at the same arbitrary native
witness. This is a family of actual signed derivations, not a claim
about semantic denotations, existence, or uniqueness of either name. -/
def InternalSetNameImp (T a b : V) : Prop :=
  ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t a))
        ({internalSetSyntacticSubst t b} : V))

instance InternalSetNameImp.definable : ℒₛₑₜ-relation₃[V] InternalSetNameImp := by
  unfold InternalSetNameImp
  definability

theorem InternalSetNameImp.mono {T U a b : V}
    (h : InternalSetNameImp T a b) (hTU : T ⊆ U) : InternalSetNameImp U a b := by
  intro t ht
  exact (h t ht).mono hTU

theorem InternalSetNameImp.refl {T a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) : InternalSetNameImp T a a := by
  intro t ht
  have hA := (ha.mono_free (empty_subset (ω : V))).syntacticSubst ht
  exact internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
    ((isInternalSetSequent_singleton_iff.mpr hA).insert hA.neg) (by simp) (by simp)

/-- Composition is an actual native cut at the middle name instance. -/
theorem InternalSetNameImp.trans {T a b c : V}
    (hAB : InternalSetNameImp T a b) (hBC : InternalSetNameImp T b c) :
    InternalSetNameImp T a c := by
  intro t ht
  have hABt := hAB t ht
  have hBCt := hBC t ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    ({internalSetSyntacticSubst t c} : V)
  have hAneg := hABt.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hB := hABt.sequent.2 (internalSetSyntacticSubst t b) (by simp)
  have hBneg := hBCt.sequent.2 (internalSetNeg (internalSetSyntacticSubst t b)) (by simp)
  have hC := hBCt.sequent.2 (internalSetSyntacticSubst t c) (by simp)
  have hΓ : IsInternalSetSequent Γ := (isInternalSetSequent_singleton_iff.mpr hC).insert hAneg
  have hPos := hABt.weaken (hΓ.insert hB) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp [Γ]
    · simp [mem_singleton_iff.mp hq])
  have hNeg := hBCt.weaken (hΓ.insert hBneg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [Γ,mem_singleton_iff.mp hq])
  exact hPos.cut hNeg hΓ hB

theorem InternalSetNameImp.context {T a b t Γ : V}
    (h : InternalSetNameImp T a b)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t a))
        (insert (internalSetSyntacticSubst t b) Γ)) := by
  have hSigned := h t ht
  have hAneg := hSigned.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hB := hSigned.sequent.2 (internalSetSyntacticSubst t b) (by simp)
  exact hSigned.weaken ((hΓ.insert hB).insert hAneg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [mem_singleton_iff.mp hq])

/-- Discharge the single signed guard with an actual name instance. -/
theorem InternalSetNameImp.of_instance {T a b t Γ : V}
    (h : InternalSetNameImp T a b)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hAf := hA.sequent.2 (internalSetSyntacticSubst t a) (by simp)
  have hBf := (h t ht).sequent.2 (internalSetSyntacticSubst t b) (by simp)
  have hA' := hA.weaken ((hΓ.insert hBf).insert hAf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hA'.cut (h.context ht hΓ) (hΓ.insert hBf) hAf

theorem InternalSetNameImp.of_context_rule {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hRule : ∀ t Γ, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetNameImp T a b := by
  intro t ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    ({internalSetSyntacticSubst t b} : V)
  have hA := (ha.mono_free (empty_subset _)).syntacticSubst ht
  have hB := (hb.mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := (isInternalSetSequent_singleton_iff.mpr hB).insert hA.neg
  have hApos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
      (hΓ.insert hA) (by simp) (by simp [Γ])
  exact (hRule t Γ ht hApos).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

/-- Open an actual singleton name-existence proof in an arbitrary open
native context. Its entirety is shifted, with no closed-context shortcut. -/
theorem InternalSetTaitProvable.exists_name_elim_context {T a Γ : V}
    (hExists : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hInput := hExists.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hExists.sequent)) (by simp)
  apply hInput.exs_elim (ha.mono_free (empty_subset _)) hΓ
  rw [internalSetSyntacticFree_eq_subst_of_closed ha]
  exact hCase

/-- A cross-name equality diagram and an actual target-name witness
give a directed same-witness name implication. Equality transports the
fresh target-name instance back to the shifted original witness. -/
theorem InternalSetNameImp.of_eq {T a b : V}
    (hEq : InternalSetNameRel T (0 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hExists : InternalSetTaitProvable T ({internalSetExs b} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetNameImp T a b := by
  apply InternalSetNameImp.of_context_rule ha hb
  intro t Γ ht hA
  let R : V := internalSetSyntacticSubst t b
  let Θ : V := insert R Γ
  let B : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) b
  let Δ : V := insert (internalSetNeg B) (internalSetShiftSequent Θ)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hR : IsInternalSetOpenFormula R := (hb.mono_free (empty_subset _)).syntacticSubst ht
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context hExists hb hΘ
  change InternalSetTaitProvable T Δ
  have hB : IsInternalSetOpenFormula B := (hb.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hB.neg
  have hBpos : InternalSetTaitProvable T (insert B Δ) :=
    internalSetTaitProvable_closed (p := B) (hΔ.insert hB) (by simp) (by simp [Δ])
  have hOldIncl : internalSetShiftSequent Γ ⊆ Δ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ,hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hAshift := hA.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed ha ht] at hAshift
  have hAf := (ha.mono_free (empty_subset _)).syntacticSubst ht.termFreeShift
  have hApos := hAshift.weaken (hΔ.insert hAf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (.inr (hOldIncl q hq)))
  have hEqPos := hEq.of_instances ht.termFreeShift fresh_term hApos hBpos
  have hEqRev := hEqPos.eq_symm_context hSymm
  have hSubst := internalSetTaitProvable_eq_substitution_imp hRefl hSymm hRel
    (hb.mono_free (empty_subset _)) fresh_term ht.termFreeShift
  have hSubstΔ := hSubst.weaken
    (hΔ.insert (isInternalSetSequent_singleton_iff.mp hSubst.sequent)) (by simp)
  have hOut := (hSubstΔ.modusPonens_context hEqRev).modusPonens_context hBpos
  have hPresent : internalSetSyntacticSubst (internalSetTermFreeShift t) b ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R,by simp [Θ],rfl⟩
    rw [internalSetSyntacticShift_subst_of_closed hb ht] at hh
    exact mem_insert.mpr (.inr hh)
  exact hOut.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

/-- Same-witness application transport uses genuine witness elimination,
the directed name proof at fresh zero, and genuine application introduction.
The entire old context is shifted; the target application is closed. -/
theorem InternalSetNameImp.apply_context {T a b p Γ : V}
    (h : InternalSetNameImp T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hApply : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply b p) Γ) := by
  let G : V := internalSetApply b p
  let Θ : V := insert G Γ
  let A : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) a
  let P : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) p
  let Δ : V := insert (internalSetNeg A)
    (insert (internalSetNeg P) (internalSetShiftSequent Θ))
  have hΓ : IsInternalSetSequent Γ := hApply.sequent.subset (by intro q hq; simp [hq])
  have hG : IsInternalSetSentence G := internalSetApply_sentence hb hp
  have hΘ : IsInternalSetSequent Θ := hΓ.insert (hG.mono_free (empty_subset _))
  have hAf : IsInternalSetOpenFormula A := (ha.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hPf : IsInternalSetOpenFormula P := (hp.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := (hΘ.shift.insert hPf.neg).insert hAf.neg
  have hApos : InternalSetTaitProvable T (insert A Δ) :=
    internalSetTaitProvable_closed (p := A) (hΔ.insert hAf) (by simp) (by simp [Δ])
  have hPpos : InternalSetTaitProvable T (insert P Δ) :=
    internalSetTaitProvable_closed (p := P) (hΔ.insert hPf) (by simp) (by simp [Δ])
  have hBpos := h.of_instance fresh_term hApos
  have hOut := InternalSetTaitProvable.apply_intro hb hp fresh_term hBpos hPpos hRefl hSymm hRel
  have hGΔ : G ∈ Δ := by
    simp [Δ,Θ,internalSetShiftSequent_insert,internalSetSyntacticShift_eq_self_of_sentence hG]
  have hCase : InternalSetTaitProvable T Δ := hOut.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hGΔ
    · exact hq)
  have hInput := hApply.weaken
    (hΘ.insert ((internalSetApply_sentence ha hp).mono_free (empty_subset _))) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Θ,hq])
  exact hInput.apply_elim ha hp hRefl hCase

/-- The signed implication between applications is itself an actual
native derivation. No application-existence premise is added. -/
theorem InternalSetNameImp.apply {T a b p : V}
    (h : InternalSetNameImp T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a p)) ({internalSetApply b p} : V)) := by
  have hA := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hΓ : IsInternalSetSequent ({internalSetNeg (internalSetApply a p)} : V) :=
    isInternalSetSequent_singleton_iff.mpr hA.neg
  have hId : InternalSetTaitProvable T
      (insert (internalSetApply a p) ({internalSetNeg (internalSetApply a p)} : V)) :=
    internalSetTaitProvable_closed (p := internalSetApply a p) (hΓ.insert hA) (by simp) (by simp)
  have hOut := h.apply_context ha hb hp hId hRefl hSymm hRel
  have hSwap : insert (internalSetApply b p) ({internalSetNeg (internalSetApply a p)} : V) =
      insert (internalSetNeg (internalSetApply a p)) ({internalSetApply b p} : V) := by
    ext q
    simp [or_comm]
  exact hSwap ▸ hOut

/-- Refutations transfer contravariantly by an actual native cut against
the signed application implication. Existence and uniqueness are unused. -/
theorem InternalSetNameImp.not_apply_context {T a b p Γ : V}
    (h : InternalSetNameImp T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hNotB : InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply b p)) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a p)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hNotB.sequent.subset (by intro q hq; simp [hq])
  have hA := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hB := (internalSetApply_sentence hb hp).mono_free (empty_subset (ω : V))
  let Δ : V := insert (internalSetNeg (internalSetApply a p)) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hA.neg
  have hPos := (h.apply ha hb hp hRefl hSymm hRel).weaken (hΔ.insert hB) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp [Δ]
    · simp [mem_singleton_iff.mp hq])
  have hNeg := hNotB.weaken (hΔ.insert hB.neg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [Δ,hq])
  exact hPos.cut hNeg hΔ hB

/-- Two directed same-witness bridges give a literal native conjunction
of the two application implications, without semantic extensionality. -/
theorem InternalSetNameImp.apply_equivalence {T a b p : V}
    (hAB : InternalSetNameImp T a b) (hBA : InternalSetNameImp T b a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetAnd
      (internalSetImp (internalSetApply a p) (internalSetApply b p))
      (internalSetImp (internalSetApply b p) (internalSetApply a p))} : V) :=
  ((hAB.apply ha hb hp hRefl hSymm hRel).imp_intro
    ((internalSetApply_sentence ha hp).mono_free (empty_subset _))).and_intro
    ((hBA.apply hb ha hp hRefl hSymm hRel).imp_intro
      ((internalSetApply_sentence hb hp).mono_free (empty_subset _)))

/-- Transfer a concrete HF-named application through a supplied actual
same-witness bridge to the code-name used by NamedApply. -/
theorem internalSetTaitProvable_namedApply_of_hfNamedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetHFName c) (internalSetCodeName q))
    (hApply : InternalSetTaitProvable T (insert (internalSetHFNamedApply ψ c) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNamedApply ψ q) Γ) :=
  hBridge.apply_context (internalSetHFName_formula c) (internalSetCodeName_formula q)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hApply hRefl hSymm hRel

theorem internalSetTaitProvable_hfNamedApply_of_namedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetCodeName q) (internalSetHFName c))
    (hApply : InternalSetTaitProvable T (insert (internalSetNamedApply ψ q) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetHFNamedApply ψ c) Γ) :=
  hBridge.apply_context (internalSetCodeName_formula q) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hApply hRefl hSymm hRel

/-- Negative transfer uses the opposite directed name bridge. -/
theorem internalSetTaitProvable_not_namedApply_of_not_hfNamedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetCodeName q) (internalSetHFName c))
    (hNot : InternalSetTaitProvable T (insert (internalSetNeg (internalSetHFNamedApply ψ c)) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetNamedApply ψ q)) Γ) :=
  hBridge.not_apply_context (internalSetCodeName_formula q) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hNot hRefl hSymm hRel

theorem internalSetTaitProvable_not_hfNamedApply_of_not_namedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetHFName c) (internalSetCodeName q))
    (hNot : InternalSetTaitProvable T (insert (internalSetNeg (internalSetNamedApply ψ q)) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetHFNamedApply ψ c)) Γ) :=
  hBridge.not_apply_context (internalSetHFName_formula c) (internalSetCodeName_formula q)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hNot hRefl hSymm hRel

end LO.FirstOrder.SetTheory
