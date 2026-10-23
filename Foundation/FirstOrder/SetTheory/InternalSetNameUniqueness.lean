module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitEqualitySubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Proof-theoretic uniqueness of a native unary name. Every valid native
zero-context pair of terms has an actual signed equality derivation.
There is no quotation, standardness, or semantic truth premise. -/
def InternalSetNameUnique (T a : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst s a))
          (insert (internalSetNeg (internalSetSyntacticSubst t a))
            ({internalSetRel (0 : V) s t} : V)))

instance InternalSetNameUnique.definable :
    ℒₛₑₜ-relation[V] InternalSetNameUnique := by
  unfold InternalSetNameUnique
  definability

/-- Uniqueness proofs survive extending the native axiom set. -/
theorem InternalSetNameUnique.mono {T U a : V}
    (h : InternalSetNameUnique T a) (hTU : T ⊆ U) : InternalSetNameUnique U a := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

/-- The signed uniqueness sequent can retain any grammatical native
side context. Its name need not be a quotation of an external formula. -/
theorem InternalSetNameUnique.context {T a s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          (insert (internalSetRel (0 : V) s t) Γ))) := by
  have hh := h s t hs ht
  have hS := hh.sequent.2 (internalSetNeg (internalSetSyntacticSubst s a)) (by simp)
  have hT := hh.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hE := hh.sequent.2 (internalSetRel (0 : V) s t) (by simp)
  exact hh.weaken (((hΓ.insert hE).insert hT).insert hS) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_insert.mpr (.inl (mem_singleton_iff.mp hp)))))))

/-- Two contextual instances of a unique name yield equality by two
actual native cuts. Formula grammar is obtained from the supplied
derivations, so no redundant syntactic assumption on the raw name is needed. -/
theorem InternalSetNameUnique.eq_of_instances {T a s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hS : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hT : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (0 : V) s t) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hS.sequent.subset (by intro p hp; simp [hp])
  have hSform := hS.sequent.2 (internalSetSyntacticSubst s a) (by simp)
  have hTform := hT.sequent.2 (internalSetSyntacticSubst t a) (by simp)
  have hEform : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (insert (internalSetRel (0 : V) s t) Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hEform).insert hTform.neg
  have hS' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Δ) :=
    hS.weaken (hΔ.insert hSform) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [Δ,hp])
  have hNegS : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a)) Δ) := h.context hs ht hΓ
  have hNegT : InternalSetTaitProvable T Δ := hS'.cut hNegS hΔ hSform
  have hT' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t a) (insert (internalSetRel (0 : V) s t) Γ)) :=
    hT.weaken ((hΓ.insert hEform).insert hTform) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [hp])
  exact hT'.cut hNegT (hΓ.insert hEform) hTform

/-- Uniqueness is inherited by any name whose instances provably imply
instances of the unique name. Only actual signed proof transport is used. -/
theorem InternalSetNameUnique.of_refinement {T a b : V}
    (h : InternalSetNameUnique T b)
    (hRefine : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetSyntacticSubst t b} : V))) :
    InternalSetNameUnique T a := by
  intro s t hs ht
  have hS := hRefine s hs
  have hT := hRefine t ht
  have hns := hS.sequent.2 (internalSetNeg (internalSetSyntacticSubst s a)) (by simp)
  have hnt := hT.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hbs := hS.sequent.2 (internalSetSyntacticSubst s b) (by simp)
  have hbt := hT.sequent.2 (internalSetSyntacticSubst t b) (by simp)
  have he : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s a))
    (insert (internalSetNeg (internalSetSyntacticSubst t a))
      ({internalSetRel (0 : V) s t} : V))
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr he).insert hnt).insert hns
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t b)) Γ
  have hΔ := hΓ.insert hbt.neg
  have hS' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s b) Δ) :=
    hS.weaken (hΔ.insert hbs) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp [Δ,Γ]
      · simp [mem_singleton_iff.mp hp])
  have hNegS : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s b)) Δ) := by
    exact (h s t hs ht).weaken ((hΔ.insert hbs.neg)) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      rcases mem_insert.mp hp with rfl | hp
      · simp [Δ]
      · simp [Δ,Γ,mem_singleton_iff.mp hp])
  have hNegT : InternalSetTaitProvable T Δ := hS'.cut hNegS hΔ hbs
  have hT' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) :=
    hT.weaken (hΓ.insert hbt) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp [Γ]
      · simp [mem_singleton_iff.mp hp])
  exact hT'.cut hNegT hΓ hbt

/-- Two instances of a unique name can be substituted into any native
unary formula with an actual signed congruence derivation in the same
context. The transported formula can be internally nonstandard. -/
theorem InternalSetNameUnique.subst_congr_context {T a p s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hS : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hT : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s p))
        (insert (internalSetSyntacticSubst t p) Γ)) := by
  have hEq := h.eq_of_instances hs ht hS hT
  have hΓ : IsInternalSetSequent Γ := hEq.sequent.subset (by intro q hq; simp [hq])
  have hCongr := internalSetTaitProvable_eq_substitution_imp hRefl hSymm hRel hp hs ht
  have hCongr' := hCongr.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hCongr.sequent)) (by simp)
  exact (hCongr'.modusPonens_context hEq).imp_expand_context (hp.syntacticSubst hs)

/-- Positive instance transport is a second contextual modus ponens,
not a semantic replacement of equal values. -/
theorem InternalSetNameUnique.subst_apply_context {T a p s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hS : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hT : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hP.sequent.subset (by intro q hq; simp [hq])
  have hsForm := hp.syntacticSubst hs
  have htForm := hp.syntacticSubst ht
  have hSigned := h.subst_congr_context hp hs ht hS hT hRefl hSymm hRel
  have hP' := hP.weaken ((hΓ.insert htForm).insert hsForm) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hP'.cut hSigned (hΓ.insert htForm) hsForm

end LO.FirstOrder.SetTheory
