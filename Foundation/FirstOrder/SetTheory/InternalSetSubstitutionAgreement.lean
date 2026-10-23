module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionAgreementLift
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Two typed substitution actions agree only on the source variables
being tested. Their free-map domains, target name sets and target bound
contexts may differ. This is a semantic predicate, not a bounded matrix. -/
def InternalSetSubstMapsAgreeOn
    (X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V) : Prop :=
  m₁ ∈ (ω : V) ∧ m₂ ∈ (ω : V) ∧
    b₁ ∈ internalSetTerms Y₁ m₁ ^ n ∧ b₂ ∈ internalSetTerms Y₂ m₂ ^ n ∧
    f₁ ∈ internalSetTerms Y₁ m₁ ^ D₁ ∧ f₂ ∈ internalSetTerms Y₂ m₂ ^ D₂ ∧
    X ⊆ D₁ ∧ X ⊆ D₂ ∧
    (∀ i ∈ n, b₁ ‘ i = b₂ ‘ i) ∧ ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x

theorem InternalSetSubstMapsAgreeOn.q
    {X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V}
    (h : InternalSetSubstMapsAgreeOn X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂)
    (hn : n ∈ (ω : V)) :
    InternalSetSubstMapsAgreeOn X (succ n)
      Y₁ (succ m₁) (internalSetBoundLift Y₁ m₁ b₁) (internalSetShiftMap Y₁ m₁ f₁) D₁
      Y₂ (succ m₂) (internalSetBoundLift Y₂ m₂ b₂) (internalSetShiftMap Y₂ m₂ f₂) D₂ := by
  obtain ⟨hm₁,hm₂,hb₁,hb₂,hf₁,hf₂,hX₁,hX₂,hb,hf⟩ := h
  obtain ⟨hb₁',hb₂',hb'⟩ := internalSetBoundLift_agree_on hn hm₁ hm₂ hb₁ hb₂ hb
  obtain ⟨hf₁',hf₂',hf'⟩ := internalSetShiftMap_agree_on hf₁ hf₂ hX₁ hX₂ hf
  exact ⟨ω_succ_closed hm₁,ω_succ_closed hm₂,hb₁',hb₂',hf₁',hf₂',hX₁,hX₂,hb',hf'⟩

theorem InternalSetSubstMapsAgreeOn.term
    {X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ t : V}
    (h : InternalSetSubstMapsAgreeOn X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂)
    (ht : IsInternalSetTerm X n t) :
    internalSetTermSubst b₁ f₁ t = internalSetTermSubst b₂ f₂ t := by
  exact internalSetTermSubst_eq_of_agree ht h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2

private instance contextAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance boundAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstBoundAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance freeAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstFreeAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private def mapsAgreeAt
    (X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ n k l : V) : Prop :=
  InternalSetSubstMapsAgreeOn X n
    Y₁ (internalSetSubstContextAt Y₁ m₁ b₁ f₁ k)
      (internalSetSubstBoundAt Y₁ m₁ b₁ f₁ k) (internalSetSubstFreeAt Y₁ m₁ b₁ f₁ k) D₁
    Y₂ (internalSetSubstContextAt Y₂ m₂ b₂ f₂ l)
      (internalSetSubstBoundAt Y₂ m₂ b₂ f₂ l) (internalSetSubstFreeAt Y₂ m₂ b₂ f₂ l) D₂

private instance mapsAgreeAt_parameter_definable
    (X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V) :
    ℒₛₑₜ-relation₃[V] (mapsAgreeAt X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂) := by
  unfold mapsAgreeAt InternalSetSubstMapsAgreeOn
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  · definability

variable [V ⊧ₘ* 𝗭𝗙]

/-- Native formula induction propagates current action agreement through
all binders, at independently chosen native natural depths. No external
quotation, enumeration, standardness or HF assumption is involved. -/
theorem internalSetSubstAt_eq_of_agree
    {X n p Y₁ m₁ b₁ f₁ Y₂ m₂ b₂ f₂ k l D₁ D₂ : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V)) (hl : l ∈ (ω : V))
    (hAgree : InternalSetSubstMapsAgreeOn X n
      Y₁ (internalSetSubstContextAt Y₁ m₁ b₁ f₁ k)
        (internalSetSubstBoundAt Y₁ m₁ b₁ f₁ k) (internalSetSubstFreeAt Y₁ m₁ b₁ f₁ k) D₁
      Y₂ (internalSetSubstContextAt Y₂ m₂ b₂ f₂ l)
        (internalSetSubstBoundAt Y₂ m₂ b₂ f₂ l) (internalSetSubstFreeAt Y₂ m₂ b₂ f₂ l) D₂) :
    internalSetSubstAt Y₁ m₁ b₁ f₁ k p = internalSetSubstAt Y₂ m₂ b₂ f₂ l p := by
  have hAll : ∀ k ∈ (ω : V), ∀ l ∈ (ω : V),
      mapsAgreeAt X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ n k l →
        internalSetSubstAt Y₁ m₁ b₁ f₁ k p = internalSetSubstAt Y₂ m₂ b₂ f₂ l p := by
    refine hp.induction
      (fun n p ↦ ∀ k ∈ (ω : V), ∀ l ∈ (ω : V),
        mapsAgreeAt X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ n k l →
          internalSetSubstAt Y₁ m₁ b₁ f₁ k p = internalSetSubstAt Y₂ m₂ b₂ f₂ l p)
      (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn _hr ht hu k hk l hl h
      rw [internalSetSubstAt_rel hk,internalSetSubstAt_rel hl,
        InternalSetSubstMapsAgreeOn.term h ht,InternalSetSubstMapsAgreeOn.term h hu]
    · intro n r t u _hn _hr ht hu k hk l hl h
      rw [internalSetSubstAt_nrel hk,internalSetSubstAt_nrel hl,
        InternalSetSubstMapsAgreeOn.term h ht,InternalSetSubstMapsAgreeOn.term h hu]
    · intro n _hn k hk l hl _h
      rw [internalSetSubstAt_verum hk,internalSetSubstAt_verum hl]
    · intro n _hn k hk l hl _h
      rw [internalSetSubstAt_falsum hk,internalSetSubstAt_falsum hl]
    · intro n p q _hp _hq ihp ihq k hk l hl h
      rw [internalSetSubstAt_and hk,internalSetSubstAt_and hl,ihp k hk l hl h,ihq k hk l hl h]
    · intro n p q _hp _hq ihp ihq k hk l hl h
      rw [internalSetSubstAt_or hk,internalSetSubstAt_or hl,ihp k hk l hl h,ihq k hk l hl h]
    · intro n p hn _hp ih k hk l hl h
      rw [internalSetSubstAt_all hk,internalSetSubstAt_all hl]
      apply congrArg internalSetAll
      apply ih (succ k) (ω_succ_closed hk) (succ l) (ω_succ_closed hl)
      dsimp only [mapsAgreeAt]
      rw [internalSetSubstContextAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstBoundAt_succ Y₁ m₁ b₁ f₁ hk,internalSetSubstFreeAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstContextAt_succ Y₂ m₂ b₂ f₂ hl,
        internalSetSubstBoundAt_succ Y₂ m₂ b₂ f₂ hl,internalSetSubstFreeAt_succ Y₂ m₂ b₂ f₂ hl]
      exact InternalSetSubstMapsAgreeOn.q h hn
    · intro n p hn _hp ih k hk l hl h
      rw [internalSetSubstAt_exs hk,internalSetSubstAt_exs hl]
      apply congrArg internalSetExs
      apply ih (succ k) (ω_succ_closed hk) (succ l) (ω_succ_closed hl)
      dsimp only [mapsAgreeAt]
      rw [internalSetSubstContextAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstBoundAt_succ Y₁ m₁ b₁ f₁ hk,internalSetSubstFreeAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstContextAt_succ Y₂ m₂ b₂ f₂ hl,
        internalSetSubstBoundAt_succ Y₂ m₂ b₂ f₂ hl,internalSetSubstFreeAt_succ Y₂ m₂ b₂ f₂ hl]
      exact InternalSetSubstMapsAgreeOn.q h hn
  exact hAll k hk l hl hAgree

/-- The zero-depth native action-congruence theorem. Agreement is
required only on the source context, not on unused free-map entries.
Both target carriers and target natural contexts may be different. -/
theorem internalSetSubst_eq_of_agree
    {X n p Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V}
    (hp : IsInternalSetFormula X n p)
    (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (hf₁ : f₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hf₂ : f₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hX₁ : X ⊆ D₁) (hX₂ : X ⊆ D₂)
    (hb : ∀ i ∈ n, b₁ ‘ i = b₂ ‘ i)
    (hf : ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x) :
    internalSetSubst Y₁ m₁ b₁ f₁ p = internalSetSubst Y₂ m₂ b₂ f₂ p := by
  apply internalSetSubstAt_eq_of_agree hp zero_mem_ω zero_mem_ω
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using
      (show InternalSetSubstMapsAgreeOn X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ from
        ⟨hm₁,hm₂,hb₁,hb₂,hf₁,hf₂,hX₁,hX₂,hb,hf⟩)

end LO.FirstOrder.SetTheory
