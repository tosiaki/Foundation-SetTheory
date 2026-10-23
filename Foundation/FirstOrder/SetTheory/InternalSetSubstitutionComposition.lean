module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionAgreement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Pointwise composition on the variables read by a native term is
enough for equality of the raw term actions. -/
theorem internalSetTermSubst_comp {X n t b₁ f₁ b₂ f₂ b₃ f₃ : V}
    (ht : IsInternalSetTerm X n t)
    (hb : ∀ i ∈ n, internalSetTermSubst b₂ f₂ (b₁ ‘ i) = b₃ ‘ i)
    (hf : ∀ x ∈ X, internalSetTermSubst b₂ f₂ (f₁ ‘ x) = f₃ ‘ x) :
    internalSetTermSubst b₂ f₂ (internalSetTermSubst b₁ f₁ t) =
      internalSetTermSubst b₃ f₃ t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using hb i hi
  · simpa only [internalSetTermSubst_fvar] using hf x hx

/-- Term substitution under one binder commutes with bound-index shift.
The outer free map may be defined on a larger set than the used names. -/
theorem internalSetTermSubst_lift_shift {X n t Y m b f D : V}
    (ht : IsInternalSetTerm X n t) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ D)
    (hXD : X ⊆ D) :
    internalSetTermSubst (internalSetBoundLift Y m b) (internalSetShiftMap Y m f)
        (internalSetTermShift t) = internalSetTermShift (internalSetTermSubst b f t) := by
  have hn := ht.1
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [internalSetTermShift_bvar,internalSetTermSubst_bvar,
      internalSetBoundLift_succ hn hm hb hi,internalSetTermSubst_bvar]
  · rw [internalSetTermShift_fvar,internalSetTermSubst_fvar,
      internalSetShiftMap_value hf (hXD x hx),internalSetTermSubst_fvar]

/-- Inner, outer and composite typed actions agree by actual term
composition on the tested source support. Free domains may be larger;
outer and composite target contexts l,r need not be equal. -/
def InternalSetSubstMapsComposeOn
    (X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V) : Prop :=
  m ∈ (ω : V) ∧ l ∈ (ω : V) ∧ r ∈ (ω : V) ∧
    b₁ ∈ internalSetTerms Y m ^ n ∧ f₁ ∈ internalSetTerms Y m ^ D₁ ∧
    b₂ ∈ internalSetTerms Z l ^ m ∧ f₂ ∈ internalSetTerms Z l ^ D₂ ∧
    b₃ ∈ internalSetTerms Z r ^ n ∧ f₃ ∈ internalSetTerms Z r ^ D₃ ∧
    X ⊆ D₁ ∧ Y ⊆ D₂ ∧ X ⊆ D₃ ∧
    (∀ i ∈ n, internalSetTermSubst b₂ f₂ (b₁ ‘ i) = b₃ ‘ i) ∧
      ∀ x ∈ X, internalSetTermSubst b₂ f₂ (f₁ ‘ x) = f₃ ‘ x

theorem InternalSetSubstMapsComposeOn.term
    {X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ t : V}
    (h : InternalSetSubstMapsComposeOn X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃)
    (ht : IsInternalSetTerm X n t) :
    internalSetTermSubst b₂ f₂ (internalSetTermSubst b₁ f₁ t) =
      internalSetTermSubst b₃ f₃ t := by
  obtain ⟨_hm,_hl,_hr,_hb₁,_hf₁,_hb₂,_hf₂,_hb₃,_hf₃,_hX₁,_hY₂,_hX₃,hb,hf⟩ := h
  exact internalSetTermSubst_comp ht hb hf

/-- Composition is stable under one native binder. The only variable
case distinction is the native zero/successor decomposition of succ n. -/
theorem InternalSetSubstMapsComposeOn.q
    {X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V}
    (h : InternalSetSubstMapsComposeOn X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃)
    (hn : n ∈ (ω : V)) :
    InternalSetSubstMapsComposeOn X (succ n) Y (succ m)
      (internalSetBoundLift Y m b₁) (internalSetShiftMap Y m f₁) D₁
      Z (succ l) (internalSetBoundLift Z l b₂) (internalSetShiftMap Z l f₂) D₂
      (succ r) (internalSetBoundLift Z r b₃) (internalSetShiftMap Z r f₃) D₃ := by
  obtain ⟨hm,hl,hr,hb₁,hf₁,hb₂,hf₂,hb₃,hf₃,hX₁,hY₂,hX₃,hb,hf⟩ := h
  refine ⟨ω_succ_closed hm,ω_succ_closed hl,ω_succ_closed hr,
    internalSetBoundLift_mem_function hn hm hb₁,internalSetShiftMap_mem_function hf₁,
    internalSetBoundLift_mem_function hm hl hb₂,internalSetShiftMap_mem_function hf₂,
    internalSetBoundLift_mem_function hn hr hb₃,internalSetShiftMap_mem_function hf₃,
    hX₁,hY₂,hX₃,?_,?_⟩
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · rw [internalSetBoundLift_zero hn hm hb₁,internalSetTermSubst_bvar,
        internalSetBoundLift_zero hm hl hb₂,internalSetBoundLift_zero hn hr hb₃]
    · have ht : IsInternalSetTerm Y m (b₁ ‘ j) :=
        mem_internalSetTerms.mp (range_subset_of_mem_function hb₁ _ (value_mem_range hb₁ hj))
      rw [internalSetBoundLift_succ hn hm hb₁ hj,internalSetBoundLift_succ hn hr hb₃ hj,
        internalSetTermSubst_lift_shift ht hl hb₂ hf₂ hY₂,hb j hj]
  · intro x hx
    have ht : IsInternalSetTerm Y m (f₁ ‘ x) :=
      mem_internalSetTerms.mp (range_subset_of_mem_function hf₁ _
        (value_mem_range hf₁ (hX₁ x hx)))
    rw [internalSetShiftMap_value hf₁ (hX₁ x hx),internalSetShiftMap_value hf₃ (hX₃ x hx),
      internalSetTermSubst_lift_shift ht hl hb₂ hf₂ hY₂,hf x hx]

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

private def mapsComposeAt
    (X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ n i j k : V) : Prop :=
  InternalSetSubstMapsComposeOn X n Y
    (internalSetSubstContextAt Y m b₁ f₁ i)
    (internalSetSubstBoundAt Y m b₁ f₁ i) (internalSetSubstFreeAt Y m b₁ f₁ i) D₁
    Z (internalSetSubstContextAt Z l b₂ f₂ j)
    (internalSetSubstBoundAt Z l b₂ f₂ j) (internalSetSubstFreeAt Z l b₂ f₂ j) D₂
    (internalSetSubstContextAt Z r b₃ f₃ k)
    (internalSetSubstBoundAt Z r b₃ f₃ k) (internalSetSubstFreeAt Z r b₃ f₃ k) D₃

private instance mapsComposeAt_parameter_definable
    (X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V) :
    ℒₛₑₜ-relation₄[V] (mapsComposeAt X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃) := by
  unfold mapsComposeAt InternalSetSubstMapsComposeOn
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

/-- Fusion at independently chosen native natural depths. The pointwise
composition invariant is tested on the actual lifted states. -/
theorem internalSetSubstAt_comp
    {X n p Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ i j k : V}
    (hp : IsInternalSetFormula X n p)
    (hi : i ∈ (ω : V)) (hj : j ∈ (ω : V)) (hk : k ∈ (ω : V))
    (hCompose : InternalSetSubstMapsComposeOn X n Y
      (internalSetSubstContextAt Y m b₁ f₁ i)
      (internalSetSubstBoundAt Y m b₁ f₁ i) (internalSetSubstFreeAt Y m b₁ f₁ i) D₁
      Z (internalSetSubstContextAt Z l b₂ f₂ j)
      (internalSetSubstBoundAt Z l b₂ f₂ j) (internalSetSubstFreeAt Z l b₂ f₂ j) D₂
      (internalSetSubstContextAt Z r b₃ f₃ k)
      (internalSetSubstBoundAt Z r b₃ f₃ k) (internalSetSubstFreeAt Z r b₃ f₃ k) D₃) :
    internalSetSubstAt Z l b₂ f₂ j (internalSetSubstAt Y m b₁ f₁ i p) =
      internalSetSubstAt Z r b₃ f₃ k p := by
  have hAll : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), ∀ k ∈ (ω : V),
      mapsComposeAt X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ n i j k →
        internalSetSubstAt Z l b₂ f₂ j (internalSetSubstAt Y m b₁ f₁ i p) =
          internalSetSubstAt Z r b₃ f₃ k p := by
    refine hp.induction
      (fun n p ↦ ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), ∀ k ∈ (ω : V),
        mapsComposeAt X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ n i j k →
          internalSetSubstAt Z l b₂ f₂ j (internalSetSubstAt Y m b₁ f₁ i p) =
            internalSetSubstAt Z r b₃ f₃ k p) (by definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n a t u _hn _ha ht hu i hi j hj k hk h
      rw [internalSetSubstAt_rel hi,internalSetSubstAt_rel hj,internalSetSubstAt_rel hk,
        InternalSetSubstMapsComposeOn.term h ht,InternalSetSubstMapsComposeOn.term h hu]
    · intro n a t u _hn _ha ht hu i hi j hj k hk h
      rw [internalSetSubstAt_nrel hi,internalSetSubstAt_nrel hj,internalSetSubstAt_nrel hk,
        InternalSetSubstMapsComposeOn.term h ht,InternalSetSubstMapsComposeOn.term h hu]
    · intro n _hn i hi j hj k hk _h
      rw [internalSetSubstAt_verum hi,internalSetSubstAt_verum hj,internalSetSubstAt_verum hk]
    · intro n _hn i hi j hj k hk _h
      rw [internalSetSubstAt_falsum hi,internalSetSubstAt_falsum hj,internalSetSubstAt_falsum hk]
    · intro n p q _hp _hq ihp ihq i hi j hj k hk h
      rw [internalSetSubstAt_and hi,internalSetSubstAt_and hj,internalSetSubstAt_and hk,
        ihp i hi j hj k hk h,ihq i hi j hj k hk h]
    · intro n p q _hp _hq ihp ihq i hi j hj k hk h
      rw [internalSetSubstAt_or hi,internalSetSubstAt_or hj,internalSetSubstAt_or hk,
        ihp i hi j hj k hk h,ihq i hi j hj k hk h]
    · intro n p hn _hp ih i hi j hj k hk h
      rw [internalSetSubstAt_all hi,internalSetSubstAt_all hj,internalSetSubstAt_all hk]
      apply congrArg internalSetAll
      apply ih (succ i) (ω_succ_closed hi) (succ j) (ω_succ_closed hj) (succ k) (ω_succ_closed hk)
      dsimp only [mapsComposeAt]
      rw [internalSetSubstContextAt_succ Y m b₁ f₁ hi,
        internalSetSubstBoundAt_succ Y m b₁ f₁ hi,internalSetSubstFreeAt_succ Y m b₁ f₁ hi,
        internalSetSubstContextAt_succ Z l b₂ f₂ hj,
        internalSetSubstBoundAt_succ Z l b₂ f₂ hj,internalSetSubstFreeAt_succ Z l b₂ f₂ hj,
        internalSetSubstContextAt_succ Z r b₃ f₃ hk,
        internalSetSubstBoundAt_succ Z r b₃ f₃ hk,internalSetSubstFreeAt_succ Z r b₃ f₃ hk]
      exact InternalSetSubstMapsComposeOn.q h hn
    · intro n p hn _hp ih i hi j hj k hk h
      rw [internalSetSubstAt_exs hi,internalSetSubstAt_exs hj,internalSetSubstAt_exs hk]
      apply congrArg internalSetExs
      apply ih (succ i) (ω_succ_closed hi) (succ j) (ω_succ_closed hj) (succ k) (ω_succ_closed hk)
      dsimp only [mapsComposeAt]
      rw [internalSetSubstContextAt_succ Y m b₁ f₁ hi,
        internalSetSubstBoundAt_succ Y m b₁ f₁ hi,internalSetSubstFreeAt_succ Y m b₁ f₁ hi,
        internalSetSubstContextAt_succ Z l b₂ f₂ hj,
        internalSetSubstBoundAt_succ Z l b₂ f₂ hj,internalSetSubstFreeAt_succ Z l b₂ f₂ hj,
        internalSetSubstContextAt_succ Z r b₃ f₃ hk,
        internalSetSubstBoundAt_succ Z r b₃ f₃ hk,internalSetSubstFreeAt_succ Z r b₃ f₃ hk]
      exact InternalSetSubstMapsComposeOn.q h hn
  exact hAll i hi j hj k hk hCompose

/-- Zero-depth fusion follows from the same native lifted-state theorem. -/
theorem internalSetSubst_comp
    {X n p Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V}
    (hp : IsInternalSetFormula X n p)
    (hCompose : InternalSetSubstMapsComposeOn X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃) :
    internalSetSubst Z l b₂ f₂ (internalSetSubst Y m b₁ f₁ p) = internalSetSubst Z r b₃ f₃ p := by
  apply internalSetSubstAt_comp hp zero_mem_ω zero_mem_ω zero_mem_ω
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hCompose

end LO.FirstOrder.SetTheory
