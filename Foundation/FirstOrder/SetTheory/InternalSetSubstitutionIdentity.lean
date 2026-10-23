module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionAgreement
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A typed action fixes only the variables in the tested source grammar.
The free-map domain may be larger than that support, and the target bound
context need not equal the source context. -/
def InternalSetSubstMapsFixOn (X n Y m b f D : V) : Prop :=
  m ∈ (ω : V) ∧ b ∈ internalSetTerms Y m ^ n ∧
    f ∈ internalSetTerms Y m ^ D ∧ X ⊆ D ∧
      (∀ i ∈ n, b ‘ i = internalSetBvar i) ∧ ∀ x ∈ X, f ‘ x = internalSetFvar x

instance InternalSetSubstMapsFixOn.definable :
    Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      InternalSetSubstMapsFixOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold InternalSetSubstMapsFixOn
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

/-- Identity on the variables read by a term suffices for the raw term
output. This local equality requires no typing of the supplied maps. -/
theorem internalSetTermSubst_eq_self {X n t b f : V}
    (ht : IsInternalSetTerm X n t)
    (hb : ∀ i ∈ n, b ‘ i = internalSetBvar i)
    (hf : ∀ x ∈ X, f ‘ x = internalSetFvar x) :
    internalSetTermSubst b f t = t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using hb i hi
  · simpa only [internalSetTermSubst_fvar] using hf x hx

theorem InternalSetSubstMapsFixOn.term {X n Y m b f D t : V}
    (h : InternalSetSubstMapsFixOn X n Y m b f D) (ht : IsInternalSetTerm X n t) :
    internalSetTermSubst b f t = t :=
  internalSetTermSubst_eq_self ht h.2.2.2.2.1 h.2.2.2.2.2

/-- One binder preserves the identity action, using native zero/successor
index cases. Old free names are unchanged by bound-variable shifting. -/
theorem InternalSetSubstMapsFixOn.q {X n Y m b f D : V}
    (h : InternalSetSubstMapsFixOn X n Y m b f D) (hn : n ∈ (ω : V)) :
    InternalSetSubstMapsFixOn X (succ n) Y (succ m)
      (internalSetBoundLift Y m b) (internalSetShiftMap Y m f) D := by
  obtain ⟨hm,hb,hf,hXD,hBound,hFree⟩ := h
  refine ⟨ω_succ_closed hm,internalSetBoundLift_mem_function hn hm hb,
    internalSetShiftMap_mem_function hf,hXD,?_,?_⟩
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · exact internalSetBoundLift_zero hn hm hb
    · rw [internalSetBoundLift_succ hn hm hb hj,hBound j hj,internalSetTermShift_bvar]
  · intro x hx
    rw [internalSetShiftMap_value hf (hXD x hx),hFree x hx,internalSetTermShift_fvar]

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

private def mapsFixAt (X Y m b f D n k : V) : Prop :=
  InternalSetSubstMapsFixOn X n Y
    (internalSetSubstContextAt Y m b f k)
    (internalSetSubstBoundAt Y m b f k) (internalSetSubstFreeAt Y m b f k) D

private instance mapsFixAt_parameter_definable (X Y m b f D : V) :
    ℒₛₑₜ-relation[V] (mapsFixAt X Y m b f D) := by
  unfold mapsFixAt InternalSetSubstMapsFixOn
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

/-- Native formula induction propagates the current identity action
through arbitrary binder depth. No external traversal or standardness of
the source contexts, depth or formula code is assumed. -/
theorem internalSetSubstAt_eq_self {X n p Y m b f k D : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V))
    (hFix : InternalSetSubstMapsFixOn X n Y
      (internalSetSubstContextAt Y m b f k)
      (internalSetSubstBoundAt Y m b f k) (internalSetSubstFreeAt Y m b f k) D) :
    internalSetSubstAt Y m b f k p = p := by
  have hAll : ∀ k ∈ (ω : V), mapsFixAt X Y m b f D n k →
      internalSetSubstAt Y m b f k p = p := by
    refine hp.induction
      (fun n p ↦ ∀ k ∈ (ω : V), mapsFixAt X Y m b f D n k →
        internalSetSubstAt Y m b f k p = p) (by definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn _hr ht hu k hk h
      rw [internalSetSubstAt_rel hk,InternalSetSubstMapsFixOn.term h ht,
        InternalSetSubstMapsFixOn.term h hu]
    · intro n r t u _hn _hr ht hu k hk h
      rw [internalSetSubstAt_nrel hk,InternalSetSubstMapsFixOn.term h ht,
        InternalSetSubstMapsFixOn.term h hu]
    · intro n _hn k hk _h
      exact internalSetSubstAt_verum hk
    · intro n _hn k hk _h
      exact internalSetSubstAt_falsum hk
    · intro n p q _hp _hq ihp ihq k hk h
      rw [internalSetSubstAt_and hk,ihp k hk h,ihq k hk h]
    · intro n p q _hp _hq ihp ihq k hk h
      rw [internalSetSubstAt_or hk,ihp k hk h,ihq k hk h]
    · intro n p hn _hp ih k hk h
      rw [internalSetSubstAt_all hk]
      apply congrArg internalSetAll
      apply ih (succ k) (ω_succ_closed hk)
      dsimp only [mapsFixAt]
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,internalSetSubstFreeAt_succ Y m b f hk]
      exact InternalSetSubstMapsFixOn.q h hn
    · intro n p hn _hp ih k hk h
      rw [internalSetSubstAt_exs hk]
      apply congrArg internalSetExs
      apply ih (succ k) (ω_succ_closed hk)
      dsimp only [mapsFixAt]
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,internalSetSubstFreeAt_succ Y m b f hk]
      exact InternalSetSubstMapsFixOn.q h hn
  exact hAll k hk hFix

theorem internalSetSubst_eq_self {X n p Y m b f D : V}
    (hp : IsInternalSetFormula X n p) (hFix : InternalSetSubstMapsFixOn X n Y m b f D) :
    internalSetSubst Y m b f p = p := by
  apply internalSetSubstAt_eq_self hp zero_mem_ω
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hFix

/-- A closed native sentence has no source variables to move. The
identity condition is initially vacuous, and native binder lifting supplies
it at every later depth. No quoted-sentence representation is needed. -/
theorem internalSetSyntacticShift_eq_self_of_sentence {p : V} (hp : IsInternalSetSentence p) :
    internalSetSyntacticShift p = p := by
  apply internalSetSubst_eq_self (show IsInternalSetFormula (∅ : V) (0 : V) p from hp)
  refine ⟨zero_mem_ω,?_,internalSetFreeShiftMap_mem_function,empty_subset _,?_,?_⟩
  · simpa only [zero_def] using
      (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
  · intro i hi
    simp only [zero_def,not_mem_empty] at hi
  · intro x hx
    exact (not_mem_empty hx).elim

end LO.FirstOrder.SetTheory
