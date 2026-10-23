module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionOpening
public import Foundation.FirstOrder.SetTheory.InternalSetTaitEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A contextual equality is an actual native proof of the side sequent
together with the equality, not an equality of ambient denotations. -/
def InternalSetContextualEquality (T Γ t u : V) : Prop :=
  InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ)

instance InternalSetContextualEquality.definable :
    ℒₛₑₜ-relation₄[V] InternalSetContextualEquality := by
  unfold InternalSetContextualEquality
  definability

/-- Free-name shifting distributes over sequent insertion even on raw
objects. No grammar or finiteness premise is needed for this identity. -/
theorem internalSetShiftSequent_insert (p Γ : V) :
    internalSetShiftSequent (insert p Γ) =
      insert (internalSetSyntacticShift p) (internalSetShiftSequent Γ) := by
  ext q
  simp only [mem_internalSetShiftSequent,mem_insert]
  constructor
  · rintro ⟨r,hr,rfl⟩
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr ⟨r,hr,rfl⟩
  · rintro (rfl | ⟨r,hr,rfl⟩)
    · exact ⟨p,Or.inl rfl,rfl⟩
    · exact ⟨r,Or.inr hr,rfl⟩

theorem InternalSetContextualEquality.shift {T Γ t u : V}
    (h : InternalSetContextualEquality T Γ t u) :
    InternalSetContextualEquality T (internalSetShiftSequent Γ)
      (internalSetTermFreeShift t) (internalSetTermFreeShift u) := by
  have hProof : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ) := h
  have hh := hProof.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_rel] at hh
  exact hh

/-- Two typed actions into open native terms, with pointwise equality
proofs in one common native context. No family of chosen proof graphs is
part of the data, even though the free-name domain is all of omega. -/
def InternalSetEqualityEnvironment (T n b₀ f₀ b₁ f₁ Γ : V) : Prop :=
  b₀ ∈ internalSetTerms (ω : V) (0 : V) ^ n ∧
  f₀ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) ∧
  b₁ ∈ internalSetTerms (ω : V) (0 : V) ^ n ∧
  f₁ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) ∧
  IsInternalSetSequent Γ ∧
  (∀ i ∈ n, InternalSetContextualEquality T Γ (b₀ ‘ i) (b₁ ‘ i)) ∧
  ∀ x ∈ (ω : V), InternalSetContextualEquality T Γ (f₀ ‘ x) (f₁ ‘ x)

instance InternalSetEqualityEnvironment.definable :
    Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      InternalSetEqualityEnvironment (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold InternalSetEqualityEnvironment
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

theorem InternalSetEqualityEnvironment.bound_left {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    b₀ ∈ internalSetTerms (ω : V) (0 : V) ^ n := h.1

theorem InternalSetEqualityEnvironment.free_left {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    f₀ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := h.2.1

theorem InternalSetEqualityEnvironment.bound_right {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    b₁ ∈ internalSetTerms (ω : V) (0 : V) ^ n := h.2.2.1

theorem InternalSetEqualityEnvironment.free_right {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    f₁ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := h.2.2.2.1

theorem InternalSetEqualityEnvironment.sequent {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    IsInternalSetSequent Γ := h.2.2.2.2.1

theorem InternalSetEqualityEnvironment.bound_eq {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) {i : V} (hi : i ∈ n) :
    InternalSetContextualEquality T Γ (b₀ ‘ i) (b₁ ‘ i) := h.2.2.2.2.2.1 i hi

theorem InternalSetEqualityEnvironment.free_eq {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) {x : V} (hx : x ∈ (ω : V)) :
    InternalSetContextualEquality T Γ (f₀ ‘ x) (f₁ ‘ x) := h.2.2.2.2.2.2 x hx

/-- The pointwise premise is used only at the variable actually read by
the given native term; there is no simultaneous proof selection. -/
theorem InternalSetEqualityEnvironment.term {T n b₀ f₀ b₁ f₁ Γ t : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ)
    (ht : IsInternalSetTerm (ω : V) n t) :
    InternalSetContextualEquality T Γ
      (internalSetTermSubst b₀ f₀ t) (internalSetTermSubst b₁ f₁ t) := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using h.bound_eq hi
  · simpa only [internalSetTermSubst_fvar] using h.free_eq hx

/-- Opening a binder preserves the equality environment. Existing proof
premises are shifted by the native checker; the fresh variable uses the
one fixed reflexivity axiom. -/
theorem InternalSetEqualityEnvironment.q {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ)
    (hn : n ∈ (ω : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetEqualityEnvironment T (succ n)
      (internalSetOpenedBoundMap b₀) (internalSetOpenedFreeMap f₀)
      (internalSetOpenedBoundMap b₁) (internalSetOpenedFreeMap f₁)
      (internalSetShiftSequent Γ) := by
  refine ⟨internalSetOpenedBoundMap_mem_function hn h.bound_left,
    internalSetOpenedFreeMap_mem_function h.free_left,
    internalSetOpenedBoundMap_mem_function hn h.bound_right,
    internalSetOpenedFreeMap_mem_function h.free_right,h.sequent.shift,?_,?_⟩
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · rw [internalSetOpenedBoundMap_zero hn h.bound_left,
        internalSetOpenedBoundMap_zero hn h.bound_right]
      have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
        isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
      have hh := internalSetTaitProvable_eq_refl hRefl ht
      exact hh.weaken (h.sequent.shift.insert
        (isInternalSetSequent_singleton_iff.mp hh.sequent)) (by simp)
    · rw [internalSetOpenedBoundMap_succ hn h.bound_left hj,
        internalSetOpenedBoundMap_succ hn h.bound_right hj]
      exact (h.bound_eq hj).shift
  · intro x hx
    rw [internalSetOpenedFreeMap_value h.free_left hx,
      internalSetOpenedFreeMap_value h.free_right hx]
    exact (h.free_eq hx).shift

end LO.FirstOrder.SetTheory
