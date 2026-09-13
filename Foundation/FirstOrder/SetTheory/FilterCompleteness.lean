module

public import Foundation.FirstOrder.SetTheory.PrincipalFilter
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Closure under at most countable subfamilies, including the empty family.
The intersection of the empty family is the underlying space. -/
def IsSigmaCompleteFilterOn (F X : V) : Prop :=
  IsFilterOn F X ∧ ∀ H : V, H ⊆ F → H ≤# (ω : V) → intersectionWithin X H ∈ F

/-- Closure under at most countable unions, including the empty union. -/
def IsSigmaCompleteIdealOn (I X : V) : Prop :=
  IsIdealOn I X ∧ ∀ H : V, H ⊆ I → H ≤# (ω : V) → ⋃ˢ H ∈ I

/-- For a cardinal κ, closure under strictly fewer than κ sets.
The definition also makes sense for arbitrary set bounds. -/
def IsCardinalCompleteFilterOn (F X κ : V) : Prop :=
  IsFilterOn F X ∧ ∀ H : V, H ⊆ F → H <# κ → intersectionWithin X H ∈ F

/-- For a cardinal κ, closure under unions of strictly fewer than κ sets. -/
def IsCardinalCompleteIdealOn (I X κ : V) : Prop :=
  IsIdealOn I X ∧ ∀ H : V, H ⊆ I → H <# κ → ⋃ˢ H ∈ I

instance IsSigmaCompleteFilterOn.definable :
    ℒₛₑₜ-relation[V] IsSigmaCompleteFilterOn := by
  unfold IsSigmaCompleteFilterOn
  definability

instance IsSigmaCompleteIdealOn.definable :
    ℒₛₑₜ-relation[V] IsSigmaCompleteIdealOn := by
  unfold IsSigmaCompleteIdealOn
  definability

instance IsCardinalCompleteFilterOn.definable :
    ℒₛₑₜ-relation₃[V] IsCardinalCompleteFilterOn := by
  unfold IsCardinalCompleteFilterOn
  definability

instance IsCardinalCompleteIdealOn.definable :
    ℒₛₑₜ-relation₃[V] IsCardinalCompleteIdealOn := by
  unfold IsCardinalCompleteIdealOn
  definability

theorem IsSigmaCompleteFilterOn.isFilter {F X : V}
    (h : IsSigmaCompleteFilterOn F X) : IsFilterOn F X := h.1

theorem IsSigmaCompleteIdealOn.isIdeal {I X : V}
    (h : IsSigmaCompleteIdealOn I X) : IsIdealOn I X := h.1

theorem IsCardinalCompleteFilterOn.isFilter {F X κ : V}
    (h : IsCardinalCompleteFilterOn F X κ) : IsFilterOn F X := h.1

theorem IsCardinalCompleteIdealOn.isIdeal {I X κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) : IsIdealOn I X := h.1

theorem IsCardinalCompleteFilterOn.mono {F X κ ξ : V}
    (h : IsCardinalCompleteFilterOn F X κ) (hle : ξ ≤# κ) :
    IsCardinalCompleteFilterOn F X ξ := by
  refine ⟨h.1, fun H hH hSmall ↦ h.2 H hH ?_⟩
  exact ⟨hSmall.1.trans hle, fun hBack ↦ hSmall.2 (hle.trans hBack)⟩

theorem IsCardinalCompleteIdealOn.mono {I X κ ξ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hle : ξ ≤# κ) :
    IsCardinalCompleteIdealOn I X ξ := by
  refine ⟨h.1, fun H hH hSmall ↦ h.2 H hH ?_⟩
  exact ⟨hSmall.1.trans hle, fun hBack ↦ hSmall.2 (hle.trans hBack)⟩

theorem principalFilter_intersectionWithin_mem {A X H : V}
    (hAX : A ⊆ X) (hH : H ⊆ principalFilter A X) :
    intersectionWithin X H ∈ principalFilter A X := by
  apply mem_principalFilter.mpr
  exact ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1,
    fun x hx ↦ mem_intersectionWithin.mpr ⟨hAX x hx,
      fun B hB ↦ (mem_principalFilter.mp (hH B hB)).2 x hx⟩⟩

theorem principalFilter_isSigmaComplete {A X : V}
    (hAX : A ⊆ X) (hA : IsNonempty A) :
    IsSigmaCompleteFilterOn (principalFilter A X) X :=
  ⟨principalFilter_isFilter hAX hA,
    fun _ hH _ ↦ principalFilter_intersectionWithin_mem hAX hH⟩

theorem principalFilter_isCardinalComplete {A X : V}
    (hAX : A ⊆ X) (hA : IsNonempty A) (κ : V) :
    IsCardinalCompleteFilterOn (principalFilter A X) X κ :=
  ⟨principalFilter_isFilter hAX hA,
    fun _ hH _ ↦ principalFilter_intersectionWithin_mem hAX hH⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Below the successor of a well-ordered cardinal means at most that cardinal.
No choice axiom is needed: the injection into the successor already well-orders A. -/
theorem cardLT_hartogs_iff_cardLE_of_isCardinal {A κ : V} (hκ : IsCardinal κ) :
    A <# hartogs κ ↔ A ≤# κ := by
  constructor
  · intro hSmall
    obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal (hartogs_isOrdinal κ) hSmall.1
    obtain ⟨ν, hν, hνA⟩ := exists_isCardinal_cardEQ_of_wellOrderOn hR
    by_contra hNo
    have hCardNo : ¬ ν ≤# κ := fun h ↦ hNo (hνA.ge.trans h)
    have hSub := hartogs_least κ ν hν.1 hCardNo
    exact hSmall.2 ((cardLE_of_subset hSub).trans hνA.le)
  · intro hle
    have hSub : κ ⊆ hartogs κ := (hartogs_isOrdinal κ).transitive _
      (hartogs_least_cardinal_above_of_isCardinal hκ).2.1
    exact ⟨hle.trans (cardLE_of_subset hSub),
      fun hBack ↦ hartogs_not_cardLE κ (hBack.trans hle)⟩

/-- Sigma-completeness is omega-one-completeness, not omega-two-completeness. -/
theorem isSigmaCompleteFilterOn_iff_cardinalComplete_omega_one {F X : V} :
    IsSigmaCompleteFilterOn F X ↔ IsCardinalCompleteFilterOn F X (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteFilterOn, IsCardinalCompleteFilterOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

theorem isSigmaCompleteIdealOn_iff_cardinalComplete_omega_one {I X : V} :
    IsSigmaCompleteIdealOn I X ↔ IsCardinalCompleteIdealOn I X (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteIdealOn, IsCardinalCompleteIdealOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

end LO.FirstOrder.SetTheory
