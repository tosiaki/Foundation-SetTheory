module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointFunctions
public import Foundation.FirstOrder.SetTheory.FreshOrdinalSequence
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Diagonalize against at most kappa functions, avoiding only earlier indices
at each coordinate. No regularity assumption on kappa is required. -/
theorem exists_eventually_different_extension (hAC : HasChoice V) {κ H : V}
    (hκ : IsCardinal κ) (hH : H ⊆ κ ^ κ) (hc : H ≤# κ) :
    ∃ g ∈ κ ^ κ, ∀ f ∈ H, AreAlmostDisjointOn g f κ := by
  obtain ⟨e, he, hi⟩ := hc
  have hev f (hf : f ∈ H) : e ‘ f ∈ κ :=
    range_subset_of_mem_function he _ (value_mem_range he hf)
  have hAvoid : ∀ ξ ∈ κ, ∃ y ∈ κ, ∀ f ∈ H, e ‘ f ∈ ξ → y ≠ f ‘ ξ := by
    intro ξ hξ
    let B := {f ∈ H; e ‘ f ∈ ξ}
    have hBH : B ⊆ H := sep_subset
    have her := restrict_mem_function_of_subset he hBH
    have hr : range (e ↾ B) ⊆ ξ := by
      intro y hy
      obtain ⟨f, hfy⟩ := mem_range_iff.mp hy
      obtain ⟨hfOrig, hfB⟩ := kpair_mem_restrict_iff.mp hfy
      exact (value_eq_of_kpair_mem he hfOrig) ▸ (mem_sep_iff.mp hfB).2
    have hBξ : B ≤# ξ := ⟨e ↾ B,
      mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function her) hr,
      fun f g y hfy hgy ↦ hi f g y (kpair_mem_restrict_iff.mp hfy).1 (kpair_mem_restrict_iff.mp hgy).1⟩
    obtain ⟨v, hv, hvg⟩ := graph_exists_mem_function_of_definableFunction B κ
      (fun f ↦ f ‘ ξ) (by definability) (fun f hf ↦
        range_subset_of_mem_function (hH f (hBH f hf)) _
          (value_mem_range (hH f (hBH f hf)) hξ))
    have hRange : range v ≤# ξ := (hAC.range_cardLE hv).trans hBξ
    have hex : ∃ y ∈ κ, y ∉ range v := by
      by_contra hn
      push_neg at hn
      exact hκ.2 ξ hξ ⟨cardLE_of_subset (hκ.1.transitive _ hξ),
        (cardLE_of_subset hn).trans hRange⟩
    obtain ⟨y, hy, hny⟩ := hex
    refine ⟨y, hy, ?_⟩
    intro f hf hef hyf
    exact hny (mem_range_of_kpair_mem ((hvg f (mem_sep_iff.mpr ⟨hf, hef⟩) y).mpr hyf))
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation κ κ
    (fun ξ y ↦ ∀ f ∈ H, e ‘ f ∈ ξ → y ≠ f ‘ ξ) (by definability) hAvoid
  exact ⟨g, hg, fun f hf ↦ ⟨hκ.1, mem_function_range_of_mem_function hg,
    mem_function_range_of_mem_function (hH f hf), e ‘ f, hev f hf,
    fun ξ hξ hef ↦ hgs ξ hξ f hf hef⟩⟩

theorem AreAlmostDisjointOn.ne_of_limit {f g κ : V} (h : AreAlmostDisjointOn f g κ)
    (hl : IsLimitOrdinal κ) : f ≠ g := by
  intro he
  obtain ⟨β, hβ, hTail⟩ := h.2.2.2
  exact hTail (succ β) (hl.succ_mem hβ) (mem_succ_self β) (he ▸ rfl)

noncomputable def functionAgreementSet (f g κ : V) : V := {ξ ∈ κ; f ‘ ξ = g ‘ ξ}

@[simp] theorem mem_functionAgreementSet {f g κ ξ : V} :
    ξ ∈ functionAgreementSet f g κ ↔ ξ ∈ κ ∧ f ‘ ξ = g ‘ ξ := mem_sep_iff

instance functionAgreementSet.definable : ℒₛₑₜ-function₃[V] functionAgreementSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f g κ ↦ ∀ ξ, ξ ∈ A ↔ ξ ∈ κ ∧ f ‘ ξ = g ‘ ξ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = functionAgreementSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_functionAgreementSet]

theorem AreAlmostDisjointOn.agreement_cardLT {f g κ : V} (h : AreAlmostDisjointOn f g κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) : functionAgreementSet f g κ <# κ := by
  obtain ⟨β, hβ, hTail⟩ := h.2.2.2
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hsub : functionAgreementSet f g κ ⊆ succ β := by
    intro ξ hξ
    obtain ⟨hξκ, he⟩ := mem_functionAgreementSet.mp hξ
    rcases hκ.1.trichotomy ξ hξκ β hβ with hlt | heq | hgt
    · exact mem_succ_iff.mpr (Or.inr hlt)
    · exact mem_succ_iff.mpr (Or.inl heq)
    · exact (hTail ξ hξκ hgt he).elim
  refine ⟨cardLE_of_subset (fun ξ hξ ↦ (mem_functionAgreementSet.mp hξ).1), ?_⟩
  intro hc
  exact hκ.2 (succ β) (hl.succ_mem hβ)
    ⟨cardLE_of_subset (hκ.1.transitive _ (hl.succ_mem hβ)), hc.trans (cardLE_of_subset hsub)⟩

end LO.FirstOrder.SetTheory
