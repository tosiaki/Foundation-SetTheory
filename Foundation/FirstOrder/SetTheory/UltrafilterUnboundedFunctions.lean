module

public import Foundation.FirstOrder.SetTheory.MeasurableUniform
public import Foundation.FirstOrder.SetTheory.NormalUltrafilterPressingDown

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ordinalFunctionTail (f κ β : V) : V := {x ∈ κ; β ∈ f ‘ x}

@[simp] theorem mem_ordinalFunctionTail {f κ β x : V} :
    x ∈ ordinalFunctionTail f κ β ↔ x ∈ κ ∧ β ∈ f ‘ x := mem_sep_iff

instance ordinalFunctionTail.definable : ℒₛₑₜ-function₃[V] ordinalFunctionTail := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f κ β ↦ ∀ x, x ∈ A ↔ x ∈ κ ∧ β ∈ f ‘ x) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalFunctionTail (v 1) (v 2) (v 3) ↔ _
  simp only [ordinalFunctionTail, mem_ext_iff, mem_sep_iff]

def IsUnboundedModulo (f U κ : V) : Prop :=
  f ∈ κ ^ κ ∧ ∀ β ∈ κ, ordinalFunctionTail f κ β ∈ U

instance IsUnboundedModulo.definable : ℒₛₑₜ-relation₃[V] IsUnboundedModulo := by
  unfold IsUnboundedModulo
  definability

/-- A function bounded on an ultrafilter member is constant on a member. -/
theorem IsUltrafilterOn.constant_of_not_unbounded {U κ f : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V)
    (hf : f ∈ κ ^ κ) (hn : ¬ IsUnboundedModulo f U κ) :
    ∃ β ∈ κ, functionLevelSet f κ β ∈ U := by
  have hex : ∃ β ∈ κ, ordinalFunctionTail f κ β ∉ U := by
    by_contra hh
    push_neg at hh
    exact hn ⟨hf, hh⟩
  obtain ⟨β, hβ, htail⟩ := hex
  have hsβ := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hβ
  have hsκ : succ β ⊆ κ := hκ.1.transitive _ hsβ
  by_contra hno
  push_neg at hno
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction (succ β) U
    (fun γ ↦ κ \ functionLevelSet f κ γ) (by definability) (fun γ hγ ↦
      (hU.complement_mem_iff (show functionLevelSet f κ γ ⊆ κ from sep_subset)).mpr
        (hno γ (hsκ γ hγ)))
  have hle := hAC.range_cardLE hq
  have hsk := cardLE_of_subset hsκ
  have hi := hc.2 (range q) (range_subset_of_mem_function hq)
    ⟨hle.trans hsk, fun hh ↦ hκ.2 _ hsβ ⟨hsk, hh.trans hle⟩⟩
  have ht := (hU.complement_mem_iff (show ordinalFunctionTail f κ β ⊆ κ from sep_subset)).mpr htail
  obtain ⟨x, hx⟩ := hU.1.member_nonempty (hU.1.inter_mem _ hi _ ht)
  obtain ⟨hxi, hxt⟩ := mem_inter_iff.mp hx
  obtain ⟨hxκ, hxall⟩ := mem_intersectionWithin.mp hxi
  have hvκ := range_subset_of_mem_function hf _ (value_mem_range hf hxκ)
  have hvβ : f ‘ x ∈ succ β := by
    by_contra hh
    have hbv := (ordinal_not_mem_succ_iff (hκ.1.of_mem hvκ) (hκ.1.of_mem hβ)).mp hh
    exact (mem_sdiff_iff.mp hxt).2 (mem_ordinalFunctionTail.mpr ⟨hxκ, hbv⟩)
  have hh := hxall _ (mem_range_of_kpair_mem ((hg _ hvβ _).mpr rfl))
  exact (mem_sdiff_iff.mp hh).2 (mem_functionLevelSet.mpr ⟨hxκ, rfl⟩)

theorem IsUltrafilterOn.identity_unbounded {U κ : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) : IsUnboundedModulo (identity κ) U κ := by
  refine ⟨identity_mem_function κ, ?_⟩
  intro β hβ
  have hsβ := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hβ
  have hsub := hκ.1.transitive _ hsβ
  have hle := cardLE_of_subset hsub
  have ht := hU.small_complement_mem hc hnp hAC hsub
    ⟨hle, fun hh ↦ hκ.2 _ hsβ ⟨hle, hh⟩⟩
  have he : ordinalFunctionTail (identity κ) κ β = κ \ succ β := by
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_ordinalFunctionTail, mem_sdiff_iff]
    constructor
    · rintro ⟨hx, hh⟩
      have hv : (identity κ) ‘ x = x := value_eq_of_kpair_mem (identity_mem_function κ)
        (kpair_mem_identity_iff.mpr ⟨hx, rfl⟩)
      rw [hv] at hh
      exact ⟨hx, (ordinal_not_mem_succ_iff (hκ.1.of_mem hx) (hκ.1.of_mem hβ)).mpr hh⟩
    · rintro ⟨hx, hh⟩
      have hv : (identity κ) ‘ x = x := value_eq_of_kpair_mem (identity_mem_function κ)
        (kpair_mem_identity_iff.mpr ⟨hx, rfl⟩)
      exact ⟨hx, hv.symm ▸ (ordinal_not_mem_succ_iff (hκ.1.of_mem hx) (hκ.1.of_mem hβ)).mp hh⟩
  exact he.symm ▸ ht

end LO.FirstOrder.SetTheory
