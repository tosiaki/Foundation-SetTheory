module

public import Foundation.FirstOrder.SetTheory.TransitiveSetRegularity
public import Foundation.FirstOrder.SetTheory.InaccessibleSentence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭]

/-- Full powerset closure makes the strong-limit property absolute. The
power-set formulation does not assume power sets are already cardinals. -/
theorem isStrongLimitCardinal_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (hω : (ω : V) ∈ U) (κ : U) :
    IsStrongLimitCardinal κ ↔ IsStrongLimitCardinal κ.val := by
  rw [isStrongLimitCardinal_iff_power, isStrongLimitCardinal_iff_power]
  have hw := transitiveSubtype_omega_val hU hω
  have hωsub : (ω : U) ⊆ κ ↔ (ω : V) ⊆ κ.val := by
    simpa only [hw] using subset_subtype_iff hU (ω : U) κ
  constructor
  · rintro ⟨hc, hi, hp⟩
    refine ⟨(isCardinal_subtype_iff hU hPow κ).mp hc, hωsub.mp hi, ?_⟩
    intro μ hμ hm
    let m : U := ⟨μ, hU κ.val κ.property μ hμ⟩
    have hs := hp m hμ ((isCardinal_subtype_iff hU hPow m).mpr hm)
    have hs' := (cardLT_subtype_iff hU hPow (℘ m) κ).mp hs
    simpa only [transitiveSubtype_power_val hU hPow m] using hs'
  · rintro ⟨hc, hi, hp⟩
    refine ⟨(isCardinal_subtype_iff hU hPow κ).mpr hc, hωsub.mpr hi, ?_⟩
    intro μ hμ hm
    apply (cardLT_subtype_iff hU hPow (℘ μ) κ).mpr
    simpa only [transitiveSubtype_power_val hU hPow μ] using
      hp μ.val hμ ((isCardinal_subtype_iff hU hPow μ).mp hm)

/-- Inaccessibility is absolute for transitive full-powerset Zermelo models
containing the ambient omega. This is not a blanket Delta-zero assertion. -/
theorem isInaccessible_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (hω : (ω : V) ∈ U) (κ : U) :
    IsInaccessible κ ↔ IsInaccessible κ.val := by
  have hs := isStrongLimitCardinal_subtype_iff hU hPow hω κ
  have hw := transitiveSubtype_omega_val hU hω
  constructor
  · intro hi
    have ht := hs.mp hi.1
    refine ⟨ht, (isRegular_subtype_iff hU hPow κ
      (isLimitOrdinal_of_isCardinal_of_ω_subset ht.1 ht.2.1)).mp hi.2.1, ?_⟩
    intro he
    exact hi.2.2 (Subtype.ext (he.trans hw.symm))
  · intro hi
    refine ⟨hs.mpr hi.1, (isRegular_subtype_iff hU hPow κ
      (isLimitOrdinal_of_isCardinal_of_ω_subset hi.1.1 hi.1.2.1)).mpr hi.2.1, ?_⟩
    intro he
    exact hi.2.2 ((congrArg Subtype.val he).trans hw)

end LO.FirstOrder.SetTheory
