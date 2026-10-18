module

public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaHull
public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteExcessApproximation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite equal-outer-mass hull has no positive measurable subset of
its excess. Neither the original set nor the containing hull is required
to be measurable. The excess itself is not asserted to be outer-null. -/
theorem IsOuterMeasureOn.measurable_subset_difference_null_of_same_finite_mass
    {ν X A U D : V} (hν : IsOuterMeasureOn ν X)
    (hUX : U ⊆ X) (hAU : A ⊆ U) (hFinite : ν ‘ A ∈ (reals : V))
    (hSame : ν ‘ U = ν ‘ A) (hD : IsOuterMeasureMeasurable ν X D)
    (hDU : D ⊆ U \ A) : ν ‘ D = realZero := by
  have hUReal : ν ‘ U ∈ (reals : V) := hSame.symm ▸ hFinite
  have hSub : D ⊆ U := fun x hx ↦ (mem_sdiff_iff.mp (hDU x hx)).1
  have hDReal := hν.value_real_of_subset_finite hUX hSub hUReal
  have hDiffSub : U \ D ⊆ U := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffX := subset_trans hDiffSub hUX
  have hDiffReal := hν.value_real_of_subset_finite hUX hDiffSub hUReal
  have hADiff : A ⊆ U \ D := by
    intro x hx
    exact mem_sdiff_iff.mpr ⟨hAU x hx,
      fun hxD ↦ (mem_sdiff_iff.mp (hDU x hxD)).2 hx⟩
  have hDiffSame : ν ‘ (U \ D) = ν ‘ U := by
    apply extendedNonnegativeRealLE_antisymm (hν.2.2.1 _ hDiffX U hUX hDiffSub)
    rw [hSame]
    exact hν.2.2.1 A (subset_trans hAU hUX) _ hDiffX hADiff
  have hSplit := hD.superset_value_eq_add hUX hSub
  rw [extendedNonnegativeRealAdd_eq_realAdd hDReal hDiffReal, hDiffSame] at hSplit
  exact realAdd_right_cancel hDReal realZero_mem_reals hUReal
    (hSplit.symm.trans (realAdd_zero_left hUReal).symm)

/-- Near-optimal mass approximations of one arbitrary finite-outer-mass
set yield an equal-mass hull in the prescribed sigma algebra. Countable
choice selects the approximations indexed by positive rational errors;
no measurability of the original set is assumed. -/
theorem IsOuterMeasureOn.exists_sigmaHull_of_mass_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X) (hAX : A ⊆ X)
    (hFinite : ν ‘ A ∈ (reals : V))
    (hApprox : ∀ ε, realLT realZero ε → ∃ C ∈ S, A ⊆ C ∧
      extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) ε)) :
    ∃ U ∈ S, A ⊆ U ∧ ν ‘ U = ν ‘ A := by
  let P : V := {q ∈ (rationals : V); realLT realZero (realOfRational q)}
  have hPCount : P ≤# (ω : V) :=
    (cardLE_of_subset (show P ⊆ (rationals : V) from sep_subset)).trans rationals_cardEQ_omega.le
  let R : V → V → Prop := fun q C ↦ A ⊆ C ∧
    extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) (realOfRational q))
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation hPCount R hR (by
    intro q hq
    exact hApprox _ (mem_sep_iff.mp hq).2)
  let U : V := intersectionWithin X (range f)
  have hUMem : U ∈ S := hS.intersectionWithin_mem (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hPCount hf)
  have hUX : U ⊆ X := fun x hx ↦ (mem_intersectionWithin.mp hx).1
  have hAU : A ⊆ U := by
    intro x hx
    refine mem_intersectionWithin.mpr ⟨hAX x hx, ?_⟩
    intro C hC
    obtain ⟨q, hqC⟩ := mem_range_iff.mp hC
    have hq : q ∈ P := (mem_of_mem_functions hf hqC).1
    exact (value_eq_of_kpair_mem hf hqC) ▸ (hChosen q hq).1 x hx
  have hBound : ∀ q ∈ P, extendedNonnegativeRealLE (ν ‘ U)
      (extendedNonnegativeRealAdd (ν ‘ A) (realOfRational q)) := by
    intro q hq
    have hC : f ‘ q ∈ S := range_subset_of_mem_function hf _ (value_mem_range hf hq)
    have hCX : f ‘ q ⊆ X := hS.1.subset_space _ hC
    have hSub : U ⊆ f ‘ q := fun x hx ↦
      (mem_intersectionWithin.mp hx).2 _ (value_mem_range hf hq)
    exact extendedNonnegativeRealLE_trans (hν.2.2.1 U hUX _ hCX hSub) (hChosen q hq).2
  have hLE : extendedNonnegativeRealLE (ν ‘ U) (ν ‘ A) := by
    apply extendedNonnegativeRealLE_of_arbitrarily_small_errors hFinite
    intro b hb
    obtain ⟨q, hq, hPos, hLess⟩ := exists_rational_between_reals hb
    exact ⟨realOfRational q, hLess, hBound q (mem_sep_iff.mpr ⟨hq, hPos⟩)⟩
  exact ⟨U, hUMem, hAU, extendedNonnegativeRealLE_antisymm hLE (hν.2.2.1 A hAX U hUX hAU)⟩

/-- The finite mass hull is an envelope against all completed-measurable
subsets of its excess, not merely subsets in the prescribed sigma algebra. -/
theorem IsOuterMeasureOn.exists_sigmaEnvelope_of_mass_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X) (hAX : A ⊆ X)
    (hFinite : ν ‘ A ∈ (reals : V))
    (hApprox : ∀ ε, realLT realZero ε → ∃ C ∈ S, A ⊆ C ∧
      extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) ε)) :
    ∃ U ∈ S, A ⊆ U ∧ ν ‘ U = ν ‘ A ∧
      ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ A → ν ‘ D = realZero := by
  obtain ⟨U, hU, hAU, hSame⟩ :=
    hν.exists_sigmaHull_of_mass_approximation hCC hS hAX hFinite hApprox
  exact ⟨U, hU, hAU, hSame, fun D hD hDU ↦
    hν.measurable_subset_difference_null_of_same_finite_mass
      (hS.1.subset_space U hU) hAU hFinite hSame hD hDU⟩

end LO.FirstOrder.SetTheory
