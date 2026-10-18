module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCountableSubadditivity
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection
public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A sigma algebra is closed under carrier-relative countable intersections,
including the empty family. No selection is required. -/
theorem IsSigmaAlgebraOfSubsetsOn.intersectionWithin_mem {S X H : V}
    (hS : IsSigmaAlgebraOfSubsetsOn S X) (hH : H ⊆ S) (hCount : H ≤# (ω : V)) :
    intersectionWithin X H ∈ S := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction H S
    (fun C ↦ X \ C) (by definability) (fun C hC ↦ hS.1.compl_mem C (hH C hC))
  have hVal : ∀ C ∈ H, g ‘ C = X \ C :=
    fun C hC ↦ value_eq_of_kpair_mem hg ((hGraph C hC _).mpr rfl)
  have hUnion : ⋃ˢ (range g) ∈ S := hS.2 _ (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg)
  have hEq : intersectionWithin X H = X \ ⋃ˢ (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxAll⟩ := mem_intersectionWithin.mp hx
      refine mem_sdiff_iff.mpr ⟨hxX, ?_⟩
      intro hxUnion
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxUnion
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC : C ∈ H := (mem_of_mem_functions hg hCD).1
      have hDC : D = X \ C := (value_eq_of_kpair_mem hg hCD).symm.trans (hVal C hC)
      exact (mem_sdiff_iff.mp (hDC ▸ hxD)).2 (hxAll C hC)
    · intro hx
      obtain ⟨hxX, hxNot⟩ := mem_sdiff_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hxX, ?_⟩
      intro C hC
      by_contra hxC
      apply hxNot
      refine mem_sUnion_iff.mpr ⟨g ‘ C, value_mem_range hg hC, ?_⟩
      rw [hVal C hC]
      exact mem_sdiff_iff.mpr ⟨hxX, hxC⟩
  rw [hEq]
  exact hS.1.compl_mem _ hUnion

/-- Arbitrarily small excess approximations in a sigma algebra yield an
exact outer hull modulo an outer-null set. Countable choice is used only
to select approximations indexed by the positive rational errors. -/
theorem IsOuterMeasureOn.exists_sigmaHull_of_excess_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hApprox : ∀ D, IsOuterMeasureMeasurable ν X D →
      ∀ ε, realLT realZero ε → ∃ C ∈ S, D ⊆ C ∧
        extendedNonnegativeRealLE (ν ‘ (C \ D)) ε)
    (hA : IsOuterMeasureMeasurable ν X A) :
    ∃ U ∈ S, A ⊆ U ∧ ν ‘ (U \ A) = realZero := by
  let P : V := {q ∈ (rationals : V); realLT realZero (realOfRational q)}
  have hPCount : P ≤# (ω : V) :=
    (cardLE_of_subset (show P ⊆ (rationals : V) from sep_subset)).trans rationals_cardEQ_omega.le
  let R : V → V → Prop := fun q C ↦ A ⊆ C ∧
    extendedNonnegativeRealLE (ν ‘ (C \ A)) (realOfRational q)
  have hR : ℒₛₑₜ-relation[V] R := by
    dsimp [R]
    definability
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation hPCount R hR (by
    intro q hq
    exact hApprox A hA _ (mem_sep_iff.mp hq).2)
  let U : V := intersectionWithin X (range f)
  have hUMem : U ∈ S := hS.intersectionWithin_mem (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hPCount hf)
  have hUX : U ⊆ X := fun x hx ↦ (mem_intersectionWithin.mp hx).1
  have hAU : A ⊆ U := by
    intro x hx
    refine mem_intersectionWithin.mpr ⟨hA.1 x hx, ?_⟩
    intro C hC
    obtain ⟨q, hqC⟩ := mem_range_iff.mp hC
    have hq : q ∈ P := (mem_of_mem_functions hf hqC).1
    exact (value_eq_of_kpair_mem hf hqC) ▸ (hChosen q hq).1 x hx
  have hDiffX : U \ A ⊆ X := fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hBound : ∀ q ∈ P,
      extendedNonnegativeRealLE (ν ‘ (U \ A)) (realOfRational q) := by
    intro q hq
    have hC : f ‘ q ∈ S := range_subset_of_mem_function hf _ (value_mem_range hf hq)
    have hCX : f ‘ q \ A ⊆ X :=
      fun x hx ↦ hS.1.subset_space _ hC x (mem_sdiff_iff.mp hx).1
    have hSub : U \ A ⊆ f ‘ q \ A := by
      intro x hx
      obtain ⟨hxU, hxNot⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr
        ⟨(mem_intersectionWithin.mp hxU).2 _ (value_mem_range hf hq), hxNot⟩
    exact extendedNonnegativeRealLE_trans (hν.2.2.1 _ hDiffX _ hCX hSub) (hChosen q hq).2
  have hLE : extendedNonnegativeRealLE (ν ‘ (U \ A)) realZero := by
    apply extendedNonnegativeRealLE_of_arbitrarily_small_errors realZero_mem_reals
    intro b hb
    obtain ⟨q, hq, hPos, hLess⟩ := exists_rational_between_reals hb
    refine ⟨realOfRational q, hLess, ?_⟩
    rw [extendedNonnegativeRealAdd_eq_realAdd realZero_mem_reals hPos.2.1,
      realAdd_zero_left hPos.2.1]
    exact hBound q (mem_sep_iff.mpr ⟨hq, hPos⟩)
  exact ⟨U, hUMem, hAU,
    extendedNonnegativeRealLE_antisymm hLE (zero_extendedNonnegativeRealLE (hν.value_mem hDiffX))⟩

/-- Small-excess approximations give a sigma-algebra null sandwich for
every Caratheodory-measurable set. Approximate the set and its relative
complement by outer hulls; their two null excesses contain the sandwich gap.
The sigma algebra need not be assumed contained in the measurable sets. -/
theorem IsOuterMeasureOn.exists_sigmaNullSandwich_of_excess_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hApprox : ∀ D, IsOuterMeasureMeasurable ν X D →
      ∀ ε, realLT realZero ε → ∃ C ∈ S, D ⊆ C ∧
        extendedNonnegativeRealLE (ν ‘ (C \ D)) ε)
    (hA : IsOuterMeasureMeasurable ν X A) :
    ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  obtain ⟨U, hU, hAU, hUZero⟩ := hν.exists_sigmaHull_of_excess_approximation hCC hS hApprox hA
  obtain ⟨C, hC, hCompC, hCZero⟩ :=
    hν.exists_sigmaHull_of_excess_approximation hCC hS hApprox (hA.complement hν)
  let L : V := X \ C
  have hL : L ∈ S := hS.1.compl_mem C hC
  have hLA : L ⊆ A := by
    intro x hx
    obtain ⟨hxX, hxNot⟩ := mem_sdiff_iff.mp hx
    by_contra hxA
    exact hxNot (hCompC x (mem_sdiff_iff.mpr ⟨hxX, hxA⟩))
  have hUX : U ⊆ X := hS.1.subset_space U hU
  have hUDiff : U \ A ⊆ X := fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hCDiff : C \ (X \ A) ⊆ X :=
    fun x hx ↦ hS.1.subset_space C hC x (mem_sdiff_iff.mp hx).1
  have hGap : U \ L ⊆ (U \ A) ∪ (C \ (X \ A)) := by
    intro x hx
    obtain ⟨hxU, hxNotL⟩ := mem_sdiff_iff.mp hx
    by_cases hxA : x ∈ A
    · have hxC : x ∈ C := by
        by_contra hxNotC
        exact hxNotL (mem_sdiff_iff.mpr ⟨hUX x hxU, hxNotC⟩)
      exact mem_union_iff.mpr (Or.inr
        (mem_sdiff_iff.mpr ⟨hxC, fun hh ↦ (mem_sdiff_iff.mp hh).2 hxA⟩))
    · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxU, hxA⟩))
  have hGapX : U \ L ⊆ X := fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hUnionX : (U \ A) ∪ (C \ (X \ A)) ⊆ X :=
    fun x hx ↦ (mem_union_iff.mp hx).elim (hUDiff x) (hCDiff x)
  have hUnionLE := hν.2.2.2.1 _ hUDiff _ hCDiff
  rw [hUZero, hCZero, extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    at hUnionLE
  refine ⟨L, hL, U, hU, hLA, hAU, ?_⟩
  exact extendedNonnegativeRealLE_antisymm
    (extendedNonnegativeRealLE_trans (hν.2.2.1 _ hGapX _ hUnionX hGap) hUnionLE)
    (zero_extendedNonnegativeRealLE (hν.value_mem hGapX))

end LO.FirstOrder.SetTheory
