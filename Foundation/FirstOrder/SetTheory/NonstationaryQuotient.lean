module

public import Foundation.FirstOrder.SetTheory.NonstationaryBounds
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace IsPowerSetBooleanAlgebraOn
variable {κ j m c π Q J M C Z O : V}
variable (h : IsPowerSetBooleanAlgebraOn κ j m c)
  (hπ : IsBooleanHomomorphism π (℘ κ) Q j m c ∅ κ J M C Z O)
  (hQ : IsBooleanAlgebraOn Q J M C Z O) (hOnto : range π = Q)
  (hKer : booleanKernel π (℘ κ) Z = nonstationaryIdeal κ)
include h hπ hQ hOnto hKer

theorem nonstationary_diagonal_bounds (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    {D : V} (hD : D ∈ (℘ κ) ^ κ) :
    IsBooleanJoin Q M C Z (π “ (range D)) (π ‘ (diagonalUnion D κ)) ∧
    IsBooleanMeet Q M C Z (π “ (range D)) (π ‘ (diagonalIntersection D κ)) := by
  have hd (i : V) (hi : i ∈ κ) : D ‘ i ∈ ℘ κ :=
    range_subset_of_mem_function hD _ (value_mem_range hD hi)
  have hu : diagonalUnion D κ ∈ ℘ κ := mem_power_iff.mpr (fun x hx ↦ (mem_diagonalUnion.mp hx).1)
  have hm : diagonalIntersection D κ ∈ ℘ κ := mem_power_iff.mpr (fun x hx ↦ (mem_diagonalIntersection.mp hx).1)
  have hImage (i : V) (hi : i ∈ κ) : π ‘ (D ‘ i) ∈ π “ (range D) := by
    obtain ⟨y, hy, _⟩ := exists_unique_of_mem_function hπ.mem_function _ (hd i hi)
    exact mem_image_iff.mpr ⟨D ‘ i, value_mem_range hD hi,
      (value_eq_of_kpair_mem hπ.mem_function hy).symm ▸ hy⟩
  constructor
  · refine ⟨⟨hπ.value_mem hu, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
      obtain ⟨i, hi, he⟩ := function_range_preimage hD ha
      have hey := value_eq_of_kpair_mem hπ.mem_function hay
      rw [← hey, ← he]
      exact (h.quotient_order_iff hπ hQ hKer (hd i hi) hu).mpr
        (diagonalUnion_upper_mod_nonstationary hκ hω hi (mem_power_iff.mp (hd i hi)))
    · intro y hy
      obtain ⟨b, hb, he⟩ := function_range_preimage hπ.mem_function (hOnto.symm ▸ hy.1)
      rw [← he]
      apply (h.quotient_order_iff hπ hQ hKer hu hb).mpr
      apply diagonalUnion_least_mod_nonstationary hAC hκ hreg hω
      intro i hi
      apply (h.quotient_order_iff hπ hQ hKer (hd i hi) hb).mp
      rw [he]
      exact hy.2 _ (hImage i hi)
  · refine ⟨⟨hπ.value_mem hm, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
      obtain ⟨i, hi, he⟩ := function_range_preimage hD ha
      have hey := value_eq_of_kpair_mem hπ.mem_function hay
      rw [← hey, ← he]
      exact (h.quotient_order_iff hπ hQ hKer hm (hd i hi)).mpr
        (diagonalIntersection_lower_mod_nonstationary hκ hω hi)
    · intro y hy
      obtain ⟨b, hb, he⟩ := function_range_preimage hπ.mem_function (hOnto.symm ▸ hy.1)
      rw [← he]
      apply (h.quotient_order_iff hπ hQ hKer hb hm).mpr
      apply diagonalIntersection_greatest_mod_nonstationary hAC hκ hreg hω (mem_power_iff.mp hb)
      intro i hi
      apply (h.quotient_order_iff hπ hQ hKer hb (hd i hi)).mp
      rw [he]
      exact hy.2 _ (hImage i hi)

theorem nonstationary_quotient_successorComplete (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteBooleanAlgebraOn Q J M C Z O (hartogs κ) := by
  refine ⟨hQ, fun H hH hSmall ↦ ?_⟩
  obtain ⟨A, hA, hAsmall, hImage⟩ := hAC.exists_small_preimage hπ.mem_function hOnto hH hSmall
  by_cases he : A = ∅
  · have hHe : H = ∅ := by
      apply mem_ext
      intro y
      constructor
      · intro hy
        obtain ⟨a, ha, _⟩ := mem_image_iff.mp (hImage.symm ▸ hy)
        exact (not_mem_empty (he ▸ ha)).elim
      · intro hy
        exact (not_mem_empty hy).elim
    rw [hHe]
    exact ⟨⟨Z, hQ.booleanJoin_empty⟩, ⟨O, hQ.booleanMeet_empty⟩⟩
  · obtain ⟨D, hD, hRange⟩ := exists_surjection_of_cardLE (ne_empty_iff_isNonempty.mp he)
      ((cardLT_hartogs_iff_cardLE_of_isCardinal hκ).mp hAsmall)
    have hd := mem_function_of_mem_function_of_subset hD hA
    obtain ⟨hu, hm⟩ := h.nonstationary_diagonal_bounds hπ hQ hOnto hKer hAC hκ hreg hω hd
    rw [hRange, hImage] at hu hm
    exact ⟨⟨_, hu⟩, ⟨_, hm⟩⟩

end IsPowerSetBooleanAlgebraOn

/-- P(κ)/NSκ is κ⁺-complete. Its finite operations are induced by the set
operations, and unions/intersections represent all bounds of size below κ.
The larger κ-sized bounds are represented by diagonal operations. -/
theorem nonstationaryQuotient_exists (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    ∃ j m c, IsPowerSetBooleanAlgebraOn κ j m c ∧
      let I := nonstationaryIdeal κ
      let R := booleanIdealRelation I (℘ κ) j m c
      let Q := booleanQuotient I (℘ κ) j m c
      ∃ J M C π,
        IsCardinalCompleteBooleanAlgebraOn Q J M C (eqClass R (℘ κ) ∅) (eqClass R (℘ κ) κ) (hartogs κ) ∧
        IsBooleanHomomorphism π (℘ κ) Q j m c ∅ κ J M C (eqClass R (℘ κ) ∅) (eqClass R (℘ κ) κ) ∧
        range π = Q ∧ (∀ A ∈ ℘ κ, π ‘ A = eqClass R (℘ κ) A) ∧
        booleanKernel π (℘ κ) (eqClass R (℘ κ) ∅) = I ∧
        ∀ H, H ⊆ ℘ κ → H <# κ →
          IsBooleanJoin Q M C (eqClass R (℘ κ) ∅) (π “ H) (π ‘ (⋃ˢ H)) ∧
          IsBooleanMeet Q M C (eqClass R (℘ κ) ∅) (π “ H) (π ‘ (intersectionWithin κ H)) := by
  obtain ⟨j, m, c, h⟩ := exists_powerSetBooleanAlgebra ⟨(ω : V), hω⟩
  have hI := nonstationaryIdeal_isCardinalComplete hAC hκ hreg hω
  have hBI := h.cardinalCompleteIdeal hI
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer⟩ := h.algebra.quotient_exists hBI.1
  refine ⟨j, m, c, h, J, M, C, π,
    h.nonstationary_quotient_successorComplete hπ hQ hOnto hKer hAC hκ hreg hω,
    hπ, hOnto, hVal, hKer, ?_⟩
  intro H hH hSmall
  exact ⟨hπ.preserves_small_join h.algebra hQ hOnto hκ (hKer.symm ▸ hBI) hH hSmall
      (h.algebra.set_union_isJoin (powerSet_isCompleteAlgebraOfSubsets κ) h.meet_eq hH),
    hπ.preserves_small_meet h.algebra hQ hOnto hκ (hKer.symm ▸ hBI) hH hSmall
      (h.algebra.set_intersection_isMeet (powerSet_isCompleteAlgebraOfSubsets κ) h.meet_eq hH)⟩

end LO.FirstOrder.SetTheory
