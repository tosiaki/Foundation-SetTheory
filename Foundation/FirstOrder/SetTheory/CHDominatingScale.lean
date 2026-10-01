module

public import Foundation.FirstOrder.SetTheory.NatEventualBounds
public import Foundation.FirstOrder.SetTheory.ExactOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.SmallSubsets
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An omega-one enumeration of Baire space yields a dominating scale.
At each stage we dominate both the earlier range and the enumerated function. -/
theorem exists_natDominatingScale_of_enumeration (hAC : HasChoice V) {e : V}
    (he : e ∈ ((ω : V) ^ (ω : V)) ^ hartogs (ω : V))
    (honto : range e = (ω : V) ^ (ω : V)) :
    ∃ F, IsNatDominatingScale F (hartogs (ω : V)) := by
  let M : V := (ω : V) ^ (ω : V)
  let θ : V := hartogs (ω : V)
  let D : V := {H ∈ ℘ M; H ≤# (ω : V)}
  obtain ⟨q, hq, hqs⟩ := hAC.select_definable_relation D M
    (fun H g ↦ ∀ f ∈ H, NatEventuallyLT f g) (by definability) (by
      intro H hH
      obtain ⟨hsub, hc⟩ := mem_sep_iff.mp hH
      exact exists_nat_eventual_strict_bound hAC (mem_power_iff.mp hsub) hc)
  let H : V → V := fun r ↦ insert (e ‘ (domain r)) (range r)
  let Step : V → V := fun r ↦ q ‘ (H r)
  have hSmall (i : V) (hi : i ∈ θ) (r : V) (hr : r ∈ M ^ i) : H r ∈ D := by
    have hev : e ‘ i ∈ M := range_subset_of_mem_function he _ (value_mem_range he hi)
    have hdom := domain_eq_of_mem_function hr
    apply mem_sep_iff.mpr
    constructor
    · apply mem_power_iff.mpr
      intro f hf
      rcases mem_insert.mp hf with hf | hf
      · rw [hf, hdom]
        exact hev
      · exact range_subset_of_mem_function hr f hf
    · dsimp [H]
      exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _))
        ((hAC.range_cardLE hr).trans (cardLE_of_mem_hartogs hi))
  obtain ⟨F, hF, hStep⟩ := exists_exact_bounded_ordinal_recursion Step
    (by dsimp [Step, H]; definability) (hartogs_isOrdinal (ω : V)) (by
      intro i hi r hr
      exact range_subset_of_mem_function hq _ (value_mem_range hq (hSmall i hi r hr)))
  have hStage (i : V) (hi : i ∈ θ) :
      ∀ f ∈ H (F ↾ i), NatEventuallyLT f (F ‘ i) := by
    rw [hStep i hi]
    exact hqs _ (hSmall i hi _ (restrict_mem_function_of_subset hF
      ((hartogs_isOrdinal (ω : V)).transitive _ hi)))
  refine ⟨F, hF, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hF i hi
    have hm : F ‘ i ∈ range (F ↾ j) :=
      (value_eq_of_kpair_mem hF hiy).symm ▸
        mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨hiy, hij⟩)
    obtain ⟨n, hn, hlt⟩ := hStage j hj _ (mem_insert.mpr (Or.inr hm))
    refine ⟨n, hn, fun k hk hnk ↦ ?_⟩
    have hjM := range_subset_of_mem_function hF _ (value_mem_range hF hj)
    exact (IsOrdinal.nat (range_subset_of_mem_function hjM _ (value_mem_range hjM hk))).transitive
      _ (hlt k hk hnk)
  · intro g hg
    obtain ⟨i, hig⟩ := mem_range_iff.mp (honto.symm ▸ hg)
    have hi := (mem_of_mem_functions he hig).1
    have hr := restrict_mem_function_of_subset hF ((hartogs_isOrdinal (ω : V)).transitive _ hi)
    refine ⟨i, hi, hStage i hi g ?_⟩
    apply mem_insert.mpr
    left
    rw [domain_eq_of_mem_function hr]
    exact (value_eq_of_kpair_mem he hig).symm

/-- CH in its bijective form implies an omega-one dominating scale. -/
theorem exists_natDominatingScale_of_CH (hAC : HasChoice V)
    (hCH : (2 : V) ^ (ω : V) ≋ hartogs (ω : V)) :
    ∃ F, IsNatDominatingScale F (hartogs (ω : V)) := by
  have hB : (ω : V) ^ (ω : V) ≋ hartogs (ω : V) :=
    (function_cardEQ_two_pow_of_subset isCardinal_ω (subset_refl _)
      (IsOrdinal.ω.transitive _ two_mem_ω) (subset_refl _)).trans hCH
  obtain ⟨e, he⟩ := hB.symm.exists_bijective
  exact exists_natDominatingScale_of_enumeration hAC he.mem_function he.range_eq

end LO.FirstOrder.SetTheory
