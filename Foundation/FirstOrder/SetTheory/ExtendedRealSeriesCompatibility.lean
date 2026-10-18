module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeSeries
public import Foundation.FirstOrder.SetTheory.RealSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem mem_extendedSequence_of_nonnegative {a : V}
    (ha : a ∈ (reals : V) ^ (ω : V))
    (hn : ∀ n ∈ (ω : V), realLE realZero (a ‘ n)) :
    a ∈ (extendedNonnegativeReals : V) ^ (ω : V) := by
  apply mem_function.intro
  · intro z hz
    obtain ⟨n, hnω, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function ha z hz)
    have hnv := value_eq_of_kpair_mem ha hz
    exact kpair_mem_iff.mpr ⟨hnω, mem_extendedNonnegativeReals.mpr
      (Or.inr (hnv ▸ hn n hnω))⟩
  · exact exists_unique_of_mem_function ha

theorem HasNonnegativeRealSum.to_extended {a s : V} (hs : HasNonnegativeRealSum a s) :
    HasExtendedNonnegativeSum a s := by
  obtain ⟨hNonneg, p, hp, hSup⟩ := hs
  have hpNonneg : ∀ n ∈ (ω : V), realLE realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ realLE realZero (p ‘ n)) (by unfold realZero; definability)
    · rw [hp.2.2.1]
      exact realLE_refl realZero_mem_reals
    · intro n hn ih
      rw [hp.2.2.2 n hn]
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      have hh := realLE_trans (realLE_add_right ih realZero_mem_reals)
        (realLE_add_left hpR (hNonneg n hn))
      simpa only [realAdd_zero_right realZero_mem_reals] using hh
  have haE := mem_extendedSequence_of_nonnegative hp.1 hNonneg
  have hpE := mem_extendedSequence_of_nonnegative hp.2.1 hpNonneg
  have hsNonneg : realLE realZero s := by
    simpa only [hp.2.2.1] using hSup.1.2 _ (value_mem_range hp.2.1 zero_mem_ω)
  have hsE := mem_extendedNonnegativeReals.mpr (Or.inr hsNonneg)
  refine ⟨p, ⟨haE, hpE, hp.2.2.1, ?_⟩, ⟨⟨hsE, ?_⟩, ?_⟩⟩
  · intro n hn
    rw [extendedNonnegativeRealAdd_eq_realAdd
      (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
      (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
    exact hp.2.2.2 n hn
  · intro v hv
    exact ⟨range_subset_of_mem_function hpE v hv, hsE, (hSup.1.2 v hv).2.2⟩
  · intro u hu
    rcases mem_extendedNonnegativeReals.mp hu.1 with rfl | huFinite
    · exact extendedNonnegativeRealLE_infinity hsE
    · have hUpper : IsUpperBound (range p) u :=
        ⟨huFinite.2.1, fun x hx ↦ (hu.2 x hx).to_realLE huFinite.2.1⟩
      exact ⟨hsE, hu.1, (hSup.2 u hUpper).2.2⟩

end LO.FirstOrder.SetTheory
