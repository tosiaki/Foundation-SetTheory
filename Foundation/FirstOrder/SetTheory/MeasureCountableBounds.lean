module

public import Foundation.FirstOrder.SetTheory.RealSeriesComparison
public import Foundation.FirstOrder.SetTheory.MeasureNullUnions
public import Foundation.FirstOrder.SetTheory.MeasureIndexedSubsum

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable subadditivity against any summable upper bounds for the terms. -/
theorem IsMeasureOn.union_le_sum_of_bounds {μ B X f a s : V}
    (h : IsMeasureOn μ B X) (hf : f ∈ B ^ (ω : V))
    (hs : HasNonnegativeRealSum a s)
    (hb : ∀ n ∈ (ω : V), realLE (μ ‘ (f ‘ n)) (a ‘ n)) :
    realLE (μ ‘ (⋃ˢ (range f))) s := by
  obtain ⟨g, hg, hsub, hd, hu⟩ := h.1.disjointize hf
  obtain ⟨b, _, hv, hsum⟩ := h.2.2.2.2 g hg hd
  rw [← hu]
  apply hsum.mono hs
  intro n hn
  rw [hv n hn]
  exact realLE_trans (h.2.2.2.1 _
    (range_subset_of_mem_function hg _ (value_mem_range hg hn)) _
    (range_subset_of_mem_function hf _ (value_mem_range hf hn)) (hsub n hn)) (hb n hn)

/-- Every strict lower bound for a countable union's measure is exceeded
by the measure of some finite initial union. -/
theorem IsMeasureOn.exists_finite_prefix_above {μ X f t : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (ht : realLT t (μ ‘ (⋃ˢ (range f)))) :
    ∃ n ∈ (ω : V), realLT t (μ ‘ (⋃ˢ (f “ n))) := by
  classical
  obtain ⟨g, hg, hsub, hd, hu⟩ := h.1.disjointize hf
  obtain ⟨a, _, hv, _, p, hp, hlub⟩ := h.2.2.2.2 g hg hd
  have hex : ∃ n ∈ (ω : V), realLT t (p ‘ n) := by
    by_contra hn
    have hub : IsUpperBound (range p) t := by
      refine ⟨ht.1, ?_⟩
      intro z hz
      obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
      have hno := (mem_of_mem_functions hp.2.1 hnz).1
      have hzR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hno)
      rw [← value_eq_of_kpair_mem hp.2.1 hnz]
      rcases realLT_trichotomy hzR ht.1 with hh | hh | hh
      · rw [hh]; exact realLE_refl ht.1
      · exact realLE_of_realLT hh
      · exact (hn ⟨n, hno, hh⟩).elim
    have hh := hlub.2 t hub
    rw [hu] at hh
    exact SSubset.irrefl t (realLT_of_realLT_of_realLE ht hh).2.2
  obtain ⟨n, hn, htn⟩ := hex
  have hnω := IsOrdinal.ω.transitive _ hn
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hpn : p ‘ n = μ ‘ (⋃ˢ (g “ n)) :=
    h.partialSum_eq_finite_union hg hv hd hnω hn hid hp (by
      intro m hm
      rw [value_eq_of_kpair_mem (identity_mem_function n) (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)])
  have hUX (e : V) (he : e ∈ (℘ X) ^ (ω : V)) : ⋃ˢ (e “ n) ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (image_subset_of_mem_function he A hA) x hxA
  have hgf : ⋃ˢ (g “ n) ⊆ ⋃ˢ (f “ n) := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨m, hm, hmA⟩ := mem_image_iff.mp hA
    have hmω := hnω m hm
    obtain ⟨C, _, hmC⟩ := exists_of_mem_function hf m hmω
    exact mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr ⟨m, hm, hmC⟩,
      (value_eq_of_kpair_mem hf hmC) ▸ hsub m hmω x
        ((value_eq_of_kpair_mem hg hmA).symm ▸ hxA)⟩
  refine ⟨n, hn, ?_⟩
  rw [hpn] at htn
  exact realLT_of_realLT_of_realLE htn
    (h.2.2.2.1 _ (mem_power_iff.mpr (hUX g hg)) _ (mem_power_iff.mpr (hUX f hf)) hgf)

end LO.FirstOrder.SetTheory
