module

public import Foundation.FirstOrder.SetTheory.MeasureIndexedSubsum
public import Foundation.FirstOrder.SetTheory.MeasureNullUnions
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A countable subfamily's union has mass at most the indexed sum of the
whole disjoint family. Repeated terms in a countable enumeration are removed
by the existing least-index disjointization. -/
theorem IsMeasureOn.countable_subfamily_le_sum {μ X I f a s J : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (hav : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hs : HasIndexedRealSum a I s) (hJI : J ⊆ I) (hJ : J ≤# (ω : V)) :
    realLE (μ ‘ (⋃ˢ (f “ J))) s := by
  classical
  by_cases hne : IsNonempty J
  swap
  · have hJ0 : J = ∅ := mem_ext_iff.mpr (fun x ↦ by
      constructor
      · intro hx; exact (hne ⟨x, hx⟩).elim
      · intro hx; exact (not_mem_empty hx).elim)
    have hu : ⋃ˢ (f “ J) = ∅ := by
      apply mem_ext_iff.mpr
      intro x
      constructor
      · intro hx
        obtain ⟨D, hD, _⟩ := mem_sUnion_iff.mp hx
        obtain ⟨i, hi, _⟩ := mem_image_iff.mp hD
        exact (not_mem_empty (hJ0 ▸ hi)).elim
      · intro hx; exact (not_mem_empty hx).elim
    rw [hu, h.2.2.1]
    exact hs.nonneg
  obtain ⟨e, he, her⟩ := exists_surjection_of_cardLE hne hJ
  have hei (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ I :=
    hJI _ (range_subset_of_mem_function he _ (value_mem_range he hn))
  obtain ⟨b, hb, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ X)
    (fun n ↦ f ‘ (e ‘ n)) (by definability)
    (fun n hn ↦ range_subset_of_mem_function hf _ (value_mem_range hf (hei n hn)))
  have hv (n : V) (hn : n ∈ (ω : V)) : b ‘ n = f ‘ (e ‘ n) :=
    value_eq_of_kpair_mem hb ((hgraph n hn _).mpr rfl)
  have hu : ⋃ˢ (range b) = ⋃ˢ (f “ J) := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hb hnD).1
      have hDval := (value_eq_of_kpair_mem hb hnD).symm.trans (hv n hn)
      obtain ⟨C, _, hiC⟩ := exists_of_mem_function hf _ (hei n hn)
      have hCval := value_eq_of_kpair_mem hf hiC
      exact mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr
        ⟨_, range_subset_of_mem_function he _ (value_mem_range he hn), hiC⟩, (hDval.trans hCval) ▸ hxD⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      obtain ⟨n, hni⟩ := mem_range_iff.mp (her.symm ▸ hi)
      have hn := (mem_of_mem_functions he hni).1
      refine mem_sUnion_iff.mpr ⟨b ‘ n, value_mem_range hb hn, ?_⟩
      rw [hv n hn, value_eq_of_kpair_mem he hni, value_eq_of_kpair_mem hf hiD]
      exact hxD
  obtain ⟨g, hg, hgb, hgd, hgu⟩ := h.1.disjointize hb
  obtain ⟨c, hc, hcv, _, p, hp, hlub⟩ := h.2.2.2.2 g hg hgd
  rw [← hu, ← hgu]
  apply hlub.2
  refine ⟨hs.2.1.1, ?_⟩
  intro r hr
  obtain ⟨n, hnr⟩ := mem_range_iff.mp hr
  have hn := (mem_of_mem_functions hp.2.1 hnr).1
  have hnω : n ⊆ (ω : V) := IsOrdinal.ω.transitive _ hn
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hpn : p ‘ n = μ ‘ (⋃ˢ (g “ n)) := h.partialSum_eq_finite_union hg hcv hgd hnω hn hid hp (by
    intro m hm
    rw [value_eq_of_kpair_mem (identity_mem_function n) (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)])
  have hEn : (e “ n) ⊆ I := subset_trans (image_subset_of_mem_function he) hJI
  have hfin : IsFinite (e “ n) := (IsFinite.of_mem_ω hn).image_of_mem_function he hnω
  have hsub : ⋃ˢ (g “ n) ⊆ ⋃ˢ (f “ (e “ n)) := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨m, hm, hmD⟩ := mem_image_iff.mp hD
    have hmω := hnω m hm
    have hxb := hgb m hmω x ((value_eq_of_kpair_mem hg hmD).symm ▸ hxD)
    rw [hv m hmω] at hxb
    obtain ⟨i, _, hmi⟩ := exists_of_mem_function he m hmω
    have hmi' := value_eq_of_kpair_mem he hmi
    obtain ⟨C, _, hiC⟩ := exists_of_mem_function hf _ (hei m hmω)
    have hC := value_eq_of_kpair_mem hf hiC
    refine mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr ⟨e ‘ m, ?_, hiC⟩, hC ▸ hxb⟩
    exact hmi'.symm ▸ mem_image_iff.mpr ⟨m, hm, hmi⟩
  have hbigX : ⋃ˢ (f “ (e “ n)) ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (image_subset_of_mem_function hf D hD) x hxD
  have hle := h.2.2.2.1 _ (mem_power_iff.mpr (subset_trans hsub hbigX)) _
    (mem_power_iff.mpr hbigX) hsub
  have hle' := hs.2.1.2 _ (h.finite_union_mem_subsums hf hs.1 hav hd hEn hfin)
  rw [← hpn, value_eq_of_kpair_mem hp.2.1 hnr] at hle
  exact realLE_trans hle hle'

end LO.FirstOrder.SetTheory
