module

public import Foundation.FirstOrder.SetTheory.MeasureNullIdeal
public import Foundation.FirstOrder.SetTheory.RealSeriesScaling
public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Restrict to A, push along f, and multiply every value by a positive scalar. -/
theorem IsMeasureOn.exists_scaled_pushforward {μ X A Y f r : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hf : f ∈ Y ^ A)
    (hr : realLT realZero r) :
    ∃ m, IsMeasureOn m (℘ Y) Y ∧
      ∀ C ⊆ Y, m ‘ C = realMul r (μ ‘ (filterPreimage f A C)) := by
  have hpre (C : V) : filterPreimage f A C ∈ ℘ X :=
    mem_power_iff.mpr (fun x hx ↦ hA x (mem_filterPreimage.mp hx).1)
  have hval (C : V) : μ ‘ (filterPreimage f A C) ∈ (reals : V) := (h.nonneg (hpre C)).2.1
  obtain ⟨m, hm, hgraph⟩ := graph_exists_mem_function_of_definableFunction (℘ Y) reals
    (fun C ↦ realMul r (μ ‘ (filterPreimage f A C))) (by definability)
    (fun C _ ↦ realMul_mem_reals hr.2.1 (hval C))
  have hmv (C : V) (hC : C ⊆ Y) : m ‘ C = realMul r (μ ‘ (filterPreimage f A C)) :=
    value_eq_of_kpair_mem hm ((hgraph C (mem_power_iff.mpr hC) _).mpr rfl)
  refine ⟨m, ?_, hmv⟩
  refine ⟨powerSet_isSigmaAlgebra Y, hm, ?_, ?_, ?_⟩
  · have he : filterPreimage f A (∅ : V) = ∅ := by ext x; simp
    rw [hmv ∅ (empty_subset Y), he, h.2.2.1, realMul_zero_right]
  · intro C hC D hD hCD
    rw [hmv C (mem_power_iff.mp hC), hmv D (mem_power_iff.mp hD)]
    apply realLE_mul_left_of_pos hr
    apply h.2.2.2.1 _ (hpre C) _ (hpre D)
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_filterPreimage.mp hx
    exact mem_filterPreimage.mpr ⟨hxA, hCD _ hxC⟩
  · intro s hs hdisj
    have hsY (n : V) (hn : n ∈ (ω : V)) : s ‘ n ⊆ Y :=
      mem_power_iff.mp (range_subset_of_mem_function hs _ (value_mem_range hs hn))
    have huY : ⋃ˢ (range s) ⊆ Y := by
      intro y hy
      obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.mp hy
      exact mem_power_iff.mp (range_subset_of_mem_function hs C hC) y hyC
    obtain ⟨g, hg, hggraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ X)
      (fun n ↦ filterPreimage f A (s ‘ n)) (by definability) (fun n _ ↦ hpre (s ‘ n))
    have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = filterPreimage f A (s ‘ n) :=
      value_eq_of_kpair_mem hg ((hggraph n hn _).mpr rfl)
    have hgd : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
      intro i hi j hj hne
      apply mem_ext_iff.mpr
      intro x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
      rw [hgv i hi] at hxi
      rw [hgv j hj] at hxj
      exact not_mem_empty ((hdisj i hi j hj hne) ▸
        mem_inter_iff.mpr ⟨(mem_filterPreimage.mp hxi).2, (mem_filterPreimage.mp hxj).2⟩)
    have hu : ⋃ˢ (range g) = filterPreimage f A (⋃ˢ (range s)) := by
      apply mem_ext_iff.mpr
      intro x
      constructor
      · intro hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
        have hn := (mem_of_mem_functions hg hnC).1
        rw [← value_eq_of_kpair_mem hg hnC, hgv n hn] at hxC
        obtain ⟨hxA, hxs⟩ := mem_filterPreimage.mp hxC
        exact mem_filterPreimage.mpr ⟨hxA, mem_sUnion_iff.mpr ⟨s ‘ n, value_mem_range hs hn, hxs⟩⟩
      · intro hx
        obtain ⟨hxA, hxs⟩ := mem_filterPreimage.mp hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxs
        obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
        have hn := (mem_of_mem_functions hs hnC).1
        refine mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, ?_⟩
        rw [hgv n hn]
        exact mem_filterPreimage.mpr ⟨hxA, (value_eq_of_kpair_mem hs hnC).symm ▸ hxC⟩
    obtain ⟨a, ha, hav, hsum⟩ := h.2.2.2.2 g hg hgd
    obtain ⟨b, hb, hbgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
      (fun n ↦ realMul r (a ‘ n)) (by definability)
      (fun n hn ↦ realMul_mem_reals hr.2.1 (range_subset_of_mem_function ha _ (value_mem_range ha hn)))
    have hbv (n : V) (hn : n ∈ (ω : V)) : b ‘ n = realMul r (a ‘ n) :=
      value_eq_of_kpair_mem hb ((hbgraph n hn _).mpr rfl)
    refine ⟨b, hb, ?_, ?_⟩
    · intro n hn
      rw [hbv n hn, hav n hn, hgv n hn, hmv _ (hsY n hn)]
    · rw [hmv _ huY, ← hu]
      exact hsum.scale hr hb hbv

/-- A positive restricted mass can be normalized to one after transport.
Null singleton fibers give a singleton-null probability measure. -/
theorem IsMeasureOn.nontrivial_probability_pushforward {μ X A Y f : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero)
    (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, μ ‘ (filterPreimage f A {y}) = realZero) :
    HasNontrivialProbabilityMeasure Y := by
  have hμA := (h.nonneg (mem_power_iff.mpr hA)).2.1
  have hposA := (h.positive_iff_ne_zero (mem_power_iff.mpr hA)).mpr hpos
  obtain ⟨m, hm, hmv⟩ := h.exists_scaled_pushforward hA hf (realInv_pos hposA)
  have htop : filterPreimage f A Y = A := by
    ext x
    simp only [mem_filterPreimage]
    exact ⟨And.left, fun hx ↦ ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  refine ⟨m, ⟨hm, ?_⟩, hm, ?_⟩
  · rw [hmv Y (subset_refl Y), htop]
    exact realMul_inv_left hμA hpos
  · intro y hy
    have hs : ({y} : V) ⊆ Y := fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hy
    refine ⟨mem_power_iff.mpr hs, ?_⟩
    rw [hmv _ hs, hfib y hy, realMul_zero_right]

end LO.FirstOrder.SetTheory
