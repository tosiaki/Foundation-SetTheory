module

public import Foundation.FirstOrder.SetTheory.IndexedRealSums
public import Foundation.FirstOrder.SetTheory.MeasureFiniteAdditivity
public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite partial sum along an enumeration is the measure of the finite
union. This also makes the finite-sum representation independent of order. -/
theorem IsMeasureOn.partialSum_eq_finite_union {μ X I f a J n e t p : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hJI : J ⊆ I) (hn : n ∈ (ω : V)) (he : Bijective e n J)
    (hp : IsRealPartialSumSequence t p) (ht : ∀ m ∈ n, t ‘ m = a ‘ (e ‘ m)) :
    p ‘ n = μ ‘ (⋃ˢ (f “ J)) := by
  let U : V → V := fun m ↦ {x ∈ X; ∃ k ∈ m, x ∈ f ‘ (e ‘ k)}
  have hUdef : ℒₛₑₜ-function₁[V] U := by
    have hh : ℒₛₑₜ-relation[V] (fun z m ↦ ∀ x, x ∈ z ↔ x ∈ X ∧ ∃ k ∈ m, x ∈ f ‘ (e ‘ k)) := by definability
    apply hh.of_iff
    intro v
    change v 0 = U (v 1) ↔ _
    simp only [U, mem_ext_iff, mem_sep_iff]
  have hUX (m : V) : U m ⊆ X := fun x hx ↦ (mem_sep_iff.mp hx).1
  have heI (k : V) (hk : k ∈ n) : e ‘ k ∈ I := hJI _
    (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hk))
  have hfX (k : V) (hk : k ∈ n) : f ‘ (e ‘ k) ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hf _ (value_mem_range hf (heI k hk)))
  have hU0 : U 0 = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨_, k, hk, _⟩ := mem_sep_iff.mp hx
      exact (not_mem_empty hk).elim
    · intro hx; exact (not_mem_empty hx).elim
  have hUs (m : V) (hm : m ∈ n) : U (succ m) = U m ∪ f ‘ (e ‘ m) := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxX, k, hk, hxk⟩ := mem_sep_iff.mp hx
      rcases mem_succ_iff.mp hk with rfl | hk
      · exact mem_union_iff.mpr (Or.inr hxk)
      · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨hxX, k, hk, hxk⟩))
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · obtain ⟨hxX, k, hk, hxk⟩ := mem_sep_iff.mp hx
        exact mem_sep_iff.mpr ⟨hxX, k, mem_succ_iff.mpr (Or.inr hk), hxk⟩
      · exact mem_sep_iff.mpr ⟨hfX m hm x hx, m, mem_succ_self m, hx⟩
  have hv : ∀ m ∈ (ω : V), m ⊆ n → p ‘ m = μ ‘ (U m) := by
    apply naturalNumber_induction (fun m ↦ m ⊆ n → p ‘ m = μ ‘ (U m)) (by definability)
    · intro _
      rw [hp.2.2.1, hU0, h.2.2.1]
    · intro m hm ih hmn
      have hmN : m ∈ n := hmn m (mem_succ_self m)
      have hmSub : m ⊆ n := fun k hk ↦ hmn k (mem_succ_iff.mpr (Or.inr hk))
      have hdis : U m ∩ f ‘ (e ‘ m) = ∅ := by
        apply mem_ext_iff.mpr
        intro x
        constructor
        · intro hx
          obtain ⟨hxU, hxm⟩ := mem_inter_iff.mp hx
          obtain ⟨_, k, hk, hxk⟩ := mem_sep_iff.mp hxU
          have hne : e ‘ k ≠ e ‘ m := by
            intro heq
            have hkm := function_injective_value he.mem_function he.injective (hmSub k hk) hmN heq
            exact mem_irrefl m (hkm ▸ hk)
          have hx0 := mem_inter_iff.mpr ⟨hxk, hxm⟩
          rw [hd _ (heI k (hmSub k hk)) _ (heI m hmN) hne] at hx0
          exact (not_mem_empty hx0).elim
        · intro hx; exact (not_mem_empty hx).elim
      rw [hp.2.2.2 m hm, ih hmSub, ht m hmN, ha _ (heI m hmN), hUs m hmN]
      exact (h.add_disjoint (mem_power_iff.mpr (hUX m)) (mem_power_iff.mpr (hfX m hmN)) hdis).symm
  rw [hv n hn (subset_refl n)]
  have hu : U n = ⋃ˢ (f “ J) := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨_, k, hk, hxk⟩ := mem_sep_iff.mp hx
      have hek := range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hk)
      obtain ⟨D, _, hpD⟩ := exists_of_mem_function hf _ (hJI _ hek)
      have hvD := value_eq_of_kpair_mem hf hpD
      exact mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨_, hek, hpD⟩, hvD ▸ hxk⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      obtain ⟨k, hki⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hi)
      have hk := (mem_of_mem_functions he.mem_function hki).1
      have hki' := value_eq_of_kpair_mem he.mem_function hki
      have hiD' := value_eq_of_kpair_mem hf hiD
      have hxk : x ∈ f ‘ (e ‘ k) := hki'.symm ▸ (hiD'.symm ▸ hxD)
      exact mem_sep_iff.mpr ⟨hfX k hk x hxk, k, hk, hxk⟩
  rw [hu]

/-- Every finite subsum is bounded by the mass of a containing set. -/
theorem IsMeasureOn.finiteIndexedSubsum_le {μ X I f a s C : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hC : C ⊆ X) (hcover : ∀ i ∈ I, f ‘ i ⊆ C)
    (hs : IsFiniteIndexedRealSubsum a I s) : realLE s (μ ‘ C) := by
  obtain ⟨J, hJI, n, hn, e, he, t, p, hp, ht, rfl⟩ := hs
  rw [h.partialSum_eq_finite_union hf ha hd hJI hn he hp ht]
  have hsub : ⋃ˢ (f “ J) ⊆ C := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact hcover i (hJI i hi) x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  exact h.2.2.2.1 _ (mem_power_iff.mpr (subset_trans hsub hC)) _ (mem_power_iff.mpr hC) hsub

/-- Every finite union in a disjoint family realizes a finite indexed subsum. -/
theorem IsMeasureOn.finite_union_mem_subsums {μ X I f a J : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : a ∈ (reals : V) ^ I) (hav : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hJI : J ⊆ I) (hJ : IsFinite J) : μ ‘ (⋃ˢ (f “ J)) ∈ finiteRealSubsums a I := by
  classical
  obtain ⟨n, hn, hJn⟩ := hJ
  obtain ⟨e, he⟩ := hJn.symm.exists_bijective
  let T : V → V := fun m ↦ if m ∈ n then a ‘ (e ‘ m) else realZero
  have hTd : ℒₛₑₜ-function₁[V] T := by
    have hh : ℒₛₑₜ-relation[V] (fun z m ↦ (m ∈ n ∧ z = a ‘ (e ‘ m)) ∨ (m ∉ n ∧ z = realZero)) := by
      unfold realZero; definability
    apply hh.of_iff
    intro v
    change v 0 = T (v 1) ↔ _
    dsimp [T]
    split_ifs <;> simp_all
  obtain ⟨t, ht, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals T hTd (by
    intro m hm
    dsimp [T]
    split_ifs with hmn
    · exact range_subset_of_mem_function ha _ (value_mem_range ha
        (hJI _ (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hmn))))
    · exact realZero_mem_reals)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ht
  have hval : ∀ m ∈ n, t ‘ m = a ‘ (e ‘ m) := by
    intro m hm
    have hmω := IsOrdinal.ω.transitive _ hn _ hm
    have hv := value_eq_of_kpair_mem ht ((hgraph m hmω _).mpr rfl)
    simpa [T, hm] using hv
  have heq := h.partialSum_eq_finite_union hf hav hd hJI hn he hp hval
  rw [← heq]
  exact mem_finiteRealSubsums.mpr ⟨range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn),
    J, hJI, n, hn, e, he, t, p, hp, hval, rfl⟩

/-- Arbitrary disjoint families in a finite measure space have a real-valued
indexed sum, even before identifying that sum with the mass of their union. -/
theorem IsMeasureOn.exists_indexedRealSum {μ X I f a : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : a ∈ (reals : V) ^ I) (hav : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ s, HasIndexedRealSum a I s := by
  have hb : IsBoundedAbove (finiteRealSubsums a I) := by
    refine ⟨μ ‘ X, ?_, ?_⟩
    · exact range_subset_of_mem_function h.2.1 _ (value_mem_range h.2.1 (mem_power_iff.mpr (subset_refl X)))
    · intro s hs
      exact h.finiteIndexedSubsum_le hf hav hd (subset_refl X)
        (fun i hi ↦ mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
        (mem_finiteRealSubsums.mp hs).2
  obtain ⟨s, hs⟩ := exists_isLeastUpperBound_of_exists_mem_of_boundedAbove
    ⟨realZero, zero_mem_finiteRealSubsums a I⟩ hb
  exact ⟨s, ha, hs⟩

/-- Countable additivity expressed using the new supremum-of-finite-subsums
definition, rather than the original sequential definition. -/
theorem IsMeasureOn.indexedSum_sequence_union {μ X f : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hd : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ a, a ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ (ω : V), a ‘ i = μ ‘ (f ‘ i)) ∧
      HasIndexedRealSum a ω (μ ‘ (⋃ˢ (range f))) := by
  obtain ⟨a, ha, hav, hseq⟩ := h.2.2.2.2 f hf hd
  obtain ⟨s, hs⟩ := h.exists_indexedRealSum hf ha hav hd
  have hcover : ∀ i ∈ (ω : V), f ‘ i ⊆ ⋃ˢ (range f) :=
    fun i hi x hx ↦ mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hx⟩
  have hUX : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  have hle : realLE s (μ ‘ (⋃ˢ (range f))) := by
    apply hs.2.2
    refine ⟨range_subset_of_mem_function h.2.1 _
      (value_mem_range h.2.1 (mem_power_iff.mpr hUX)), ?_⟩
    intro r hr
    exact h.finiteIndexedSubsum_le hf hav hd hUX hcover (mem_finiteRealSubsums.mp hr).2
  have he : s = μ ‘ (⋃ˢ (range f)) := realLE_antisymm hle (hseq.le_indexedRealSum hs)
  exact ⟨a, ha, hav, he ▸ hs⟩

end LO.FirstOrder.SetTheory
