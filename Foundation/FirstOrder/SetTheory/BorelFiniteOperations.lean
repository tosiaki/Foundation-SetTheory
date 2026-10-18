module

public import Foundation.FirstOrder.SetTheory.MetricBorelHierarchy
public import Foundation.FirstOrder.SetTheory.BorelHierarchyClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem pairFamily_countable (A B : V) : ({A} ∪ {B} : V) ≤# (ω : V) := by
  obtain ⟨n, hn, he⟩ := (IsFinite.singleton A).union (IsFinite.singleton B)
  exact he.le.trans (cardLE_of_subset ((inferInstance : IsOrdinal (ω : V)).transitive _ hn))

theorem IsTopologicalSpace.borelSigma_union (hCC : HasCountableChoice V)
    {T α A B : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hA : A ∈ borelSigma T α) (hB : B ∈ borelSigma T α) :
    A ∪ B ∈ borelSigma T α := by
  have hSub : ({A} ∪ {B} : V) ⊆ borelSigma T α := by
    intro C hC
    rcases mem_union_iff.mp hC with h | h
    · exact (mem_singleton_iff.mp h).symm ▸ hA
    · exact (mem_singleton_iff.mp h).symm ▸ hB
  have he : ⋃ˢ ({A} ∪ {B} : V) = A ∪ B := by
    ext x
    simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
    constructor
    · rintro ⟨C, rfl | rfl, hx⟩ <;> tauto
    · rintro (hx | hx)
      · exact ⟨A, Or.inl rfl, hx⟩
      · exact ⟨B, Or.inr rfl, hx⟩
  exact he ▸ hT.borelSigma_sUnion hCC hα hSub (pairFamily_countable A B)

theorem IsTopologicalSpace.borelPi_inter (hCC : HasCountableChoice V)
    {T α A B : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hA : A ∈ borelPi T α) (hB : B ∈ borelPi T α) : A ∩ B ∈ borelPi T α := by
  have hSub : ({A} ∪ {B} : V) ⊆ borelPi T α := by
    intro C hC
    rcases mem_union_iff.mp hC with h | h
    · exact (mem_singleton_iff.mp h).symm ▸ hA
    · exact (mem_singleton_iff.mp h).symm ▸ hB
  have he : intersectionWithin (Topology.space T) ({A} ∪ {B}) = A ∩ B := by
    ext x
    constructor
    · intro hx
      have hh := (mem_intersectionWithin.mp hx).2
      exact mem_inter_iff.mpr ⟨hh A (by simp), hh B (by simp)⟩
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_inter_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨(mem_borelPi.mp hA).1 x hxA, ?_⟩
      intro C hC
      rcases mem_union_iff.mp hC with h | h
      · exact (mem_singleton_iff.mp h).symm ▸ hxA
      · exact (mem_singleton_iff.mp h).symm ▸ hxB
  exact he ▸ hT.borelPi_intersectionWithin hCC hα hSub (pairFamily_countable A B)

/-- Distribute a binary intersection over the two countable union witnesses.
Nesting puts each pair of earlier Pi sets into their larger common level. -/
theorem IsTopologicalSpace.borelSigma_inter_of_open_subset_first
    (hCC : HasCountableChoice V) {T α A B : V} (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅)) (hα : IsOrdinal α)
    (hA : A ∈ borelSigma T α) (hB : B ∈ borelSigma T α) : A ∩ B ∈ borelSigma T α := by
  by_cases hz : α = ∅
  · rw [hz, borelSigma_zero] at hA hB ⊢
    exact hT.inter_mem hA hB
  obtain ⟨hAX, K, hKc, hAK, hK⟩ := (mem_borelSigma_of_nonzero hα hz).mp hA
  obtain ⟨_, L, hLc, hBL, hL⟩ := (mem_borelSigma_of_nonzero hα hz).mp hB
  have hProd : K ×ˢ L ≤# (ω : V) := (hKc.prod hLc).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (K ×ˢ L) (℘ (Topology.space T)) (fun p ↦ kpair.π₁ p ∩ kpair.π₂ p)
    (Language.DefinableFunction₂.comp (F := Inter.inter)
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))) (by
        intro p hp
        obtain ⟨C, hC, D, _, rfl⟩ := mem_prod_iff.mp hp
        obtain ⟨β, _, hCp⟩ := hK C hC
        apply mem_power_iff.mpr
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
          (show C ∩ D ⊆ Topology.space T from
            fun x hx ↦ (mem_borelPi.mp hCp).1 x (mem_inter_iff.mp hx).1))
  have hEq : A ∩ B = ⋃ˢ range g := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_inter_iff.mp hx
      rw [hAK] at hxA
      rw [hBL] at hxB
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxA
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxB
      have hp := kpair_mem_iff.mpr ⟨hC, hD⟩
      have hm : ⟨⟨C, D⟩ₖ, C ∩ D⟩ₖ ∈ g :=
        (hGraph _ hp _).mpr (by simp)
      exact mem_sUnion_iff.mpr ⟨C ∩ D, mem_range_of_kpair_mem hm, mem_inter_iff.mpr ⟨hxC, hxD⟩⟩
    · intro hx
      obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hx
      obtain ⟨p, hpE⟩ := mem_range_iff.mp hE
      have hp := (mem_of_mem_functions hg hpE).1
      obtain ⟨C, hC, D, hD, rfl⟩ := mem_prod_iff.mp hp
      have he : E = C ∩ D := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        (hGraph _ (kpair_mem_iff.mpr ⟨hC, hD⟩) E).mp hpE
      obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp (he ▸ hxE)
      rw [hAK, hBL]
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨C, hC, hxC⟩, mem_sUnion_iff.mpr ⟨D, hD, hxD⟩⟩
  apply (mem_borelSigma_of_nonzero hα hz).mpr
  refine ⟨fun x hx ↦ hAX x (mem_inter_iff.mp hx).1, range g,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hProd hg, hEq, ?_⟩
  intro E hE
  obtain ⟨p, hpE⟩ := mem_range_iff.mp hE
  obtain ⟨C, hC, D, hD, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions hg hpE).1
  have he : E = C ∩ D := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
    (hGraph _ (kpair_mem_iff.mpr ⟨hC, hD⟩) E).mp hpE
  obtain ⟨β, hβ, hCp⟩ := hK C hC
  obtain ⟨γ, hγ, hDp⟩ := hL D hD
  letI := hα.of_mem hβ
  letI := hα.of_mem hγ
  rw [he]
  rcases IsOrdinal.subset_or_supset β γ with hle | hle
  · exact ⟨γ, hγ, hT.borelPi_inter hCC (hα.of_mem hγ)
      (borelPi_mono_of_open_subset_first hOpen (hα.of_mem hβ) (hα.of_mem hγ) hle C hCp) hDp⟩
  · exact ⟨β, hβ, hT.borelPi_inter hCC (hα.of_mem hβ) hCp
      (borelPi_mono_of_open_subset_first hOpen (hα.of_mem hγ) (hα.of_mem hβ) hle D hDp)⟩

theorem IsTopologicalSpace.borelPi_union_of_open_subset_first
    (hCC : HasCountableChoice V) {T α A B : V} (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅)) (hα : IsOrdinal α)
    (hA : A ∈ borelPi T α) (hB : B ∈ borelPi T α) : A ∪ B ∈ borelPi T α := by
  obtain ⟨hAX, hAc⟩ := mem_borelPi.mp hA
  obtain ⟨hBX, hBc⟩ := mem_borelPi.mp hB
  have hh := hT.borelSigma_inter_of_open_subset_first hCC hOpen hα hAc hBc
  have he : Topology.space T \ (A ∪ B) =
      (Topology.space T \ A) ∩ (Topology.space T \ B) := by
    ext x
    simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
    tauto
  refine mem_borelPi.mpr ⟨?_, he.symm ▸ hh⟩
  intro x hx
  exact (mem_union_iff.mp hx).elim (hAX x) (hBX x)

theorem IsPolishMetricOn.borelSigma_inter (hCC : HasCountableChoice V)
    {d X α A B : V} (hd : IsPolishMetricOn d X) (hα : IsOrdinal α)
    (hA : A ∈ borelSigma (metricTopologicalSpace d X) α)
    (hB : B ∈ borelSigma (metricTopologicalSpace d X) α) :
    A ∩ B ∈ borelSigma (metricTopologicalSpace d X) α :=
  (metricTopologicalSpace_isTopologicalSpace hd.isMetricOn).borelSigma_inter_of_open_subset_first
    hCC (hd.isMetricOn.open_subset_borelSigma_first hd.secondCountable) hα hA hB

theorem IsPolishMetricOn.borelPi_union (hCC : HasCountableChoice V)
    {d X α A B : V} (hd : IsPolishMetricOn d X) (hα : IsOrdinal α)
    (hA : A ∈ borelPi (metricTopologicalSpace d X) α)
    (hB : B ∈ borelPi (metricTopologicalSpace d X) α) :
    A ∪ B ∈ borelPi (metricTopologicalSpace d X) α :=
  (metricTopologicalSpace_isTopologicalSpace hd.isMetricOn).borelPi_union_of_open_subset_first
    hCC (hd.isMetricOn.open_subset_borelSigma_first hd.secondCountable) hα hA hB

end LO.FirstOrder.SetTheory
