module

public import Foundation.FirstOrder.SetTheory.OuterMeasureDisjointUnion
public import Foundation.FirstOrder.SetTheory.MeasureFiniteAdditivity
public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Disjointification proves closure under arbitrary sequential unions.
All choices of pieces are explicit set differences, so ZF suffices. -/
theorem IsFiniteOuterMeasureOn.sequenceUnion_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n)) :
    IsCaratheodoryMeasurable μ X (⋃ˢ (range f)) := by
  let D : V → V := fun n ↦ (f ‘ n) \ subsetSequencePartialUnion X f n
  have hDX : ∀ n ∈ (ω : V), D n ⊆ X :=
    fun n hn x hx ↦ (hM n hn).1 x (mem_sdiff_iff.mp hx).1
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) D (by dsimp [D]; definability)
    (fun n hn ↦ mem_power_iff.mpr (hDX n hn))
  have hVal : ∀ n ∈ (ω : V), g ‘ n = D n :=
    fun n hn ↦ value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  have hGM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (g ‘ n) := by
    intro n hn
    rw [hVal n hn]
    exact mem_caratheodoryMeasurableSets.mp
      (hμ.measurableSets_isAlgebra.diff_mem
        (mem_caratheodoryMeasurableSets.mpr (hM n hn))
        (mem_caratheodoryMeasurableSets.mpr (hμ.partialUnion_measurable hM n hn)))
  have hGD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
    intro i hi j hj hij
    have hLess : ∀ u ∈ (ω : V), ∀ v ∈ (ω : V), u ∈ v → D u ∩ D v = ∅ := by
      intro u hu v hv huv
      ext x
      constructor
      · intro hx
        obtain ⟨hxu, hxv⟩ := mem_inter_iff.mp hx
        obtain ⟨hxu, _⟩ := mem_sdiff_iff.mp hxu
        obtain ⟨_, hxNot⟩ := mem_sdiff_iff.mp hxv
        exact (hxNot (mem_subsetSequencePartialUnion.mpr
          ⟨(hM u hu).1 x hxu, u, huv, hxu⟩)).elim
      · intro hx
        exact (not_mem_empty hx).elim
    rw [hVal i hi, hVal j hj]
    letI : IsOrdinal i := IsOrdinal.of_mem hi
    letI : IsOrdinal j := IsOrdinal.of_mem hj
    rcases IsOrdinal.ω.trichotomy i hi j hj with h | h | h
    · exact hLess i hi j hj h
    · exact (hij h).elim
    · rw [inter_comm]
      exact hLess j hj i hi h
  have hFinite : ∀ n ∈ (ω : V),
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n := by
    apply naturalNumber_induction (fun n ↦
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n) (by definability)
    · simp only [subsetSequencePartialUnion_zero]
    · intro n hn ih
      rw [subsetSequencePartialUnion_succ (hM n hn).1,
        subsetSequencePartialUnion_succ (hGM n hn).1, hVal n hn, ← ih]
      ext x
      simp only [D, mem_union_iff, mem_sdiff_iff]
      tauto
  have hUnion : ⋃ˢ (range f) = ⋃ˢ (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnA).symm ▸ hxA
      have hxU := mem_subsetSequencePartialUnion.mpr
        ⟨(hM n hn).1 x hxn, n, mem_succ_self n, hxn⟩
      rw [hFinite _ (ω_succ_closed hn)] at hxU
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
      exact mem_sUnion_iff.mpr ⟨g ‘ i,
        value_mem_range hg (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hi), hxi⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hg hnA).1
      have hxn : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hnA).symm ▸ hxA
      rw [hVal n hn] at hxn
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, (mem_sdiff_iff.mp hxn).1⟩
  rw [hUnion]
  exact hμ.disjointUnion_measurable hg hGM hGD

/-- The Carathéodory sets form a sigma algebra, with countability expressed
by an injection into omega rather than a supplied enumeration. -/
theorem IsFiniteOuterMeasureOn.measurableSets_isSigmaAlgebra {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) :
    IsSigmaAlgebraOfSubsetsOn (caratheodoryMeasurableSets μ X) X := by
  refine ⟨hμ.measurableSets_isAlgebra, ?_⟩
  intro H hH hCount
  obtain ⟨e, he, hei⟩ := hCount
  let F : V → V := fun n ↦ ⋃ˢ {A ∈ H; e ‘ A = n}
  have hFDef : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z n ↦ ∀ x,
      x ∈ z ↔ ∃ A ∈ H, e ‘ A = n ∧ x ∈ A) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    simp only [F, mem_ext_iff, mem_sUnion_iff, mem_sep_iff]
    constructor
    · intro h x
      rw [h]
      constructor
      · rintro ⟨A, ⟨hA, hn⟩, hx⟩
        exact ⟨A, hA, hn, hx⟩
      · rintro ⟨A, hA, hn, hx⟩
        exact ⟨A, ⟨hA, hn⟩, hx⟩
    · intro h x
      constructor
      · intro hx
        obtain ⟨A, hA, hn, hxA⟩ := (h x).mp hx
        exact ⟨A, ⟨hA, hn⟩, hxA⟩
      · rintro ⟨A, ⟨hA, hn⟩, hx⟩
        exact (h x).mpr ⟨A, hA, hn, hx⟩
  have hFX : ∀ n, F n ⊆ X := by
    intro n x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_caratheodoryMeasurableSets.mp (hH A (mem_sep_iff.mp hA).1)).1 x hxA
  have hFM : ∀ n, IsCaratheodoryMeasurable μ X (F n) := by
    intro n
    classical
    by_cases hExists : ∃ A ∈ H, e ‘ A = n
    · obtain ⟨A, hA, hAn⟩ := hExists
      have hEq : F n = A := by
        ext x
        constructor
        · intro hx
          obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
          obtain ⟨hCH, hCn⟩ := mem_sep_iff.mp hC
          have hCA := function_injective_value he hei hCH hA (hCn.trans hAn.symm)
          exact hCA ▸ hxC
        · intro hx
          exact mem_sUnion_iff.mpr ⟨A, mem_sep_iff.mpr ⟨hA, hAn⟩, hx⟩
      rw [hEq]
      exact mem_caratheodoryMeasurableSets.mp (hH A hA)
    · have hEq : F n = ∅ := by
        ext x
        constructor
        · intro hx
          obtain ⟨A, hA, _⟩ := mem_sUnion_iff.mp hx
          exact (hExists ⟨A, (mem_sep_iff.mp hA).1, (mem_sep_iff.mp hA).2⟩).elim
        · intro hx
          exact (not_mem_empty hx).elim
      rw [hEq]
      exact hμ.empty_measurable
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) F hFDef (fun n _ ↦ mem_power_iff.mpr (hFX n))
  have hVal : ∀ n ∈ (ω : V), f ‘ n = F n :=
    fun n hn ↦ value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  have hUnion : ⋃ˢ (range f) = ⋃ˢ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
      have hn := (mem_of_mem_functions hf hnC).1
      rw [← value_eq_of_kpair_mem hf hnC, hVal n hn] at hxC
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxC
      exact mem_sUnion_iff.mpr ⟨A, (mem_sep_iff.mp hA).1, hxA⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      have hn := range_subset_of_mem_function he _ (value_mem_range he hA)
      apply mem_sUnion_iff.mpr
      refine ⟨f ‘ (e ‘ A), value_mem_range hf hn, ?_⟩
      rw [hVal _ hn]
      exact mem_sUnion_iff.mpr ⟨A, mem_sep_iff.mpr ⟨hA, rfl⟩, hxA⟩
  apply mem_caratheodoryMeasurableSets.mpr
  rw [← hUnion]
  exact hμ.sequenceUnion_measurable hf (fun n hn ↦ by rw [hVal n hn]; exact hFM n)

/-- Restricting the outer measure to its measurable sets gives a measure. -/
theorem IsFiniteOuterMeasureOn.exists_inducedMeasure {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) :
    ∃ ν, IsMeasureOn ν (caratheodoryMeasurableSets μ X) X ∧
      ∀ A ∈ caratheodoryMeasurableSets μ X, ν ‘ A = μ ‘ A := by
  let B := caratheodoryMeasurableSets μ X
  have hB := hμ.measurableSets_isSigmaAlgebra
  obtain ⟨ν, hν, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    B reals (fun A ↦ μ ‘ A) (by definability)
    (fun A hA ↦ hμ.value_real (hB.1.subset_space A hA))
  have hVal : ∀ A ∈ B, ν ‘ A = μ ‘ A :=
    fun A hA ↦ value_eq_of_kpair_mem hν ((hGraph A hA _).mpr rfl)
  refine ⟨ν, ⟨hB, hν, ?_, ?_, ?_⟩, hVal⟩
  · rw [hVal ∅ hB.1.empty_mem]
    exact hμ.2.1
  · intro A hA C hC hAC
    rw [hVal A hA, hVal C hC]
    exact hμ.2.2.1 A (hB.1.subset_space A hA) C (hB.1.subset_space C hC) hAC
  · intro f hf hDisjoint
    have hBP : B ⊆ ℘ X := fun A hA ↦ mem_power_iff.mpr (hB.1.subset_space A hA)
    have hfP := mem_function_of_mem_function_of_subset hf hBP
    obtain ⟨a, ha, hA, hSum⟩ := hμ.sum_disjoint_measurable hfP
      (fun n hn ↦ mem_caratheodoryMeasurableSets.mp
        (range_subset_of_mem_function hf _ (value_mem_range hf hn))) hDisjoint
    have hUnion : ⋃ˢ (range f) ∈ B := hB.2 (range f)
      (range_subset_of_mem_function hf)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hf)
    refine ⟨a, ha, ?_, ?_⟩
    · intro n hn
      rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]
      exact hA n hn
    · rwa [hVal _ hUnion]

end LO.FirstOrder.SetTheory
