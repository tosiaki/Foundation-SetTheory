module

public import Foundation.FirstOrder.SetTheory.FiniteOuterMeasure
public import Foundation.FirstOrder.SetTheory.RealPartialSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable additivity on disjoint Carathéodory measurable pieces. The
union need not yet be known measurable: finite partial sums and outer
subadditivity already determine its mass. -/
theorem IsFiniteOuterMeasureOn.sum_disjoint_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ a ∈ (reals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasNonnegativeRealSum a (μ ‘ (⋃ˢ (range f))) := by
  have hfX : ∀ n ∈ (ω : V), f ‘ n ⊆ X := fun n hn ↦ (hM n hn).1
  obtain ⟨a, ha, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals (fun n ↦ μ ‘ (f ‘ n)) (by definability)
    (fun n hn ↦ hμ.value_real (hfX n hn))
  have hVal : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n) :=
    fun n hn ↦ value_eq_of_kpair_mem ha ((hGraph n hn _).mpr rfl)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ha
  let U : V → V := fun n ↦ {x ∈ X; ∃ i ∈ n, x ∈ f ‘ i}
  have hUDef : ℒₛₑₜ-function₁[V] U := by
    have h : ℒₛₑₜ-relation[V] (fun z n ↦ ∀ x,
      x ∈ z ↔ x ∈ X ∧ ∃ i ∈ n, x ∈ f ‘ i) := by definability
    apply h.of_iff
    intro v
    change v 0 = U (v 1) ↔ _
    simp only [U, mem_ext_iff, mem_sep_iff]
  have hUX : ∀ n, U n ⊆ X := fun n x hx ↦ (mem_sep_iff.mp hx).1
  have hU0 : U 0 = ∅ := by ext x; simp [U, zero_def]
  have hUS : ∀ n ∈ (ω : V), U (succ n) = U n ∪ f ‘ n := by
    intro n hn
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, i, hi, hxi⟩ := mem_sep_iff.mp hx
      rcases mem_succ_iff.mp hi with rfl | hi
      · exact mem_union_iff.mpr (Or.inr hxi)
      · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨hxX, i, hi, hxi⟩))
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · obtain ⟨hxX, i, hi, hxi⟩ := mem_sep_iff.mp hx
        exact mem_sep_iff.mpr ⟨hxX, i, mem_succ_iff.mpr (Or.inr hi), hxi⟩
      · exact mem_sep_iff.mpr ⟨hfX n hn x hx, n, mem_succ_self n, hx⟩
  have hUD : ∀ n ∈ (ω : V), U n ∩ f ‘ n = ∅ := by
    intro n hn
    ext x
    constructor
    · intro hx
      obtain ⟨hxU, hxn⟩ := mem_inter_iff.mp hx
      obtain ⟨_, i, hi, hxi⟩ := mem_sep_iff.mp hxU
      have hiω := IsOrdinal.ω.transitive n hn i hi
      have hine : i ≠ n := fun he ↦ mem_irrefl n (he ▸ hi)
      have hz := mem_inter_iff.mpr ⟨hxi, hxn⟩
      rw [hD i hiω n hn hine] at hz
      exact (not_mem_empty hz).elim
    · intro hx
      exact (not_mem_empty hx).elim
  have hPartial : ∀ n ∈ (ω : V),
      IsCaratheodoryMeasurable μ X (U n) ∧ p ‘ n = μ ‘ (U n) := by
    let P : V → Prop := fun n ↦ IsCaratheodoryMeasurable μ X (U n) ∧ p ‘ n = μ ‘ (U n)
    have hDef : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
    apply naturalNumber_induction (P := P) hDef
    · change IsCaratheodoryMeasurable μ X (U 0) ∧ p ‘ (0 : V) = μ ‘ (U 0)
      rw [hU0]
      exact ⟨hμ.empty_measurable, hp.2.2.1.trans hμ.2.1.symm⟩
    · intro n hn ih
      change IsCaratheodoryMeasurable μ X (U (succ n)) ∧ _
      rw [hUS n hn]
      refine ⟨ih.1.union hμ (hM n hn), ?_⟩
      rw [hp.2.2.2 n hn, ih.2, hVal n hn]
      exact (ih.1.add_disjoint (hfX n hn) (hUD n hn)).symm
  let W := ⋃ˢ (range f)
  have hWX : W ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  have hUW : ∀ n ∈ (ω : V), U n ⊆ W := by
    intro n hn x hx
    obtain ⟨_, i, hi, hxi⟩ := mem_sep_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨f ‘ i,
      value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩
  have hUpper : IsUpperBound (range p) (μ ‘ W) := by
    refine ⟨hμ.value_real hWX, ?_⟩
    intro v hv
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, (hPartial n hn).2]
    exact hμ.2.2.1 (U n) (hUX n) W hWX (hUW n hn)
  have hNonneg : ∀ n ∈ (ω : V), realLE realZero (a ‘ n) := by
    intro n hn
    rw [hVal n hn]
    exact hμ.nonneg (hfX n hn)
  obtain ⟨s, hs⟩ := exists_nonnegativeRealSum_of_bounded hp hNonneg ⟨μ ‘ W, hUpper⟩
  have hsLE : realLE s (μ ‘ W) := by
    obtain ⟨q, hq, hqs⟩ := hs.2
    rw [← hp.unique hq] at hqs
    exact hqs.2 _ hUpper
  have hWS : realLE (μ ‘ W) s := hμ.2.2.2.2 f hf a s ha hVal hs
  have he : s = μ ‘ W := realLE_antisymm hsLE hWS
  exact ⟨a, ha, hVal, he ▸ hs⟩

end LO.FirstOrder.SetTheory
