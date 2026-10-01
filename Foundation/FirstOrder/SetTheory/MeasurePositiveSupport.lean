module

public import Foundation.FirstOrder.SetTheory.CountableDisjointFamily
public import Foundation.FirstOrder.SetTheory.MeasureIndexedSubsum

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def measurePositiveSupport (μ f I : V) : V :=
  {i ∈ I; μ ‘ (f ‘ i) ≠ realZero}

@[simp] theorem mem_measurePositiveSupport {μ f I i : V} :
    i ∈ measurePositiveSupport μ f I ↔ i ∈ I ∧ μ ‘ (f ‘ i) ≠ realZero := mem_sep_iff

instance measurePositiveSupport.definable : ℒₛₑₜ-function₃[V] measurePositiveSupport := by
  have hh : ℒₛₑₜ-relation₄[V] (fun P μ f I ↦ ∀ i, i ∈ P ↔ i ∈ I ∧ μ ‘ (f ‘ i) ≠ realZero) := by
    unfold realZero; definability
  apply hh.of_iff
  intro v
  change v 0 = measurePositiveSupport (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_measurePositiveSupport]

/-- Positive support of a well-orderable disjoint family is countable in ZF.
The proof uses disjoint rational gaps in the cumulative masses, rather than
choice from a countable family of finite sets. -/
theorem IsMeasureOn.positiveSupport_countable {μ X I f θ : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hθ : IsOrdinal θ) (hI : I ≤# θ) : measurePositiveSupport μ f I ≤# (ω : V) := by
  obtain ⟨e, he, hei⟩ := hI
  let P := measurePositiveSupport μ f I
  let U : V → V := fun i ↦ {x ∈ X; ∃ j ∈ I, e ‘ j ∈ e ‘ i ∧ x ∈ f ‘ j}
  have hUd : ℒₛₑₜ-function₁[V] U := by
    have hh : ℒₛₑₜ-relation[V] (fun z i ↦ ∀ x, x ∈ z ↔ x ∈ X ∧ ∃ j ∈ I, e ‘ j ∈ e ‘ i ∧ x ∈ f ‘ j) := by definability
    apply hh.of_iff
    intro v
    change v 0 = U (v 1) ↔ _
    simp only [U, mem_ext_iff, mem_sep_iff]
  have hUX (i : V) : U i ⊆ X := fun x hx ↦ (mem_sep_iff.mp hx).1
  have hfX (i : V) (hi : i ∈ I) : f ‘ i ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hVX (i : V) (hi : i ∈ I) : U i ∪ f ‘ i ⊆ X := by
    intro x hx
    exact (mem_union_iff.mp hx).elim (hUX i x) (hfX i hi x)
  have hmass (A : V) (hA : A ⊆ X) : μ ‘ A ∈ (reals : V) :=
    range_subset_of_mem_function h.2.1 _ (value_mem_range h.2.1 (mem_power_iff.mpr hA))
  have hdis (i : V) (hi : i ∈ I) : U i ∩ f ‘ i = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxu, hxi⟩ := mem_inter_iff.mp hx
      obtain ⟨_, j, hj, hji, hxj⟩ := mem_sep_iff.mp hxu
      have hne : j ≠ i := by rintro rfl; exact mem_irrefl _ hji
      have hz := mem_inter_iff.mpr ⟨hxj, hxi⟩
      rw [hd j hj i hi hne] at hz
      exact (not_mem_empty hz).elim
    · intro hx; exact (not_mem_empty hx).elim
  have hinc (i : V) (hi : i ∈ P) : realLT (μ ‘ (U i)) (μ ‘ (U i ∪ f ‘ i)) := by
    obtain ⟨hiI, hip⟩ := mem_measurePositiveSupport.mp hi
    have hp := (h.positive_iff_ne_zero (mem_power_iff.mpr (hfX i hiI))).mpr hip
    have ha := realLT_add_left (hmass _ (hUX i)) hp
    rw [realAdd_zero_right (hmass _ (hUX i))] at ha
    rw [h.add_disjoint (mem_power_iff.mpr (hUX i)) (mem_power_iff.mpr (hfX i hiI)) (hdis i hiI)]
    exact ha
  have hstep (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ I) (hij : e ‘ i ∈ e ‘ j) :
      μ ‘ (U i ∪ f ‘ i) ⊆ μ ‘ (U j) := by
    apply (h.2.2.2.1 _ (mem_power_iff.mpr (hVX i hi)) _ (mem_power_iff.mpr (hUX j)) ?_).2.2
    intro x hx
    refine mem_sep_iff.mpr ⟨hVX i hi x hx, ?_⟩
    rcases mem_union_iff.mp hx with hx | hx
    · obtain ⟨_, k, hk, hki, hxk⟩ := mem_sep_iff.mp hx
      have hej : IsOrdinal (e ‘ j) := hθ.of_mem (range_subset_of_mem_function he _ (value_mem_range he hj))
      exact ⟨k, hk, hej.transitive _ hij _ hki, hxk⟩
    · exact ⟨i, hi, hij, hx⟩
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction P (℘ (rationals : V))
    (fun i ↦ μ ‘ (U i ∪ f ‘ i) \ μ ‘ (U i)) (by definability) (by
      intro i hi
      apply mem_power_iff.mpr
      intro q hq
      exact subset_rationals_of_mem_reals (hinc i hi).2.1 q (mem_sdiff_iff.mp hq).1)
  have hv (i : V) (hi : i ∈ P) : g ‘ i = μ ‘ (U i ∪ f ‘ i) \ μ ‘ (U i) :=
    value_eq_of_kpair_mem hg ((hgraph i hi _).mpr rfl)
  apply countable_index_of_disjoint_nonempty rationals_cardEQ_omega.le hg
  · intro i hi
    obtain ⟨q, hq, hqn⟩ := SSubset.exists_not_mem (hinc i hi).2.2
    exact ⟨q, (hv i hi).symm ▸ mem_sdiff_iff.mpr ⟨hq, hqn⟩⟩
  · intro i hi j hj hij
    have hiI := (mem_measurePositiveSupport.mp hi).1
    have hjI := (mem_measurePositiveSupport.mp hj).1
    have heiθ := range_subset_of_mem_function he _ (value_mem_range he hiI)
    have hejθ := range_subset_of_mem_function he _ (value_mem_range he hjI)
    letI := hθ.of_mem heiθ
    letI := hθ.of_mem hejθ
    apply mem_ext_iff.mpr
    intro q
    constructor
    · intro hq
      obtain ⟨hqi, hqj⟩ := mem_inter_iff.mp hq
      rw [hv i hi] at hqi
      rw [hv j hj] at hqj
      obtain ⟨hqi, hqin⟩ := mem_sdiff_iff.mp hqi
      obtain ⟨hqj, hqjn⟩ := mem_sdiff_iff.mp hqj
      rcases IsOrdinal.mem_trichotomy (α := e ‘ i) (β := e ‘ j) with hlt | heq | hgt
      · exact (hqjn (hstep i hiI j hjI hlt q hqi)).elim
      · exact (hij (function_injective_value he hei hiI hjI heq)).elim
      · exact (hqin (hstep j hjI i hiI hgt q hqj)).elim
    · intro hq; exact (not_mem_empty hq).elim

end LO.FirstOrder.SetTheory
