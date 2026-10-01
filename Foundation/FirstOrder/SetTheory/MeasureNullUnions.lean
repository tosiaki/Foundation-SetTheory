module

public import Foundation.FirstOrder.SetTheory.MeasureFiniteAdditivity
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasNonnegativeRealSum.eq_zero_of_terms_zero {a s : V}
    (h : HasNonnegativeRealSum a s) (hz : ∀ n ∈ (ω : V), a ‘ n = realZero) :
    s = realZero := by
  obtain ⟨p, hp, hs⟩ := h.2
  have hv : ∀ n ∈ (ω : V), p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ p ‘ n = realZero) (by unfold realZero; definability)
    · exact hp.2.2.1
    · intro n hn ih
      rw [hp.2.2.2 n hn, ih, hz n hn, realAdd_zero_right realZero_mem_reals]
  apply realLE_antisymm _ h.nonneg
  apply hs.2
  refine ⟨realZero_mem_reals, ?_⟩
  intro z hzR
  obtain ⟨n, hnz⟩ := mem_range_iff.mp hzR
  have hn := (mem_of_mem_functions hp.2.1 hnz).1
  have he := (value_eq_of_kpair_mem hp.2.1 hnz).symm.trans (hv n hn)
  rw [he]
  exact realLE_refl realZero_mem_reals

theorem IsMeasureOn.null_of_subset {μ B X A C : V} (h : IsMeasureOn μ B X)
    (hA : A ∈ B) (hC : C ∈ B) (hCA : C ⊆ A) (hz : μ ‘ A = realZero) :
    μ ‘ C = realZero := by
  apply realLE_antisymm _ (h.nonneg hC)
  simpa only [hz] using h.2.2.2.1 C hC A hA hCA

/-- Disjointization by subtracting the preceding values of a sequence. -/
theorem IsSigmaAlgebraOfSubsetsOn.disjointize {B X f : V}
    (hB : IsSigmaAlgebraOfSubsetsOn B X) (hf : f ∈ B ^ (ω : V)) :
    ∃ g ∈ B ^ (ω : V),
      (∀ n ∈ (ω : V), g ‘ n ⊆ f ‘ n) ∧
      (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) ∧
      ⋃ˢ (range g) = ⋃ˢ (range f) := by
  let D : V → V := fun n ↦ (f ‘ n) \ ⋃ˢ (f “ n)
  have hD : ℒₛₑₜ-function₁[V] D := by dsimp [D]; definability
  have hfB (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hDB : ∀ n ∈ (ω : V), D n ∈ B := by
    intro n hn
    have hr := restrict_mem_function_of_subset hf (IsOrdinal.ω.transitive _ hn)
    have hsmall := range_cardLE_omega_of_mem_function_of_cardLE_omega
      (cardLE_of_subset (IsOrdinal.ω.transitive _ hn)) hr
    exact hB.1.diff_mem (hfB n hn)
      (hB.2 _ (range_subset_of_mem_function hr) hsmall)
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) B D hD hDB
  have hv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = D n :=
    value_eq_of_kpair_mem hg ((hgraph n hn _).mpr rfl)
  have hprior {i j x : V} (hi : i ∈ (ω : V)) (hij : i ∈ j) (hx : x ∈ f ‘ i) :
      x ∈ ⋃ˢ (f “ j) := by
    obtain ⟨y, _, hy⟩ := exists_of_mem_function hf i hi
    have he := value_eq_of_kpair_mem hf hy
    exact mem_sUnion_iff.mpr ⟨y, mem_image_iff.mpr ⟨i, hij, hy⟩, he ▸ hx⟩
  have hsub : ∀ n ∈ (ω : V), g ‘ n ⊆ f ‘ n := by
    intro n hn x hx
    rw [hv n hn] at hx
    exact (mem_sdiff_iff.mp hx).1
  refine ⟨g, hg, hsub, ?_, ?_⟩
  · intro i hi j hj hij
    apply mem_ext_iff.mpr
    intro x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rw [hv i hi] at hxi
    rw [hv j hj] at hxj
    letI := IsOrdinal.nat hi
    letI := IsOrdinal.nat hj
    rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hlt | he | hgt
    · exact (mem_sdiff_iff.mp hxj).2 (hprior hi hlt (mem_sdiff_iff.mp hxi).1)
    · exact hij he
    · exact (mem_sdiff_iff.mp hxi).2 (hprior hj hgt (mem_sdiff_iff.mp hxj).1)
  · apply subset_antisymm
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hg hnA).1
      have he := value_eq_of_kpair_mem hg hnA
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hsub n hn x (he.symm ▸ hxA)⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      have he := value_eq_of_kpair_mem hf hnA
      obtain ⟨i, hiOrd, ⟨hi, hxi⟩, hleast⟩ := exists_least_ordinal_of_exists
        (fun i ↦ i ∈ (ω : V) ∧ x ∈ f ‘ i) (by definability)
        ⟨n, IsOrdinal.nat hn, hn, he.symm ▸ hxA⟩
      refine mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, ?_⟩
      rw [hv i hi]
      apply mem_sdiff_iff.mpr
      refine ⟨hxi, ?_⟩
      intro hxprev
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxprev
      obtain ⟨j, hji, hjC⟩ := mem_image_iff.mp hC
      have hj := (mem_of_mem_functions hf hjC).1
      have hjx : x ∈ f ‘ j := (value_eq_of_kpair_mem hf hjC).symm ▸ hxC
      exact mem_irrefl j (hleast j (IsOrdinal.nat hj) ⟨hj, hjx⟩ j hji)

theorem IsMeasureOn.null_sequence_union {μ B X f : V} (h : IsMeasureOn μ B X)
    (hf : f ∈ B ^ (ω : V)) (hz : ∀ n ∈ (ω : V), μ ‘ (f ‘ n) = realZero) :
    μ ‘ (⋃ˢ (range f)) = realZero := by
  obtain ⟨g, hg, hsub, hdisj, hu⟩ := h.1.disjointize hf
  obtain ⟨a, _, ha, hs⟩ := h.2.2.2.2 g hg hdisj
  rw [← hu]
  apply hs.eq_zero_of_terms_zero
  intro n hn
  rw [ha n hn]
  exact h.null_of_subset
    (range_subset_of_mem_function hf _ (value_mem_range hf hn))
    (range_subset_of_mem_function hg _ (value_mem_range hg hn)) (hsub n hn) (hz n hn)

/-- Countable unions of null measurable sets are null, in ZF. -/
theorem IsMeasureOn.null_countable_union {μ B X H : V} (h : IsMeasureOn μ B X)
    (hH : H ⊆ B) (hsmall : H ≤# (ω : V))
    (hz : ∀ A ∈ H, μ ‘ A = realZero) : μ ‘ (⋃ˢ H) = realZero := by
  by_cases he : H = ∅
  · simpa [he] using h.2.2.1
  obtain ⟨f, hf, hr⟩ := exists_surjection_of_cardLE (ne_empty_iff_isNonempty.mp he) hsmall
  have hfB : f ∈ B ^ (ω : V) := mem_function_of_mem_function_of_subset hf hH
  rw [← hr]
  apply h.null_sequence_union hfB
  intro n hn
  exact hz _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))

end LO.FirstOrder.SetTheory
