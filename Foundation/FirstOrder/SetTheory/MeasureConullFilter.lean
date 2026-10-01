module

public import Foundation.FirstOrder.SetTheory.MeasureNullUnions
public import Foundation.FirstOrder.SetTheory.FilterCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Sets containing almost all of A, viewed as subsets of X. -/
noncomputable def measureConullFilter (μ X A : V) : V :=
  {C ∈ ℘ X; μ ‘ (A \ C) = realZero}

@[simp] theorem mem_measureConullFilter {μ X A C : V} :
    C ∈ measureConullFilter μ X A ↔ C ⊆ X ∧ μ ‘ (A \ C) = realZero := by
  simp only [measureConullFilter, mem_sep_iff, mem_power_iff]

instance measureConullFilter.definable : ℒₛₑₜ-function₃[V] measureConullFilter := by
  have hd : ℒₛₑₜ-relation₄[V] (fun F μ X A ↦ ∀ C,
      C ∈ F ↔ C ⊆ X ∧ μ ‘ (A \ C) = realZero) := by unfold realZero; definability
  apply hd.of_iff
  intro v
  change v 0 = measureConullFilter (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_measureConullFilter]

theorem IsMeasureOn.null_union {μ B X C D : V} (h : IsMeasureOn μ B X)
    (hC : C ∈ B) (hD : D ∈ B) (hzC : μ ‘ C = realZero) (hzD : μ ‘ D = realZero) :
    μ ‘ (C ∪ D) = realZero := by
  have hm := h.1.1.diff_mem hD hC
  have hsub : D \ C ⊆ D := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hz := h.null_of_subset hD hm hsub hzD
  have hd : C ∩ (D \ C) = ∅ := by ext x; simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]; tauto
  have hu : C ∪ (D \ C) = C ∪ D := by ext x; simp only [mem_union_iff, mem_sdiff_iff]; tauto
  have he := h.add_disjoint hC hm hd
  simpa only [hu, hzC, hz, realAdd_zero_right realZero_mem_reals] using he

/-- Almost-full-measure subsets of a positive set form a sigma-complete filter. -/
theorem IsMeasureOn.conullFilter_sigmaComplete {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero) :
    IsSigmaCompleteFilterOn (measureConullFilter μ X A) X := by
  have hdiff (C : V) : A \ C ∈ ℘ X :=
    mem_power_iff.mpr (fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1)
  have hfilter : IsFilterOn (measureConullFilter μ X A) X := by
    constructor
    · intro C hC; exact (mem_measureConullFilter.mp hC).1
    · apply mem_measureConullFilter.mpr
      have he : A \ X = ∅ := by
        ext x
        have hh := hA x
        simp only [mem_sdiff_iff, not_mem_empty]
        tauto
      exact ⟨subset_refl _, he.symm ▸ h.2.2.1⟩
    · intro he
      have hz := (mem_measureConullFilter.mp he).2
      have hh : A \ (∅ : V) = A := by ext x; simp
      exact hpos (hh ▸ hz)
    · intro C hC D hD
      obtain ⟨hCX, hzC⟩ := mem_measureConullFilter.mp hC
      obtain ⟨hDX, hzD⟩ := mem_measureConullFilter.mp hD
      apply mem_measureConullFilter.mpr
      refine ⟨fun x hx ↦ hCX x (mem_inter_iff.mp hx).1, ?_⟩
      have he : A \ (C ∩ D) = (A \ C) ∪ (A \ D) := by
        ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
      rw [he]
      exact h.null_union (hdiff C) (hdiff D) hzC hzD
    · intro C hC D hCD hDX
      apply mem_measureConullFilter.mpr
      refine ⟨hDX, h.null_of_subset (hdiff C) (hdiff D) ?_ (mem_measureConullFilter.mp hC).2⟩
      intro x hx
      obtain ⟨hxA, hxD⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr ⟨hxA, fun hxC ↦ hxD (hCD x hxC)⟩
  refine ⟨hfilter, ?_⟩
  intro H hH hsmall
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction H (℘ X)
    (fun C ↦ A \ C) (by definability) (fun C _ ↦ hdiff C)
  have hv (C : V) (hC : C ∈ H) : f ‘ C = A \ C :=
    value_eq_of_kpair_mem hf ((hg C hC _).mpr rfl)
  have hz : ∀ D ∈ range f, μ ‘ D = realZero := by
    intro D hD
    obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
    have hC := (mem_of_mem_functions hf hCD).1
    have he := (value_eq_of_kpair_mem hf hCD).symm.trans (hv C hC)
    rw [he]
    exact (mem_measureConullFilter.mp (hH C hC)).2
  have hu : ⋃ˢ (range f) = A \ intersectionWithin X H := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hf hCD).1
      have he := (value_eq_of_kpair_mem hf hCD).symm.trans (hv C hC)
      rw [he] at hxD
      obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hxD
      exact mem_sdiff_iff.mpr ⟨hxA, fun hh ↦ hxC ((mem_intersectionWithin.mp hh).2 C hC)⟩
    · intro hx
      obtain ⟨hxA, hxI⟩ := mem_sdiff_iff.mp hx
      have hn : ¬ ∀ C ∈ H, x ∈ C := fun hh ↦ hxI (mem_intersectionWithin.mpr ⟨hA x hxA, hh⟩)
      push_neg at hn
      obtain ⟨C, hC, hxC⟩ := hn
      refine mem_sUnion_iff.mpr ⟨f ‘ C, value_mem_range hf hC, ?_⟩
      rw [hv C hC]
      exact mem_sdiff_iff.mpr ⟨hxA, hxC⟩
  apply mem_measureConullFilter.mpr
  refine ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1, ?_⟩
  rw [← hu]
  exact h.null_countable_union (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hsmall hf) hz

theorem IsMeasureOn.conull_iff_full_inter {μ X A C : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) :
    μ ‘ (A \ C) = realZero ↔ μ ‘ (C ∩ A) = μ ‘ A := by
  have hi : C ∩ A ∈ ℘ X := mem_power_iff.mpr (fun x hx ↦ hA x (mem_inter_iff.mp hx).2)
  have hd : A \ C ∈ ℘ X := mem_power_iff.mpr (fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1)
  have hu : (C ∩ A) ∪ (A \ C) = A := by
    ext x; simp only [mem_inter_iff, mem_union_iff, mem_sdiff_iff]; tauto
  have hdisj : (C ∩ A) ∩ (A \ C) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]; tauto
  have he := h.add_disjoint hi hd hdisj
  rw [hu] at he
  have hiR := (h.nonneg hi).2.1
  constructor
  · intro hz
    rw [hz, realAdd_zero_right hiR] at he
    exact he.symm
  · intro hf
    apply realAdd_left_cancel (h.nonneg hd).2.1 realZero_mem_reals hiR
    rw [← he, realAdd_zero_right hiR, hf]

/-- A measure atom yields an ultrafilter on the whole space. -/
theorem IsMeasureOn.atom_conull_ultrafilter {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (ha : IsMeasureAtom μ (℘ X) A) :
    IsUltrafilterOn (measureConullFilter μ X A) X ∧
      IsSigmaCompleteFilterOn (measureConullFilter μ X A) X := by
  have hAX := mem_power_iff.mp ha.1
  have hs := h.conullFilter_sigmaComplete hAX ha.2.1
  refine ⟨⟨hs.1, ?_⟩, hs⟩
  intro C hCX
  have hCA : C ∩ A ⊆ A := fun x hx ↦ (mem_inter_iff.mp hx).2
  rcases ha.2.2 (C ∩ A) (mem_power_iff.mpr (subset_trans hCA hAX)) hCA with hz | hf
  · right
    apply mem_measureConullFilter.mpr
    have he : A \ (X \ C) = C ∩ A := by
      ext x
      have hh := hAX x
      simp only [mem_sdiff_iff, mem_inter_iff]
      tauto
    exact ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, he.symm ▸ hz⟩
  · exact Or.inl (mem_measureConullFilter.mpr ⟨hCX, (h.conull_iff_full_inter hAX).mpr hf⟩)

/-- The requested full-intersection characterization of the localized filter. -/
theorem IsMeasureOn.mem_atomFilter_iff {μ X A C : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) :
    C ∈ measureConullFilter μ X A ↔ C ⊆ X ∧ μ ‘ (C ∩ A) = μ ‘ A := by
  rw [mem_measureConullFilter, h.conull_iff_full_inter hA]

end LO.FirstOrder.SetTheory
