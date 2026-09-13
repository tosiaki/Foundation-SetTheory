module

public import Foundation.FirstOrder.SetTheory.PartitionSelector

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Inclusion modulo a finite error, with the smaller set on the left. -/
def AlmostSubset (A B : V) : Prop := IsFinite (A \ B)

instance AlmostSubset.definable : ℒₛₑₜ-relation[V] AlmostSubset := by
  unfold AlmostSubset
  definability

/-- The filter intended for a descending-modulo-finite family. Cofinite
sets are included automatically, rather than being left implicit. -/
noncomputable def almostGeneratedFilter (S X : V) : V :=
  {A ∈ ℘ X ; ∃ B ∈ S, AlmostSubset B A}

@[simp] lemma mem_almostGeneratedFilter {S X A : V} :
    A ∈ almostGeneratedFilter S X ↔ A ⊆ X ∧ ∃ B ∈ S, AlmostSubset B A := by
  simp only [almostGeneratedFilter, mem_sep_iff, mem_power_iff]

instance almostGeneratedFilter.definable : ℒₛₑₜ-function₂[V] almostGeneratedFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F S X ↦ ∀ A, A ∈ F ↔ A ⊆ X ∧ ∃ B ∈ S, AlmostSubset B A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = almostGeneratedFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_almostGeneratedFilter]

variable [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma AlmostSubset.of_subset {A B : V} (h : A ⊆ B) : AlmostSubset A B := by
  have he : A \ B = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_sdiff_iff.mp hx
    exact (hxB (h x hxA)).elim
  unfold AlmostSubset
  rw [he]
  exact IsFinite.of_mem_ω zero_mem_ω

omit [V ⊧ₘ* 𝗭𝗙] in
lemma AlmostSubset.refl (A : V) : AlmostSubset A A := .of_subset (subset_refl A)

lemma AlmostSubset.trans {A B C : V} (hAB : AlmostSubset A B) (hBC : AlmostSubset B C) :
    AlmostSubset A C := by
  apply IsFinite.of_subset (Y := (A \ B) ∪ (B \ C)) _ (hAB.union hBC)
  intro x hx
  obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hx
  by_cases hxB : x ∈ B
  · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hxB, hxC⟩))
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxA, hxB⟩))

lemma AlmostSubset.inter {A B C : V} (hAB : AlmostSubset A B) (hAC : AlmostSubset A C) :
    AlmostSubset A (B ∩ C) := by
  have he : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
    ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
  change IsFinite (A \ (B ∩ C))
  rw [he]
  exact hAB.union hAC

theorem almostGeneratedFilter_isFilter {S X : V} (hS : IsNonempty S)
    (hSX : ∀ B ∈ S, B ⊆ X) (hInf : ∀ B ∈ S, ¬ IsFinite B)
    (hDir : ∀ B ∈ S, ∀ C ∈ S, ∃ D ∈ S, AlmostSubset D B ∧ AlmostSubset D C) :
    IsFilterOn (almostGeneratedFilter S X) X := by
  constructor
  · exact fun A hA ↦ (mem_almostGeneratedFilter.mp hA).1
  · obtain ⟨B, hB⟩ := hS
    exact mem_almostGeneratedFilter.mpr ⟨subset_refl _, B, hB, AlmostSubset.of_subset (hSX B hB)⟩
  · intro h
    obtain ⟨_, B, hB, hFin⟩ := mem_almostGeneratedFilter.mp h
    have he : B \ (∅ : V) = B := by ext x; simp
    exact hInf B hB (he ▸ hFin)
  · intro A hA C hC
    obtain ⟨hAX, B, hB, hBA⟩ := mem_almostGeneratedFilter.mp hA
    obtain ⟨_, D, hD, hDC⟩ := mem_almostGeneratedFilter.mp hC
    obtain ⟨E, hE, hEB, hED⟩ := hDir B hB D hD
    exact mem_almostGeneratedFilter.mpr ⟨fun x hx ↦ hAX x (mem_inter_iff.mp hx).1,
      E, hE, (hEB.trans hBA).inter (hED.trans hDC)⟩
  · intro A hA C hAC hCX
    obtain ⟨_, B, hB, hBA⟩ := mem_almostGeneratedFilter.mp hA
    exact mem_almostGeneratedFilter.mpr ⟨hCX, B, hB, hBA.trans (AlmostSubset.of_subset hAC)⟩

theorem almostGeneratedFilter_not_principal {S X : V} (hS : IsNonempty S)
    (hSX : ∀ B ∈ S, B ⊆ X) : ¬ IsPrincipalFilterOn (almostGeneratedFilter S X) X := by
  apply not_isPrincipalFilterOn_of_omits_points
  intro x hx
  obtain ⟨B, hB⟩ := hS
  have hAlmost : AlmostSubset B (X \ ({x} : V)) := by
    apply IsFinite.of_subset (Y := ({x} : V)) _ (IsFinite.singleton x)
    intro y hy
    obtain ⟨hyB, hyNot⟩ := mem_sdiff_iff.mp hy
    by_contra hyx
    exact hyNot (mem_sdiff_iff.mpr ⟨hSX B hB y hyB, hyx⟩)
  exact ⟨X \ {x}, mem_almostGeneratedFilter.mpr
    ⟨fun y hy ↦ (mem_sdiff_iff.mp hy).1, B, hB, hAlmost⟩, by simp⟩

/-- Once a modulo-finite descending family decides all subsets and
handles every countably infinite partition, it yields a Ramsey ultrafilter.
The separate decision hypothesis includes the two-piece partitions. -/
theorem ramseyUltrafilter_of_almostDirected_family {S : V} (hS : IsNonempty S)
    (hSω : ∀ B ∈ S, B ⊆ (ω : V)) (hInf : ∀ B ∈ S, ¬ IsFinite B)
    (hDir : ∀ B ∈ S, ∀ C ∈ S, ∃ D ∈ S, AlmostSubset D B ∧ AlmostSubset D C)
    (hDecide : ∀ A : V, A ⊆ (ω : V) → ∃ B ∈ S, AlmostSubset B A ∨ AlmostSubset B (ω \ A))
    (hPartitions : ∀ P : V, IsOmegaPartition P →
      (∃ A ∈ P, ∃ B ∈ S, AlmostSubset B A) ∨ ∃ B ∈ S, IsPartialSelector B P) :
    IsRamseyUltrafilter (almostGeneratedFilter S ω) := by
  have hF := almostGeneratedFilter_isFilter hS hSω hInf hDir
  have hUltra : IsUltrafilterOn (almostGeneratedFilter S ω) ω := by
    refine ⟨hF, ?_⟩
    intro A hA
    obtain ⟨B, hB, hBA | hBA⟩ := hDecide A hA
    · exact Or.inl (mem_almostGeneratedFilter.mpr ⟨hA, B, hB, hBA⟩)
    · exact Or.inr (mem_almostGeneratedFilter.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, B, hB, hBA⟩)
  apply isRamseyUltrafilter_iff_partial_selectors.mpr
  refine ⟨hUltra, almostGeneratedFilter_not_principal hS hSω, ?_⟩
  intro P hP hAvoid
  rcases hPartitions P hP with ⟨A, hA, B, hB, hBA⟩ | ⟨B, hB, hSel⟩
  · exact (hAvoid A hA (mem_almostGeneratedFilter.mpr ⟨(hP.1.1 A hA).1, B, hB, hBA⟩)).elim
  · exact ⟨B, mem_almostGeneratedFilter.mpr ⟨hSω B hB, B, hB, AlmostSubset.refl B⟩, hSel⟩

end LO.FirstOrder.SetTheory
