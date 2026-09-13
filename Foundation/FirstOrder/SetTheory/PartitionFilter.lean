module

public import Foundation.FirstOrder.SetTheory.PPoint
public import Foundation.FirstOrder.SetTheory.UltrafilterExtension
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Blocks in which A fails to contain a cofinite subset. -/
noncomputable def badPartitionBlocks (P A : V) : V := {B ∈ P ; ¬ IsFinite (B \ A)}

@[simp] lemma mem_badPartitionBlocks {P A B : V} :
    B ∈ badPartitionBlocks P A ↔ B ∈ P ∧ ¬ IsFinite (B \ A) := mem_sep_iff

instance badPartitionBlocks.definable : ℒₛₑₜ-function₂[V] badPartitionBlocks := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D P A ↦ ∀ B, B ∈ D ↔ B ∈ P ∧ ¬ IsFinite (B \ A)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = badPartitionBlocks (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_badPartitionBlocks]

/-- Cofinite in all but finitely many blocks. -/
noncomputable def partitionCofiniteFilter (P X : V) : V :=
  {A ∈ ℘ X ; IsFinite (badPartitionBlocks P A)}

@[simp] lemma mem_partitionCofiniteFilter {P X A : V} :
    A ∈ partitionCofiniteFilter P X ↔ A ⊆ X ∧ IsFinite (badPartitionBlocks P A) := by
  simp only [partitionCofiniteFilter, mem_sep_iff, mem_power_iff]

instance partitionCofiniteFilter.definable : ℒₛₑₜ-function₂[V] partitionCofiniteFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F P X ↦ ∀ A, A ∈ F ↔ A ⊆ X ∧ IsFinite (badPartitionBlocks P A)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = partitionCofiniteFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_partitionCofiniteFilter]

lemma sdiff_relative_complement_eq_inter {B X A : V} (hBX : B ⊆ X) : B \ (X \ A) = B ∩ A := by
  ext x
  simp only [mem_sdiff_iff, mem_inter_iff]
  constructor
  · rintro ⟨hxB, hNot⟩
    refine ⟨hxB, ?_⟩
    by_contra hxA
    exact hNot ⟨hBX x hxB, hxA⟩
  · rintro ⟨hxB, hxA⟩; exact ⟨hxB, by tauto⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem partitionCofiniteFilter_isFilter {P X : V} (hP : IsPartitionOn P X)
    (hPInf : ¬ IsFinite P) (hBlocks : ∀ B ∈ P, ¬ IsFinite B) :
    IsFilterOn (partitionCofiniteFilter P X) X := by
  constructor
  · exact fun A hA ↦ (mem_partitionCofiniteFilter.mp hA).1
  · apply mem_partitionCofiniteFilter.mpr
    refine ⟨subset_refl _, ?_⟩
    have he : badPartitionBlocks P X = ∅ := by
      apply subset_empty_iff_eq_empty.mp
      intro B hB
      obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
      have hb : B \ X = ∅ := by
        apply subset_empty_iff_eq_empty.mp
        intro x hx
        obtain ⟨hxB, hxX⟩ := mem_sdiff_iff.mp hx
        exact (hxX ((hP.1 B hBP).1 x hxB)).elim
      exact (hBad (hb ▸ IsFinite.of_mem_ω zero_mem_ω)).elim
    rw [he]
    exact IsFinite.of_mem_ω zero_mem_ω
  · intro h
    have hFin := (mem_partitionCofiniteFilter.mp h).2
    have he : badPartitionBlocks P ∅ = P := by
      ext B
      simp only [mem_badPartitionBlocks]
      constructor
      · exact And.left
      · intro hB
        refine ⟨hB, ?_⟩
        have hb : B \ (∅ : V) = B := by ext x; simp
        rw [hb]
        exact hBlocks B hB
    exact hPInf (he ▸ hFin)
  · intro A hA C hC
    have ha := mem_partitionCofiniteFilter.mp hA
    have hc := mem_partitionCofiniteFilter.mp hC
    refine mem_partitionCofiniteFilter.mpr ⟨fun x hx ↦ ha.1 x (mem_inter_iff.mp hx).1, ?_⟩
    apply IsFinite.of_subset (Y := badPartitionBlocks P A ∪ badPartitionBlocks P C) _ (ha.2.union hc.2)
    intro B hB
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    by_cases hBA : IsFinite (B \ A)
    · have hBC : ¬ IsFinite (B \ C) := by
        intro hBC
        have he : B \ (A ∩ C) = (B \ A) ∪ (B \ C) := by
          ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
        exact hBad (he ▸ hBA.union hBC)
      exact mem_union_iff.mpr (Or.inr (mem_badPartitionBlocks.mpr ⟨hBP, hBC⟩))
    · exact mem_union_iff.mpr (Or.inl (mem_badPartitionBlocks.mpr ⟨hBP, hBA⟩))
  · intro A hA C hAC hCX
    refine mem_partitionCofiniteFilter.mpr ⟨hCX, ?_⟩
    apply IsFinite.of_subset (Y := badPartitionBlocks P A) _ (mem_partitionCofiniteFilter.mp hA).2
    intro B hB
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    refine mem_badPartitionBlocks.mpr ⟨hBP, ?_⟩
    intro hFin
    apply hBad (IsFinite.of_subset ?_ hFin)
    intro x hx
    obtain ⟨hxB, hxC⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxB, fun hxA ↦ hxC (hAC x hxA)⟩

theorem cofinite_mem_partitionCofiniteFilter {P X A : V} (hP : IsPartitionOn P X)
    (hAX : A ⊆ X) (hFin : IsFinite (X \ A)) : A ∈ partitionCofiniteFilter P X := by
  apply mem_partitionCofiniteFilter.mpr
  refine ⟨hAX, ?_⟩
  have he : badPartitionBlocks P A = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro B hB
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    apply (hBad (IsFinite.of_subset ?_ hFin)).elim
    intro x hx
    obtain ⟨hxB, hxA⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨(hP.1 B hBP).1 x hxB, hxA⟩
  rw [he]
  exact IsFinite.of_mem_ω zero_mem_ω

theorem partitionCofiniteFilter_not_principal {P X : V} (hP : IsPartitionOn P X) :
    ¬ IsPrincipalFilterOn (partitionCofiniteFilter P X) X := by
  apply not_isPrincipalFilterOn_of_omits_points
  intro x hx
  have hFin : IsFinite (X \ (X \ ({x} : V))) := by
    apply IsFinite.of_subset (Y := ({x} : V)) _ (IsFinite.singleton x)
    intro y hy
    obtain ⟨hyX, hyNot⟩ := mem_sdiff_iff.mp hy
    by_contra hyx
    exact hyNot (mem_sdiff_iff.mpr ⟨hyX, hyx⟩)
  exact ⟨X \ {x}, cofinite_mem_partitionCofiniteFilter hP
    (fun y hy ↦ (mem_sdiff_iff.mp hy).1) hFin, by simp⟩

theorem block_complement_mem_partitionCofiniteFilter {P X B : V}
    (hP : IsPartitionOn P X) (hB : B ∈ P) : X \ B ∈ partitionCofiniteFilter P X := by
  refine mem_partitionCofiniteFilter.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  apply IsFinite.of_subset (Y := ({B} : V)) _ (IsFinite.singleton B)
  intro C hC
  obtain ⟨hCP, hBad⟩ := mem_badPartitionBlocks.mp hC
  apply mem_singleton_iff.mpr
  by_contra hCB
  have he : C \ (X \ B) = ∅ :=
    (sdiff_relative_complement_eq_inter (hP.1 C hCP).1).trans (hP.2.2 C hCP B hB hCB)
  exact hBad (he ▸ IsFinite.of_mem_ω zero_mem_ω)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Every set meeting each block finitely has its complement in the
partition filter. This is the obstruction to being a p-point. -/
theorem finite_intersections_complement_mem_partitionCofiniteFilter {P X A : V}
    (hP : IsPartitionOn P X) (hFin : ∀ B ∈ P, IsFinite (A ∩ B)) :
    X \ A ∈ partitionCofiniteFilter P X := by
  refine mem_partitionCofiniteFilter.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  have he : badPartitionBlocks P (X \ A) = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro B hB
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    apply (hBad ?_).elim
    rw [sdiff_relative_complement_eq_inter (hP.1 B hBP).1, inter_comm]
    exact hFin B hBP
  rw [he]
  exact IsFinite.of_mem_ω zero_mem_ω

theorem ultrafilter_extension_partitionCofiniteFilter_not_pPoint {P U : V}
    (hP : IsOmegaPartition P) (hSub : partitionCofiniteFilter P ω ⊆ U) : ¬ IsPPoint U := by
  intro hp
  have hAvoid : ∀ B ∈ P, B ∉ U := by
    intro B hB hBU
    exact hp.1.1.complement_not_mem hBU (hSub _ (block_complement_mem_partitionCofiniteFilter hP.1 hB))
  obtain ⟨A, hAU, hA⟩ := hp.2.2 P hP hAvoid
  exact hp.1.1.complement_not_mem hAU (hSub _ (finite_intersections_complement_mem_partitionCofiniteFilter hP.1 hA))

theorem exists_nonprincipal_ultrafilter_not_pPoint_of_partition [V ⊧ₘ* 𝗔𝗖] {P : V}
    (hP : IsOmegaPartition P) (hBlocks : ∀ B ∈ P, B ≋ (ω : V)) :
    ∃ U : V, IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧ ¬ IsPPoint U := by
  have hPInf : ¬ IsFinite P := fun h ↦ h.not_cardLE_of_omega_subset (subset_refl _) hP.2.ge
  have hBInf : ∀ B ∈ P, ¬ IsFinite B := fun B hB h ↦
    h.not_cardLE_of_omega_subset (subset_refl _) (hBlocks B hB).ge
  obtain ⟨U, hU, hSub⟩ := exists_ultrafilter_extension (partitionCofiniteFilter_isFilter hP.1 hPInf hBInf)
  refine ⟨U, hU, ?_, ultrafilter_extension_partitionCofiniteFilter_not_pPoint hP hSub⟩
  apply not_isPrincipalFilterOn_of_omits_points
  intro x hx
  have hFin : IsFinite ((ω : V) \ ((ω : V) \ ({x} : V))) := by
    apply IsFinite.of_subset (Y := ({x} : V)) _ (IsFinite.singleton x)
    intro y hy
    obtain ⟨hyω, hyNot⟩ := mem_sdiff_iff.mp hy
    by_contra hyx
    exact hyNot (mem_sdiff_iff.mpr ⟨hyω, hyx⟩)
  exact ⟨ω \ {x}, hSub _ (cofinite_mem_partitionCofiniteFilter hP.1
    (fun y hy ↦ (mem_sdiff_iff.mp hy).1) hFin), by simp⟩

end LO.FirstOrder.SetTheory
