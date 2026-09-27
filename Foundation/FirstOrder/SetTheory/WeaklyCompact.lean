module

public import Foundation.FirstOrder.SetTheory.PairPartitionObstructions
public import Foundation.FirstOrder.SetTheory.StrongLimit
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An uncountable cardinal with the symmetric two-color pair partition
property κ -> (κ)^2_2. Uncountability excludes the Ramsey property at ω. -/
def IsWeaklyCompact (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ∈ κ ∧ HasAsymmetricPairPartitionRelation κ κ κ

instance IsWeaklyCompact.definable : ℒₛₑₜ-predicate[V] IsWeaklyCompact := by
  unfold IsWeaklyCompact
  definability

/-- Literal partitions with exactly two nonempty blocks have a full-sized
homogeneous subset lying in one of those blocks. -/
theorem IsWeaklyCompact.homogeneous_block {κ P : V} (h : IsWeaklyCompact κ)
    (hP : IsPartitionOn P (subsetsOfCardinality κ 2)) (hTwo : P ≋ (2 : V)) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ ∃ C ∈ P, subsetsOfCardinality H 2 ⊆ C := by
  obtain ⟨R,hR,B,hB,hne,hEq⟩ := mem_subsetsOfCardinality_two_iff.mp
    (mem_subsetsOfCardinality.mpr ⟨subset_refl P,hTwo⟩)
  have hUnion : R ∪ B = subsetsOfCardinality κ 2 := by
    rw [← hP.2.1,hEq]
    ext p
    simp
  have hPart : IsTwoColorPairPartition κ R B := ⟨hUnion,hP.2.2 R hR B hB hne⟩
  rcases h.2.2 R B hPart with ⟨H,hH,hSize,hHom⟩ | ⟨H,hH,hSize,hHom⟩
  · exact ⟨H,hH,hSize,R,hR,hHom⟩
  · exact ⟨H,hH,hSize,B,hB,hHom⟩

/-- The same-fiber/different-fiber coloring rules out singularity. -/
theorem IsWeaklyCompact.isRegular {κ : V} (h : IsWeaklyCompact κ) (hAC : HasChoice V) :
    IsRegular κ := by
  have hωκ := h.1.1.transitive _ h.2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset h.1 hωκ
  have hc := cofinality_isCardinal_of_isLimitOrdinal hl
  by_contra hn
  have hcκ : cofinality κ ∈ κ := by
    letI := h.1.1
    letI := hc.1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hl) with he | hm
    · exact False.elim (hn he)
    · exact hm
  obtain ⟨c,hcFun⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  obtain ⟨f,hf,hfSpec⟩ := hAC.select_definable_relation κ (cofinality κ)
    (fun x i ↦ x ∈ c ‘ i) (by definability) (by
      intro x hx
      rw [← hcFun.isCofinal.2] at hx
      obtain ⟨Y,hY,hxY⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i,hiY⟩ := mem_range_iff.mp hY
      refine ⟨i,(mem_of_mem_functions hcFun.mem_function hiY).1,?_⟩
      simpa only [value_eq_of_kpair_mem hcFun.mem_function hiY] using hxY)
  obtain ⟨H,hH,hSize,hCase⟩ := h.2.2.large_constant_or_injective hf
  rcases hCase with hConst | hInj
  · obtain ⟨e,he⟩ := hSize.symm.exists_bijective
    obtain ⟨x,hx,_⟩ := exists_of_mem_function he.mem_function 0 (hωκ _ zero_mem_ω)
    have hi : f ‘ x ∈ cofinality κ := range_subset_of_mem_function hf _ (value_mem_range hf (hH _ hx))
    have hcVal : c ‘ (f ‘ x) ∈ κ := range_subset_of_mem_function hcFun.mem_function _
      (value_mem_range hcFun.mem_function hi)
    have hBound : H ⊆ c ‘ (f ‘ x) := by
      intro y hy
      have hm := hfSpec y (hH _ hy)
      rw [hConst y hy x hx] at hm
      exact hm
    exact h.1.2 _ hcVal ⟨cardLE_of_subset (h.1.1.transitive _ hcVal),
      hSize.ge.trans (cardLE_of_subset hBound)⟩
  · have hle : H ≤# cofinality κ := ⟨f ↾ H,restrict_mem_function_of_subset hf hH,hInj⟩
    exact h.1.2 _ hcκ ⟨cardLE_of_subset (h.1.1.transitive _ hcκ),hSize.ge.trans hle⟩

/-- Sierpinski's coloring on 2^μ forces 2^μ < κ for every cardinal μ < κ. -/
theorem IsWeaklyCompact.isStrongLimitCardinal {κ : V} (h : IsWeaklyCompact κ)
    (hAC : HasChoice V) : IsStrongLimitCardinal κ := by
  have hωκ := h.1.1.transitive _ h.2.1
  refine ⟨h.1,hωκ,fun μ hμκ hμ ↦ ?_⟩
  by_cases hFin : μ ∈ (ω : V)
  · exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hFin).cardLT_of_omega_subset hωκ
  · have hωμ : (ω : V) ⊆ μ := by
      letI := hμ.1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hm | he | hm
      · exact False.elim (hFin hm)
      · exact he.symm ▸ subset_refl (ω : V)
      · exact hμ.1.transitive _ hm
    have hSucc : hartogs μ ≤# κ := cardLE_of_subset (hartogs_least μ κ h.1.1 (by
      intro hle
      exact h.1.2 μ hμκ ⟨cardLE_of_subset (h.1.1.transitive _ hμκ),hle⟩))
    have hNo : ¬ κ ≤# (2 : V) ^ μ := by
      intro hle
      exact not_binary_symmetric_pair_partition hAC hμ hωμ
        ((h.2.2.of_cardLE hle).mono_targets hSucc hSucc)
    refine ⟨?_,hNo⟩
    have hp := hAC.card_spec ((2 : V) ^ μ)
    letI := hp.1.1
    letI := h.1.1
    rcases IsOrdinal.subset_or_supset (α := card ((2 : V) ^ μ)) (β := κ) with hs | hs
    · exact hp.2.ge.trans (cardLE_of_subset hs)
    · exact False.elim (hNo ((cardLE_of_subset hs).trans hp.2.le))

/-- In ZF plus AC, every weakly compact cardinal is strongly inaccessible. -/
theorem IsWeaklyCompact.isInaccessible {κ : V} (h : IsWeaklyCompact κ) (hAC : HasChoice V) :
    IsInaccessible κ :=
  ⟨h.isStrongLimitCardinal hAC,h.isRegular hAC,fun he ↦ mem_irrefl (ω : V) (he ▸ h.2.1)⟩

end LO.FirstOrder.SetTheory
