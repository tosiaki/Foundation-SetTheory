module

public import Foundation.FirstOrder.SetTheory.FiniteSubsetCapture
public import Foundation.FirstOrder.SetTheory.SmallSubsetClubFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every finite subset s of a has f(s) contained in a. This includes s = ∅. -/
def IsClosedUnderFiniteSubsetFunction (f a : V) : Prop :=
  ∀ s ∈ finiteSubsets a, f ‘ s ⊆ a

instance IsClosedUnderFiniteSubsetFunction.definable : ℒₛₑₜ-relation[V] IsClosedUnderFiniteSubsetFunction := by
  unfold IsClosedUnderFiniteSubsetFunction
  definability

noncomputable def finiteSubsetFunctionClosedSets (f X κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ IsClosedUnderFiniteSubsetFunction f a) (by definability)

@[simp] theorem mem_finiteSubsetFunctionClosedSets {f X κ a : V} :
    a ∈ finiteSubsetFunctionClosedSets f X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteSubsetFunction f a := mem_sep_iff

instance finiteSubsetFunctionClosedSets.definable : ℒₛₑₜ-function₃[V] finiteSubsetFunctionClosedSets := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C f X κ ↦ ∀ a, a ∈ C ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteSubsetFunction f a) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteSubsetFunctionClosedSets (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_finiteSubsetFunctionClosedSets]

/-- Finitary closure is preserved by nonempty directed unions, in ZF. -/
theorem closedUnderFiniteSubsetFunction_sUnion {f H : V} (hH : IsInclusionDirected H)
    (hClosed : ∀ a ∈ H, IsClosedUnderFiniteSubsetFunction f a) :
    IsClosedUnderFiniteSubsetFunction f (⋃ˢ H) := by
  intro s hs
  obtain ⟨hsU, hsFin⟩ := mem_finiteSubsets.mp hs
  obtain ⟨a, ha, hsa⟩ := hH.captures_finite hsFin hsU
  exact subset_trans (hClosed a ha s (mem_finiteSubsets.mpr ⟨hsa, hsFin⟩)) (subset_sUnion_of_mem ha)

theorem finiteSubsetFunctionClosedSets_closed (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClosedInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ := by
  refine ⟨fun a ha ↦ (mem_finiteSubsetFunctionClosedSets.mp ha).1, fun α hα hn g hg ↦ ?_⟩
  have hgP : IsSubsetIncreasingFunction g α (subsetsBelowCardinality X κ) :=
    ⟨mem_function_of_mem_function_of_subset hg.1
      (fun a ha ↦ (mem_finiteSubsetFunctionClosedSets.mp ha).1), hg.2⟩
  refine mem_finiteSubsetFunctionClosedSets.mpr
    ⟨(smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn g hgP, ?_⟩
  exact closedUnderFiniteSubsetFunction_sUnion (hg.range_directed (hκ.1.of_mem hα) hn)
    (fun a ha ↦ (mem_finiteSubsetFunctionClosedSets.mp (range_subset_of_mem_function hg.1 a ha)).2)

/-- The one-step closure operation preserves smallness. -/
theorem finiteSubsetFunction_step_mem (hAC : HasChoice V) {f X κ a : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X))
    (ha : a ∈ subsetsBelowCardinality X κ) :
    a ∪ ⋃ˢ (image f (finiteSubsets a)) ∈ subsetsBelowCardinality X κ := by
  have has := (hAC.mem_subsetsBelowCardinality_iff hκ).mp ha
  have hFinite := hAC.finiteSubsets_cardLT hκ hω has.2
  have hle := hAC.image_cardLE_of_subset hf (finiteSubsets_mono has.1)
  have hSmall : image f (finiteSubsets a) <# κ :=
    ⟨hle.trans hFinite.1, fun h ↦ hFinite.2 (h.trans hle)⟩
  have hu := hAC.sUnion_mem_subsetsBelowCardinality hκ hr hω
    (image_subset_of_mem_function hf) hSmall
  have hus := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hu
  exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
    ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (has.1 x) (hus.1 x),
      hAC.union_cardLT (hκ.1.transitive _ hω) has.2 hus.2⟩

/-- Iterating the finitary closure step through omega gives an extension of
every small subset which is closed under f. No monotonicity of f is assumed. -/
theorem finiteSubsetFunctionClosedSets_unbounded (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X)) :
    IsUnboundedInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ := by
  refine ⟨fun a ha ↦ (mem_finiteSubsetFunctionClosedSets.mp ha).1, fun a ha ↦ ?_⟩
  let F : V → V := fun b ↦ b ∪ ⋃ˢ (image f (finiteSubsets b))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  obtain ⟨g, hg, hg0, hgs⟩ := exists_bounded_omega_iteration F hFd ha
    (fun b hb ↦ finiteSubsetFunction_step_mem hAC hκ hr hω hf hb)
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n ∈ subsetsBelowCardinality X κ :=
    range_subset_of_mem_function hg _ (value_mem_range hg hn)
  have hStep (n : V) (hn : n ∈ (ω : V)) : g ‘ n ⊆ g ‘ (succ n) := by
    rw [hgs n hn]
    exact subset_union_left _ _
  have hInc := subsetIncreasing_omega_of_successor hg hStep
  have hωne : (ω : V) ≠ ∅ := by intro he; exact not_mem_empty (he ▸ zero_mem_ω)
  have hb := (smallSubsets_club_self hAC hκ hr hω).1.2 ω hω hωne g hInc
  refine ⟨⋃ˢ range g, mem_finiteSubsetFunctionClosedSets.mpr ⟨hb, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨hsU, hsFin⟩ := mem_finiteSubsets.mp hs
    obtain ⟨b, hb, hsb⟩ := (hInc.range_directed IsOrdinal.ω hωne).captures_finite hsFin hsU
    obtain ⟨n, hnb⟩ := mem_range_iff.mp hb
    have hn := (mem_of_mem_functions hg hnb).1
    have hsg : s ⊆ g ‘ n := (value_eq_of_kpair_mem hg hnb).symm ▸ hsb
    have hsG : s ∈ finiteSubsets (g ‘ n) := mem_finiteSubsets.mpr ⟨hsg, hsFin⟩
    have hsX := finiteSubsets_mono (mem_subsetsBelowCardinality.mp (hgv n hn)).1 s hsG
    have hImage : f ‘ s ∈ image f (finiteSubsets (g ‘ n)) := by
      obtain ⟨y, _, hsy⟩ := exists_of_mem_function hf s hsX
      exact (value_eq_of_kpair_mem hf hsy).symm ▸ mem_image_iff.mpr ⟨s, hsG, hsy⟩
    have hNext : f ‘ s ⊆ g ‘ (succ n) := by
      rw [hgs n hn]
      exact subset_trans (subset_sUnion_of_mem hImage) (subset_union_right _ _)
    exact subset_trans hNext (subset_sUnion_of_mem (value_mem_range hg (ω_succ_closed hn)))
  · rw [← hg0]
    exact subset_sUnion_of_mem (value_mem_range hg zero_mem_ω)

theorem finiteSubsetFunctionClosedSets_club (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X)) :
    IsClubInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ :=
  ⟨finiteSubsetFunctionClosedSets_closed hAC hκ hr hω,
    finiteSubsetFunctionClosedSets_unbounded hAC hκ hr hω hf⟩

end LO.FirstOrder.SetTheory
