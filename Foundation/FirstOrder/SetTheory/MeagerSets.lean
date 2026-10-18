module

public import Foundation.FirstOrder.SetTheory.NowhereDense
public import Foundation.FirstOrder.SetTheory.CountableEmptyPaddedEnumeration
public import Foundation.FirstOrder.SetTheory.CountableUnion
public import Foundation.FirstOrder.SetTheory.SmallSubsets
public import Foundation.FirstOrder.SetTheory.FilterCompleteness
public import Foundation.FirstOrder.SetTheory.BaireCategory

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A carrier-contained set is meager when it is covered by an at-most
countable family of nowhere-dense sets. The cover formulation includes all
subsets and does not require a chosen sequence of witnesses. -/
def IsMeager (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ ∃ H, H ⊆ nowhereDenseSets T ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H

instance IsMeager.definable : ℒₛₑₜ-relation[V] IsMeager := by
  unfold IsMeager
  definability

/-- The internal family of all meager subsets of a space. It is not
assumed to be a proper ideal on an arbitrary topological space. -/
noncomputable def meagerSets (T : V) : V :=
  {A ∈ ℘ (Topology.space T); IsMeager T A}

@[simp] theorem mem_meagerSets {T A : V} : A ∈ meagerSets T ↔ IsMeager T A := by
  simp only [meagerSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

instance meagerSets.definable : ℒₛₑₜ-function₁[V] meagerSets := by
  have hd : ℒₛₑₜ-relation[V] (fun z T ↦ ∀ A, A ∈ z ↔ IsMeager T A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = meagerSets (v 1) ↔ _
  simp only [mem_ext_iff, mem_meagerSets]

theorem IsMeager.empty (T : V) : IsMeager T (∅ : V) := by
  exact ⟨empty_subset _, ∅, empty_subset _, cardLE_empty _, by simp⟩

theorem IsMeager.of_subset {T A B : V} (hA : IsMeager T A) (hBA : B ⊆ A) : IsMeager T B := by
  obtain ⟨hAX, H, hH, hCount, hCover⟩ := hA
  exact ⟨subset_trans hBA hAX, H, hH, hCount, subset_trans hBA hCover⟩

/-- A meager cover admits a nowhere-dense sequence with empty padding.
This uses one injection of the cover family into omega, not countable choice. -/
theorem IsMeager.exists_nowhereDense_sequence_cover {T A : V} (hA : IsMeager T A) :
    ∃ f ∈ nowhereDenseSets T ^ (ω : V), A ⊆ ⋃ˢ range f := by
  obtain ⟨_, H, hH, hCount, hCover⟩ := hA
  obtain ⟨f, hf, _, hUnion, _⟩ := exists_countable_empty_padded_enumeration hCount
  have hSub : insert (∅ : V) H ⊆ nowhereDenseSets T := by
    intro C hC
    rcases mem_insert.mp hC with rfl | hCH
    · exact mem_nowhereDenseSets.mpr (IsNowhereDense.empty T)
    · exact hH C hCH
  exact ⟨f, mem_function_of_mem_function_of_subset hf hSub, hUnion.symm ▸ hCover⟩

/-- A nonempty Baire space is not meager in itself. Complementing the
closures of a supplied nowhere-dense cover gives a dense-open sequence;
Baire density produces a point outside every covering term. No internal
choice premise is required. -/
theorem IsBaireSpace.space_not_meager {T : V} (hBaire : IsBaireSpace T)
    (hT : IsTopologicalSpace T) (hNonempty : IsNonempty (Topology.space T)) :
    ¬ IsMeager T (Topology.space T) := by
  intro hMeager
  obtain ⟨f, hf, hCover⟩ := hMeager.exists_nowhereDense_sequence_cover
  have hND (n : V) (hn : n ∈ (ω : V)) : IsNowhereDense T (f ‘ n) :=
    mem_nowhereDenseSets.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))
  obtain ⟨G, hG, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (Topology.topology T) (fun n ↦ Topology.space T \ closure T (f ‘ n))
    (by definability) (fun n hn ↦ ((hND n hn).complement_closure_dense_open hT).1)
  have hGVal (n : V) (hn : n ∈ (ω : V)) : G ‘ n = Topology.space T \ closure T (f ‘ n) :=
    value_eq_of_kpair_mem hG ((hGraph n hn _).mpr rfl)
  have hDense := hBaire G ⟨hG, by
    intro n hn
    rw [hGVal n hn]
    exact ((hND n hn).complement_closure_dense_open hT).2⟩
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨y, hy⟩ := hDense.meets_neighborhood hx
    (IsNeighborhood.of_open hT hT.isTopologyOn.space_mem hx)
  have hyAll := mem_countableIntersection.mp (mem_inter_iff.mp hy).2
  obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.mp (hCover y hyAll.1)
  obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
  have hn := (mem_of_mem_functions hf hnC).1
  have hyFn : y ∈ f ‘ n := (value_eq_of_kpair_mem hf hnC).symm ▸ hyC
  have hyClosure : y ∈ closure T (f ‘ n) :=
    hT.subset_closure y (mem_inter_iff.mpr ⟨hyFn, hyAll.1⟩)
  have hyG := hyAll.2 n hn
  rw [hGVal n hn] at hyG
  exact (mem_sdiff_iff.mp hyG).2 hyClosure

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsNowhereDense.meager {T A : V} (hA : IsNowhereDense T A) : IsMeager T A := by
  refine ⟨hA.1, {A}, ?_, (IsFinite.singleton A).cardLE_of_omega_subset (subset_refl _), ?_⟩
  · intro C hC
    exact mem_nowhereDenseSets.mpr ((mem_singleton_iff.mp hC).symm ▸ hA)
  · intro x hx
    exact mem_sUnion_iff.mpr ⟨A, by simp, hx⟩

/-- The cover definition is an exact countable union of nowhere-dense
sets. Intersect each member of a supplied witness family with A; this
definable construction preserves countability and needs no internal choice. -/
theorem IsMeager.exists_countable_nowhereDense_union {T A : V} (hA : IsMeager T A) :
    ∃ H, H ⊆ nowhereDenseSets T ∧ H ≤# (ω : V) ∧ A = ⋃ˢ H := by
  obtain ⟨_, H, hH, hCount, hCover⟩ := hA
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (nowhereDenseSets T) (fun C ↦ A ∩ C) (by definability) (by
      intro C hC
      exact mem_nowhereDenseSets.mpr
        ((mem_nowhereDenseSets.mp (hH C hC)).mono (fun x hx ↦ (mem_inter_iff.mp hx).2)))
  have hVal (C : V) (hC : C ∈ H) : g ‘ C = A ∩ C :=
    value_eq_of_kpair_mem hg ((hGraph C hC _).mpr rfl)
  refine ⟨range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCover x hx)
    refine mem_sUnion_iff.mpr ⟨g ‘ C, value_mem_range hg hC, ?_⟩
    rw [hVal C hC]
    exact mem_inter_iff.mpr ⟨hx, hxC⟩
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
    have hC := (mem_of_mem_functions hg hCD).1
    have hxG : x ∈ g ‘ C := (value_eq_of_kpair_mem hg hCD).symm ▸ hxD
    rw [hVal C hC] at hxG
    exact (mem_inter_iff.mp hxG).1

/-- Meagerness is precisely the literal at-most-countable union of
nowhere-dense sets, equivalently the downward-closed cover formulation. -/
theorem isMeager_iff_countable_nowhereDense_union {T A : V} :
    IsMeager T A ↔ ∃ H, H ⊆ nowhereDenseSets T ∧ H ≤# (ω : V) ∧ A = ⋃ˢ H := by
  constructor
  · exact IsMeager.exists_countable_nowhereDense_union
  · rintro ⟨H, hH, hCount, hEq⟩
    refine ⟨?_, H, hH, hCount, fun x hx ↦ hEq ▸ hx⟩
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hEq ▸ hx)
    exact (mem_nowhereDenseSets.mp (hH C hC)).1 x hxC

/-- A nowhere-dense sequence cover gives the family-based meager predicate.
The range is countable, including when the sequence repeats empty terms. -/
theorem IsMeager.of_sequence_cover {T A f : V}
    (hf : f ∈ nowhereDenseSets T ^ (ω : V)) (hCover : A ⊆ ⋃ˢ range f) : IsMeager T A := by
  refine ⟨?_, range f, range_subset_of_mem_function hf,
    range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hf, hCover⟩
  intro x hx
  obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCover x hx)
  exact (mem_nowhereDenseSets.mp (range_subset_of_mem_function hf C hC)).1 x hxC

/-- Binary meager union is choice-free. Enumerate the two already supplied
covers with empty padding and combine their nowhere-dense terms pointwise. -/
theorem IsMeager.union {T A B : V} (hA : IsMeager T A) (hB : IsMeager T B) :
    IsMeager T (A ∪ B) := by
  obtain ⟨f, hf, hCoverA⟩ := hA.exists_nowhereDense_sequence_cover
  obtain ⟨g, hg, hCoverB⟩ := hB.exists_nowhereDense_sequence_cover
  obtain ⟨k, hk, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (nowhereDenseSets T) (fun n ↦ (f ‘ n) ∪ (g ‘ n)) (by definability) (by
      intro n hn
      exact mem_nowhereDenseSets.mpr
        ((mem_nowhereDenseSets.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))).union
          (mem_nowhereDenseSets.mp (range_subset_of_mem_function hg _ (value_mem_range hg hn)))))
  have hKVal (n : V) (hn : n ∈ (ω : V)) : k ‘ n = (f ‘ n) ∪ (g ‘ n) :=
    value_eq_of_kpair_mem hk ((hGraph n hn _).mpr rfl)
  apply IsMeager.of_sequence_cover hk
  intro x hx
  rcases mem_union_iff.mp hx with hxA | hxB
  · obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCoverA x hxA)
    obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
    have hn := (mem_of_mem_functions hf hnC).1
    refine mem_sUnion_iff.mpr ⟨k ‘ n, value_mem_range hk hn, ?_⟩
    rw [hKVal n hn]
    exact mem_union_iff.mpr (Or.inl ((value_eq_of_kpair_mem hf hnC).symm ▸ hxC))
  · obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCoverB x hxB)
    obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
    have hn := (mem_of_mem_functions hg hnC).1
    refine mem_sUnion_iff.mpr ⟨k ‘ n, value_mem_range hk hn, ?_⟩
    rw [hKVal n hn]
    exact mem_union_iff.mpr (Or.inr ((value_eq_of_kpair_mem hg hnC).symm ▸ hxC))

/-- Countable unions of meager sets are meager under explicit countable
choice. It selects countable nowhere-dense covers, and countable choice
also makes their combined witness family countable. -/
theorem isMeager_sUnion (hCC : HasCountableChoice V) {T H : V}
    (hCount : H ≤# (ω : V)) (hEach : ∀ A ∈ H, IsMeager T A) : IsMeager T (⋃ˢ H) := by
  let R : V → V → Prop := fun A J ↦ J ≤# (ω : V) ∧ A ⊆ ⋃ˢ J
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := ℘ (nowhereDenseSets T)) hCount R hR (by
      intro A hA
      obtain ⟨_, J, hJ, hJCount, hCover⟩ := hEach A hA
      exact ⟨J, mem_power_iff.mpr hJ, hJCount, hCover⟩)
  let K : V := ⋃ˢ range g
  have hKND : K ⊆ nowhereDenseSets T := by
    intro C hC
    obtain ⟨J, hJ, hCJ⟩ := mem_sUnion_iff.mp hC
    exact mem_power_iff.mp (range_subset_of_mem_function hg J hJ) C hCJ
  have hKCount : K ≤# (ω : V) := hCC.sUnion_countable
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg) (by
      intro J hJ
      obtain ⟨A, hAJ⟩ := mem_range_iff.mp hJ
      have hA := (mem_of_mem_functions hg hAJ).1
      exact value_eq_of_kpair_mem hg hAJ ▸ (hChosen A hA).1)
  refine ⟨?_, K, hKND, hKCount, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (hEach A hA).1 x hxA
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp ((hChosen A hA).2 x hxA)
    exact mem_sUnion_iff.mpr ⟨C,
      mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA, hC⟩, hxC⟩

theorem IsMeager.sUnion (hCC : HasCountableChoice V) {T H : V}
    (hCount : H ≤# (ω : V)) (hEach : ∀ A ∈ H, IsMeager T A) : IsMeager T (⋃ˢ H) :=
  isMeager_sUnion hCC hCount hEach

/-- Countable union closure does not by itself assert properness. -/
theorem meagerSets_sUnion_mem (hCC : HasCountableChoice V) {T H : V}
    (hH : H ⊆ meagerSets T) (hCount : H ≤# (ω : V)) : ⋃ˢ H ∈ meagerSets T :=
  mem_meagerSets.mpr (isMeager_sUnion hCC hCount (fun A hA ↦ mem_meagerSets.mp (hH A hA)))

/-- Meager sets form a proper ideal on a nonempty Baire space. No internal
choice principle is required for this finite-closure assertion. -/
theorem meagerSets_isIdealOn {T : V} (hT : IsTopologicalSpace T)
    (hBaire : IsBaireSpace T) (hNonempty : IsNonempty (Topology.space T)) :
    IsIdealOn (meagerSets T) (Topology.space T) := by
  constructor
  · intro A hA
    exact (mem_meagerSets.mp hA).1
  · exact mem_meagerSets.mpr (IsMeager.empty T)
  · intro hSpace
    exact hBaire.space_not_meager hT hNonempty (mem_meagerSets.mp hSpace)
  · intro A hA B hB
    exact mem_meagerSets.mpr ((mem_meagerSets.mp hA).union (mem_meagerSets.mp hB))
  · intro A hA B hBA
    exact mem_meagerSets.mpr ((mem_meagerSets.mp hA).of_subset hBA)

/-- In a nonempty Baire space, countable choice makes the proper meager
ideal sigma-complete. Arbitrary spaces are not declared to have a proper
meager ideal. -/
theorem meagerSets_isSigmaCompleteIdealOn (hCC : HasCountableChoice V) {T : V}
    (hT : IsTopologicalSpace T) (hBaire : IsBaireSpace T)
    (hNonempty : IsNonempty (Topology.space T)) :
    IsSigmaCompleteIdealOn (meagerSets T) (Topology.space T) :=
  ⟨meagerSets_isIdealOn hT hBaire hNonempty, fun _ hH hCount ↦ meagerSets_sUnion_mem hCC hH hCount⟩

end LO.FirstOrder.SetTheory
