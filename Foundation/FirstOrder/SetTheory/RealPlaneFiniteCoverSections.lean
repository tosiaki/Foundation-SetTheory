module

public import Foundation.FirstOrder.SetTheory.RealPlaneRectangleNullSections
public import Foundation.FirstOrder.SetTheory.SemiringFiniteSeparation
public import Foundation.FirstOrder.SetTheory.RealFiniteIntervalBounds
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteMeasureMarkov
public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteCoverBounds
public import Foundation.FirstOrder.SetTheory.RealFinitePartialSumRows
public import Foundation.FirstOrder.SetTheory.FiniteGridCoverMarkov

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The union of finitely indexed native plane rectangles. Endpoints may be
degenerate, and different indices may denote the same rectangle. -/
noncomputable def realPlaneFiniteRectangleUnion (a b N : V) : V :=
  {z ∈ realCoordinateSpace (2 : V); ∃ i ∈ N, z ∈ realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realPlaneFiniteRectangleUnion {a b N z : V} :
    z ∈ realPlaneFiniteRectangleUnion a b N ↔
      ∃ i ∈ N, z ∈ realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) := by
  simp only [realPlaneFiniteRectangleUnion, mem_sep_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
    obtain ⟨i, _, hz⟩ := h
    exact (mem_realHalfOpenBox.mp hz).1, h⟩⟩

instance realPlaneFiniteRectangleUnion.definable :
    ℒₛₑₜ-function₃[V] realPlaneFiniteRectangleUnion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U a b N ↦ ∀ z,
    z ∈ U ↔ ∃ i ∈ N, z ∈ realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realPlaneFiniteRectangleUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realPlaneFiniteRectangleUnion]

/-- The vertical intervals active throughout a common base-grid cell. -/
noncomputable def realPlaneFiniteRectangleColumn (a b N D : V) : V :=
  {y ∈ (reals : V); ∃ i ∈ N,
    D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
    y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realPlaneFiniteRectangleColumn {a b N D y : V} :
    y ∈ realPlaneFiniteRectangleColumn a b N D ↔ ∃ i ∈ N,
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
      y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) := by
  simp only [realPlaneFiniteRectangleColumn, mem_sep_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
    obtain ⟨i, _, _, hy⟩ := h
    exact (mem_realHalfOpenInterval.mp hy).1, h⟩⟩

instance realPlaneFiniteRectangleColumn.definable :
    ℒₛₑₜ-function₄[V] realPlaneFiniteRectangleColumn := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C a b N D ↦ ∀ y,
    y ∈ C ↔ ∃ i ∈ N,
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
      y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realPlaneFiniteRectangleColumn (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_realPlaneFiniteRectangleColumn]

instance realPlaneFiniteRectangleColumn.levelPredicate_definable (μ a b N r : V) :
    ℒₛₑₜ-predicate[V] (fun D ↦
      extendedNonnegativeRealLE r (μ ‘ (realPlaneFiniteRectangleColumn a b N D))) := by
  have hColumn : ℒₛₑₜ-function₁[V] (realPlaneFiniteRectangleColumn a b N) :=
    Language.DefinableFunction₄.comp (F := realPlaneFiniteRectangleColumn)
      (.const a) (.const b) (.const N) (.projection 0)
  exact Language.DefinableRel.comp (P := extendedNonnegativeRealLE) (.const r)
    (Language.DefinableFunction₂.comp (F := value) (.const μ) hColumn)

/-- Cells selected by their actual column outer lengths. The explicit
definability witness avoids resynthesizing a nested higher-arity predicate. -/
noncomputable def realPlaneFiniteRectangleLevelCells (μ a b N r G : V) : V :=
  sep G (fun D ↦ extendedNonnegativeRealLE r (μ ‘ (realPlaneFiniteRectangleColumn a b N D)))
    (realPlaneFiniteRectangleColumn.levelPredicate_definable μ a b N r)

@[simp] theorem mem_realPlaneFiniteRectangleLevelCells {μ a b N r G D : V} :
    D ∈ realPlaneFiniteRectangleLevelCells μ a b N r G ↔ D ∈ G ∧
      extendedNonnegativeRealLE r (μ ‘ (realPlaneFiniteRectangleColumn a b N D)) := mem_sep_iff

@[simp] theorem mem_realPlaneVerticalSection_finiteRectangleUnion {a b N x y : V} :
    y ∈ realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x ↔
      ∃ i ∈ N,
        x ∈ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
        y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) := by
  simp only [mem_realPlaneVerticalSection, mem_realPlaneFiniteRectangleUnion,
    mem_realPlanePoint_realHalfOpenBox]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
    obtain ⟨i, _, _, hy⟩ := h
    exact (mem_realHalfOpenInterval.mp hy).1, h⟩⟩

/-- Common scalar cells make every rectangle's base membership constant,
so the complete union section is constant on each cell, even when bases
overlap. The finite partition is obtained internally without choice. -/
theorem exists_realPlaneFiniteRectangle_base_partition {a b N : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) :
    ∃ C ∈ (realHalfOpenIntervals : V), ∃ G,
      IsFinitePartitionIn realHalfOpenIntervals C G ∧
      (∀ i ∈ N, realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C) ∧
      (∀ i ∈ N, ∀ D ∈ G,
        D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∨
        ∀ x ∈ D, x ∉ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      (∀ D ∈ G, ∀ x ∈ D,
        realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
          realPlaneFiniteRectangleColumn a b N D) ∧
      (∀ x, x ∉ C → realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) := by
  let Base : V → V := fun i ↦
    realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))
  have hBase : ∀ i ∈ N, Base i ∈ (realHalfOpenIntervals : V) := by
    intro i hi
    have hai := range_subset_of_mem_function ha _ (value_mem_range ha hi)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hi)
    exact mem_realHalfOpenIntervals.mpr ⟨_, range_subset_of_mem_function hai _
      (value_mem_range hai (by simp)), _, range_subset_of_mem_function hbi _
      (value_mem_range hbi (by simp)), rfl⟩
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    N realHalfOpenIntervals Base (by dsimp [Base]; definability) hBase
  have hVal : ∀ i ∈ N, f ‘ i = Base i :=
    fun i hi ↦ value_eq_of_kpair_mem hf ((hGraph i hi _).mpr rfl)
  have hImage : image f N = range f := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (mem_of_mem_functions hf hi).1, hi⟩⟩
  have hFinite : IsFinite (range f) := hImage ▸
    (IsFinite.of_mem_ω hN).image_of_mem_function hf (subset_refl N)
  obtain ⟨C, hC, hBound⟩ := exists_realHalfOpenInterval_containing_finite_family
    hFinite (range_subset_of_mem_function hf)
  obtain ⟨G, hG, hSep⟩ := realHalfOpenIntervals_isSemiring.exists_finite_separating_partition
    hC hFinite (range_subset_of_mem_function hf)
  have hBases : ∀ i ∈ N, Base i ⊆ C := by
    intro i hi x hx
    apply hBound
    exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, (hVal i hi).symm ▸ hx⟩
  have hSeparated : ∀ i ∈ N, ∀ D ∈ G, D ⊆ Base i ∨ ∀ x ∈ D, x ∉ Base i := by
    intro i hi D hD
    simpa only [hVal i hi] using hSep _ (value_mem_range hf hi) D hD
  refine ⟨C, hC, G, hG, hBases, hSeparated, ?_, ?_⟩
  · intro D hD x hx
    ext y
    rw [mem_realPlaneVerticalSection_finiteRectangleUnion, mem_realPlaneFiniteRectangleColumn]
    constructor
    · rintro ⟨i, hi, hxBase, hy⟩
      refine ⟨i, hi, ?_, hy⟩
      rcases hSeparated i hi D hD with hIn | hOut
      · exact hIn
      · exact False.elim (hOut x hx hxBase)
    · rintro ⟨i, hi, hIn, hy⟩
      exact ⟨i, hi, hIn x hx, hy⟩
  · intro x hxNot
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hxBase, _⟩ := mem_realPlaneVerticalSection_finiteRectangleUnion.mp hy
      exact False.elim (hxNot (hBases i hi x hxBase))
    · intro hy
      exact False.elim (not_mem_empty hy)

/-- On a common base grid, a positive section-level set is exactly the
union of cells whose column section mass reaches the threshold. -/
theorem realPlaneFiniteRectangle_section_level_eq_grid {μ a b N C G r : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hr : realLT realZero r)
    (hG : IsFinitePartitionIn realHalfOpenIntervals C G)
    (hConstant : ∀ D ∈ G, ∀ x ∈ D,
      realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
        realPlaneFiniteRectangleColumn a b N D)
    (hOutside : ∀ x, x ∉ C →
      realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) :
    realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r =
      ⋃ˢ (realPlaneFiniteRectangleLevelCells μ a b N r G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxR, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
    have hxC : x ∈ C := by
      by_contra hxNot
      rw [hOutside x hxNot, hμ.2.1] at hLevel
      exact realLT_not_reverse_realLE hr (hLevel.to_realLE realZero_mem_reals)
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
    refine mem_sUnion_iff.mpr ⟨D, mem_realPlaneFiniteRectangleLevelCells.mpr ⟨hD, ?_⟩, hxD⟩
    rwa [hConstant D hD x hxD] at hLevel
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨hDG, hLevel⟩ := mem_realPlaneFiniteRectangleLevelCells.mp hD
    apply mem_realPlaneSectionLevelCoordinates.mpr
    refine ⟨realHalfOpenIntervals_isSemiring.1 D (hG.1 D hDG) x hxD, ?_⟩
    rwa [hConstant D hDG x hxD]

/-- Every finite union of typed rectangles has measurable positive section
level sets. This is a concrete finite-grid result, not an assumption of
measurability of an arbitrary section-mass function. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_measurable
    {μ a b N r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hr : realLT realZero r) :
    IsOuterMeasureMeasurable μ reals
      (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) := by
  obtain ⟨C, _, G, hG, _, _, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition hN ha hb
  rw [realPlaneFiniteRectangle_section_level_eq_grid hμ hr hG hConstant hOutside]
  apply mem_outerMeasureMeasurableSets.mp
  apply hμ.measurableSets_isSigmaAlgebra.2 _ (by
    intro D hD
    exact mem_outerMeasureMeasurableSets.mpr (hIntervals D (hG.1 D (mem_realPlaneFiniteRectangleLevelCells.mp hD).1)))
  obtain ⟨k, hk, hCard⟩ := IsFinite.of_subset
    (show realPlaneFiniteRectangleLevelCells μ a b N r G ⊆ G
      from sep_subset) hG.2.1
  exact hCard.le.trans (cardLE_of_subset (IsOrdinal.ω.transitive k hk))

/-- Exact scalar interval masses also ensure that finite-stage section
level sets have finite scalar mass. This includes all degenerate endpoints. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_value_real
    {μ a b N r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hr : realLT realZero r) :
    μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) ∈ (reals : V) := by
  obtain ⟨C, hC, G, hG, _, _, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition hN ha hb
  have hSub : realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆ C := by
    rw [realPlaneFiniteRectangle_section_level_eq_grid hμ hr hG hConstant hOutside]
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, (mem_realPlaneFiniteRectangleLevelCells.mp hD).1, hxD⟩
  have hCX := realHalfOpenIntervals_isSemiring.1 C hC
  apply hμ.value_real_of_subset_finite hCX hSub
  obtain ⟨l, hl, u, hu, rfl⟩ := mem_realHalfOpenIntervals.mp hC
  rw [hMass l hl u hu]
  exact realHalfOpenSideLength_mem_reals hl hu

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem finiteRectangle_heightTerm_definable (μ a b N D : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) else realZero) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    ((i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)))) ∨
    (¬ (i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧ z = realZero)) := by
    unfold realZero
    definability
  apply hd.of_iff
  intro v
  dsimp
  split <;> simp_all

theorem exists_finite_subset_padded_sequence {X G : V}
    (hG : IsFinite G) (hGX : G ⊆ ℘ X) :
    ∃ K ∈ (ω : V), ∃ f ∈ (℘ X) ^ (ω : V),
      (∀ i ∈ K, f ‘ i ∈ G) ∧
      (∀ D ∈ G, ∃ i ∈ K, f ‘ i = D) ∧
      (∀ i ∈ K, ∀ j ∈ K, f ‘ i = f ‘ j → i = j) := by
  obtain ⟨K, hK, hCard⟩ := hG
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  let F : V → V := fun i ↦ if i ∈ K then e ‘ i else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ K ∧ z = e ‘ i) ∨ (i ∉ K ∧ z = ∅)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ω (℘ X) F hFd (by
      intro i _
      dsimp [F]
      split
      · next hi => exact hGX _ (range_subset_of_mem_function he.mem_function _
          (value_mem_range he.mem_function hi))
      · exact empty_mem_power X)
  have hVal : ∀ i ∈ K, f ‘ i = e ‘ i := by
    intro i hi
    simpa only [F, if_pos hi] using value_eq_of_kpair_mem hf
      ((hGraph i (IsOrdinal.ω.transitive _ hK _ hi) (F i)).mpr rfl)
  refine ⟨K, hK, f, hf, ?_, ?_, ?_⟩
  · intro i hi
    rw [hVal i hi]
    exact range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  · intro D hD
    obtain ⟨i, hiD⟩ := mem_range_iff.mp (he.2.2.symm ▸ hD)
    have hi := (mem_of_mem_functions he.mem_function hiD).1
    exact ⟨i, hi, (hVal i hi).trans (value_eq_of_kpair_mem he.mem_function hiD)⟩
  · intro i hi j hj hEq
    rw [hVal i hi, hVal j hj] at hEq
    have hInv := congrArg (fun z ↦ (inverse e) ‘ z) hEq
    simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hInv

/-- Enumerating the common base cells makes every original rectangle base
an exact union of disjoint indexed cells. This support representation is
the geometric input to finite matrix cost accounting. -/
theorem exists_realPlaneFiniteRectangle_indexed_base_grid {a b N : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) :
    ∃ C ∈ (realHalfOpenIntervals : V), ∃ K ∈ (ω : V), ∃ f ∈ (℘ (reals : V)) ^ (ω : V),
      (∀ i ∈ K, f ‘ i ∈ (realHalfOpenIntervals : V)) ∧
      (∀ i ∈ K, f ‘ i ⊆ C) ∧
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) ∧
      (∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) =
        ⋃ˢ (image f {i ∈ K; f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))})) ∧
      (∀ i ∈ K, ∀ x ∈ f ‘ i,
        realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
          realPlaneFiniteRectangleColumn a b N (f ‘ i)) ∧
      (∀ x, x ∉ C → realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) := by
  obtain ⟨C, hC, G, hG, hBases, hSep, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition hN ha hb
  obtain ⟨K, hK, f, hf, hCells, hCover, hInjective⟩ := exists_finite_subset_padded_sequence hG.2.1
    (fun D hD ↦ mem_power_iff.mpr (realHalfOpenIntervals_isSemiring.1 D (hG.1 D hD)))
  have hCellSub : ∀ i ∈ K, f ‘ i ⊆ C := by
    intro i hi x hx
    exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨f ‘ i, hCells i hi, hx⟩
  refine ⟨C, hC, K, hK, f, hf, fun i hi ↦ hG.1 _ (hCells i hi), hCellSub, ?_, ?_, ?_, hOutside⟩
  · intro i hi j hj hij
    exact hG.2.2.2 _ (hCells i hi) _ (hCells j hj)
      (fun hh ↦ hij (hInjective i hi j hj hh))
  · intro j hj
    ext x
    constructor
    · intro hx
      have hxC := hBases j hj x hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
      obtain ⟨i, hi, hVal⟩ := hCover D hD
      have hIn : D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) := by
        rcases hSep j hj D hD with hIn | hOut
        · exact hIn
        · exact False.elim (hOut x hxD hx)
      obtain ⟨E, _, hiE⟩ := exists_of_mem_function hf i (IsOrdinal.ω.transitive _ hK _ hi)
      have hED : E = D := (value_eq_of_kpair_mem hf hiE).symm.trans hVal
      refine mem_sUnion_iff.mpr ⟨E, mem_image_iff.mpr ⟨i, ?_, hiE⟩, hED.symm ▸ hxD⟩
      exact mem_sep_iff.mpr ⟨hi, hVal.symm ▸ hIn⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      have hIn := (mem_sep_iff.mp hi).2
      exact hIn x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  · intro i hi
    exact hConstant _ (hCells i hi)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem finiteRectangle_verticalTerm_definable (a b N D : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    ((i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∨
    (¬ (i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧ z = ∅)) := by
    definability
  apply hd.of_iff
  intro v
  dsimp
  split <;> simp_all

/-- A grid column's outer length is bounded by the finite sum of the
active rectangles' vertical lengths. This is derived from finite outer
subadditivity, with repeated and overlapping vertical intervals counted. -/
theorem IsOuterMeasureOn.exists_realPlaneFiniteRectangle_column_majorant
    {μ a b N : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (D : V) :
    ∃ s p, IsRealPartialSumSequence s p ∧
      (∀ i ∈ (ω : V), s ‘ i = if i ∈ N ∧
        D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
          μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) else realZero) ∧
      extendedNonnegativeRealLE (μ ‘ (realPlaneFiniteRectangleColumn a b N D)) (p ‘ N) := by
  classical
  let Active : V → Prop := fun i ↦ i ∈ N ∧
    D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))
  let Vertical : V → V := fun i ↦
    realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))
  let F : V → V := fun i ↦ if Active i then μ ‘ (Vertical i) else realZero
  have hFd : ℒₛₑₜ-function₁[V] F := finiteRectangle_heightTerm_definable μ a b N D
  have hVerticalX : ∀ i, Vertical i ⊆ (reals : V) :=
    fun i x hx ↦ (mem_realHalfOpenInterval.mp hx).1
  have hVerticalReal : ∀ i ∈ N, μ ‘ (Vertical i) ∈ (reals : V) := by
    intro i hi
    have hai := range_subset_of_mem_function ha _ (value_mem_range ha hi)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hi)
    have ha1 := range_subset_of_mem_function hai _ (value_mem_range hai (by simp : (1 : V) ∈ (2 : V)))
    have hb1 := range_subset_of_mem_function hbi _ (value_mem_range hbi (by simp : (1 : V) ∈ (2 : V)))
    rw [show Vertical i = realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) from rfl,
      hMass _ ha1 _ hb1]
    exact realHalfOpenSideLength_mem_reals ha1 hb1
  have hFReal : ∀ i ∈ (ω : V), F i ∈ (reals : V) := by
    intro i _
    dsimp [F]
    split
    · next hi => exact hVerticalReal i hi.1
    · exact realZero_mem_reals
  obtain ⟨s, hs, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ω reals F hFd hFReal
  have hVal : ∀ i ∈ (ω : V), s ‘ i = F i :=
    fun i hi ↦ value_eq_of_kpair_mem hs ((hGraph i hi _).mpr rfl)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hs
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (s ‘ i) := by
    intro i hi
    rw [hVal i hi]
    dsimp [F]
    split
    · next hActive =>
      exact (zero_extendedNonnegativeRealLE (hμ.value_mem (hVerticalX i))).to_realLE
        (hVerticalReal i hActive.1)
    · exact realLE_refl realZero_mem_reals
  let S : V → V := fun i ↦ if Active i then Vertical i else ∅
  have hSd : ℒₛₑₜ-function₁[V] S := finiteRectangle_verticalTerm_definable a b N D
  obtain ⟨f, hf, hSGraph⟩ := graph_exists_mem_function_of_definableFunction
    ω (℘ (reals : V)) S hSd (by
      intro i _
      dsimp [S]
      split
      · exact mem_power_iff.mpr (hVerticalX i)
      · exact empty_mem_power reals)
  have hSVal : ∀ i ∈ (ω : V), f ‘ i = S i :=
    fun i hi ↦ value_eq_of_kpair_mem hf ((hSGraph i hi _).mpr rfl)
  have hTerms : ∀ i ∈ (ω : V), s ‘ i = μ ‘ (f ‘ i) := by
    intro i hi
    rw [hVal i hi, hSVal i hi]
    dsimp [F, S]
    split
    · rfl
    · exact hμ.2.1.symm
  have hCover : realPlaneFiniteRectangleColumn a b N D ⊆ subsetSequencePartialUnion reals f N := by
    intro y hy
    obtain ⟨i, hi, hIn, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    apply mem_subsetSequencePartialUnion.mpr
    refine ⟨(mem_realHalfOpenInterval.mp hy).1, i, hi, ?_⟩
    rw [hSVal i hiω]
    change y ∈ if Active i then Vertical i else ∅
    rw [if_pos (show Active i from ⟨hi, hIn⟩)]
    exact hy
  refine ⟨s, p, hp, hVal, ?_⟩
  exact hμ.finite_cover_le_partialSum hf (hp.to_extended_partial hNonneg) hTerms hN hCover

/-- Any running-sum witness for the canonical height terms gives the same
column majorant. No constraints on a different summation convention are
introduced. -/
theorem IsOuterMeasureOn.realPlaneFiniteRectangle_column_le_height_partialSum
    {μ a b N D s p : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hp : IsRealPartialSumSequence s p)
    (hTerms : ∀ j ∈ (ω : V), s ‘ j = if j ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) then
        μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))) else realZero) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneFiniteRectangleColumn a b N D)) (p ‘ N) := by
  obtain ⟨t, q, hq, ht, hBound⟩ :=
    hμ.exists_realPlaneFiniteRectangle_column_majorant hMass hN ha hb D
  have hEq : s = t := by
    apply function_ext hp.1 hq.1
    intro j hj y _ hjy
    have hty : t ‘ j = y := (ht j hj).trans ((hTerms j hj).symm.trans
      (value_eq_of_kpair_mem hp.1 hjy))
    obtain ⟨z, _, hjz⟩ := exists_of_mem_function hq.1 j hj
    exact ((value_eq_of_kpair_mem hq.1 hjz).symm.trans hty) ▸ hjz
  rw [← hEq] at hq
  rwa [hq.value_unique hp N hN] at hBound

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem finiteRectangle_heightRowRelation_definable (μ a b N f : V) :
    ℒₛₑₜ-relation[V] (fun i t ↦ ∀ j ∈ (ω : V),
      ((j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
        t ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) ∧
      (¬ (j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
        t ‘ j = realZero)) := by
  unfold realZero
  definability

/-- All finite grid-cell height rows and their running sums can be built
internally. This finite witness selection is a ZF theorem, not an added
choice hypothesis. Each row majorizes its actual column section mass. -/
theorem IsOuterMeasureOn.exists_realPlaneFiniteRectangle_height_rows
    {μ a b N I : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hI : IsFinite I) (f : V) :
    ∃ T ∈ ((reals : V) ^ (ω : V)) ^ I, ∃ P ∈ ((reals : V) ^ (ω : V)) ^ I,
      ∀ i ∈ I, IsRealPartialSumSequence (T ‘ i) (P ‘ i) ∧
        (∀ j ∈ (ω : V), (T ‘ i) ‘ j = if j ∈ N ∧
          f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) then
            μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))) else realZero) ∧
        extendedNonnegativeRealLE (μ ‘ (realPlaneFiniteRectangleColumn a b N (f ‘ i))) ((P ‘ i) ‘ N) := by
  let R : V → V → Prop := fun i t ↦ ∀ j ∈ (ω : V),
    ((j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
      t ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) ∧
    (¬ (j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
      t ‘ j = realZero)
  have hTotal : ∀ i ∈ I, ∃ t ∈ (reals : V) ^ (ω : V), R i t := by
    intro i _
    obtain ⟨t, p, hp, hTerms, _⟩ :=
      hμ.exists_realPlaneFiniteRectangle_column_majorant hMass hN ha hb (f ‘ i)
    refine ⟨t, hp.1, ?_⟩
    intro j hj
    constructor
    · intro hActive
      simpa only [if_pos hActive] using hTerms j hj
    · intro hInactive
      simpa only [if_neg hInactive] using hTerms j hj
  obtain ⟨T, hT, hEntries⟩ := exists_function_on_finite_of_definableRelation hI
    (finiteRectangle_heightRowRelation_definable μ a b N f) hTotal
  obtain ⟨P, hP, hRows⟩ := exists_realPartialSumRows_of_finite hI hT
  refine ⟨T, hT, P, hP, ?_⟩
  intro i hi
  have hTerms : ∀ j ∈ (ω : V), (T ‘ i) ‘ j = if j ∈ N ∧
      f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) then
        μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))) else realZero := by
    intro j hj
    by_cases hActive : j ∈ N ∧
        f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))
    · rw [if_pos hActive]
      exact (hEntries i hi j hj).1 hActive
    · rw [if_neg hActive]
      exact (hEntries i hi j hj).2 hActive
  exact ⟨hRows i hi, hTerms,
    hμ.realPlaneFiniteRectangle_column_le_height_partialSum hMass hN ha hb (hRows i hi) hTerms⟩

/-- Incidence of common scalar grid cells with the original rectangle
bases. Keeping the relation as an internal set permits matrix rearrangement
without any externally supplied relation or cost inequality. -/
noncomputable def realPlaneFiniteRectangleIncidence (a b N K f : V) : V :=
  {z ∈ K ×ˢ N; f ‘ (kpair.π₁ z) ⊆
    realHalfOpenInterval ((a ‘ (kpair.π₂ z)) ‘ (0 : V)) ((b ‘ (kpair.π₂ z)) ‘ (0 : V))}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realPlaneFiniteRectangleIncidence {a b N K f i j : V} :
    ⟨i, j⟩ₖ ∈ realPlaneFiniteRectangleIncidence a b N K f ↔ i ∈ K ∧ j ∈ N ∧
      f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) := by
  simp only [realPlaneFiniteRectangleIncidence, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem realHalfOpenInterval_mass_mem_reals {μ I : V}
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hI : I ∈ (realHalfOpenIntervals : V)) : μ ‘ I ∈ (reals : V) := by
  obtain ⟨l, hl, u, hu, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  rw [hMass l hl u hu]
  exact realHalfOpenSideLength_mem_reals hl hu

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem endpoint_interval_mem {a b N j k : V}
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hj : j ∈ N) (hk : k ∈ (2 : V)) :
    realHalfOpenInterval ((a ‘ j) ‘ k) ((b ‘ j) ‘ k) ∈ (realHalfOpenIntervals : V) := by
  have haj := range_subset_of_mem_function ha _ (value_mem_range ha hj)
  have hbj := range_subset_of_mem_function hb _ (value_mem_range hb hj)
  exact mem_realHalfOpenIntervals.mpr ⟨_, range_subset_of_mem_function haj _
    (value_mem_range haj hk), _, range_subset_of_mem_function hbj _ (value_mem_range hbj hk), rfl⟩

/-- Source volume equals vertical outer length times base outer length,
using only exact scalar interval values and the checked two-coordinate
volume factorization. -/
theorem realPlaneRectangle_volume_eq_height_mul_base_mass {μ a b : V}
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    realBoxVolume (2 : V) a b =
      realMul (μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))))
        (μ ‘ (realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)))) := by
  have ha0 := range_subset_of_mem_function ha _ (value_mem_range ha (by simp : (0 : V) ∈ (2 : V)))
  have hb0 := range_subset_of_mem_function hb _ (value_mem_range hb (by simp : (0 : V) ∈ (2 : V)))
  have ha1 := range_subset_of_mem_function ha _ (value_mem_range ha (by simp : (1 : V) ∈ (2 : V)))
  have hb1 := range_subset_of_mem_function hb _ (value_mem_range hb (by simp : (1 : V) ∈ (2 : V)))
  rw [realBoxVolume_two_dimension ha hb, hMass _ ha0 _ hb0, hMass _ ha1 _ hb1]
  exact realMul_comm (realHalfOpenSideLength_mem_reals ha0 hb0)
    (realHalfOpenSideLength_mem_reals ha1 hb1)

theorem exists_realPlane_rectangle_base_height_data {μ a b N : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) :
    ∃ g ∈ (℘ (reals : V)) ^ N, ∃ w ∈ (reals : V) ^ N,
      (∀ j ∈ N, g ‘ j = realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) ∧
      (∀ j ∈ N, w ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) ∧
      (∀ j ∈ N, realLE realZero (w ‘ j)) := by
  obtain ⟨g, hg, hGGraph⟩ := graph_exists_mem_function_of_definableFunction N (℘ (reals : V))
    (fun j ↦ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)))
    (by definability) (fun j _ ↦ mem_power_iff.mpr
      (fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1))
  obtain ⟨w, hw, hWGraph⟩ := graph_exists_mem_function_of_definableFunction N reals
    (fun j ↦ μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))))
    (by definability) (fun j hj ↦ realHalfOpenInterval_mass_mem_reals hMass (endpoint_interval_mem ha hb hj (by simp)))
  have hW : ∀ j ∈ N, w ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))) :=
    fun j hj ↦ value_eq_of_kpair_mem hw ((hWGraph j hj _).mpr rfl)
  refine ⟨g, hg, w, hw, fun j hj ↦ value_eq_of_kpair_mem hg ((hGGraph j hj _).mpr rfl), hW, ?_⟩
  intro j hj
  rw [hW j hj]
  exact (zero_extendedNonnegativeRealLE (hμ.value_mem
    (fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1))).to_realLE
    (realHalfOpenInterval_mass_mem_reals hMass (endpoint_interval_mem ha hb hj (by simp)))

private noncomputable def incidenceColumn (R K j : V) : V :=
  {i ∈ K; ⟨i, j⟩ₖ ∈ R}

private noncomputable def coefficientLevel (α K r : V) : V :=
  {i ∈ K; realLE r (α ‘ i)}

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem coefficient_sequence_definable (P N : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ (P ‘ i) ‘ N) :=
  Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) (.const P) (.projection 0)) (.const N)

/-- Concrete finite rectangle-cover weak-type bound. Arbitrary overlaps
of both base intervals and vertical intervals are permitted. A common
disjoint base grid, finite outer subadditivity on its columns, and exact
finite matrix cost accounting charge each original rectangle its own volume.
No integration identity, choice principle, or extra area axiom is assumed. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_volume_bound
    {μ a b N c p r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (realPlaneSectionLevelCoordinates μ
      (realPlaneFiniteRectangleUnion a b N) r))) (p ‘ N) := by
  obtain ⟨C, hC, K, hK, f, hf, hCells, hCellSub, hDisjoint, hBaseSupports, hConstant, _⟩ :=
    exists_realPlaneFiniteRectangle_indexed_base_grid hN ha hb
  obtain ⟨g, hg, w, hw, hBaseVal, hWeightVal, hWeightNonneg⟩ :=
    exists_realPlane_rectangle_base_height_data hμ hMass ha hb
  obtain ⟨T, hT, P, hP, hHeightRows⟩ :=
    hμ.exists_realPlaneFiniteRectangle_height_rows hMass hN ha hb (IsFinite.of_mem_ω hK) f
  obtain ⟨α, hα, hAGraph⟩ := graph_exists_mem_function_of_definableFunction K reals
    (fun i ↦ (P ‘ i) ‘ N) (coefficient_sequence_definable P N) (fun i hi ↦
      range_subset_of_mem_function (hHeightRows i hi).1.2.1 _
        (value_mem_range (hHeightRows i hi).1.2.1 hN))
  have hTotals : ∀ i ∈ K, α ‘ i = (P ‘ i) ‘ N :=
    fun i hi ↦ value_eq_of_kpair_mem hα ((hAGraph i hi _).mpr rfl)
  let R : V := realPlaneFiniteRectangleIncidence a b N K f
  have hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = if ⟨i, j⟩ₖ ∈ R then w ‘ j else realZero := by
    intro i hi j hj
    rw [(hHeightRows i hi).2.1 j (IsOrdinal.ω.transitive _ hN _ hj)]
    by_cases hIn : f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))
    · have hR : ⟨i, j⟩ₖ ∈ R := mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi, hj, hIn⟩
      rw [if_pos ⟨hj, hIn⟩, if_pos hR, hWeightVal j hj]
    · have hR : ⟨i, j⟩ₖ ∉ R :=
        fun hh ↦ hIn (mem_realPlaneFiniteRectangleIncidence.mp hh).2.2
      rw [if_neg (fun hh ↦ hIn hh.2), if_neg hR]
  have hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (image f (incidenceColumn R K j)) := by
    intro j hj
    rw [hBaseVal j hj, hBaseSupports j hj]
    congr 2
    ext i
    simp only [incidenceColumn, mem_sep_iff]
    exact ⟨fun hi ↦ ⟨hi.1, mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi.1, hj, hi.2⟩⟩,
      fun hi ↦ ⟨hi.1, (mem_realPlaneFiniteRectangleIncidence.mp hi.2).2.2⟩⟩
  have hWeightedCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)) := by
    intro j hj
    rw [hCosts j hj, hWeightVal j hj, hBaseVal j hj]
    exact realPlaneRectangle_volume_eq_height_mul_base_mass hMass
      (range_subset_of_mem_function ha _ (value_mem_range ha hj))
      (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hMarkov := hμ.finite_grid_simple_markov hf hp hK hN
    (fun i hi ↦ hIntervals _ (hCells i hi)) hDisjoint
    (fun i hi ↦ realHalfOpenInterval_mass_mem_reals hMass (hCells i hi)) hWeightNonneg
    (fun i hi ↦ (hHeightRows i hi).1) hEntries hTotals hSupports hWeightedCosts hr
  let S : V := ⋃ˢ (image f (coefficientLevel α K r))
  have hSC : S ⊆ C := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact hCellSub i (mem_sep_iff.mp hi).1 x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  have hLevelSub : realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆ S := by
    intro x hx
    obtain ⟨_, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
    have hSectionNe : realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x ≠ ∅ := by
      intro hEmpty
      rw [hEmpty, hμ.2.1] at hLevel
      exact realLT_not_reverse_realLE hr (hLevel.to_realLE realZero_mem_reals)
    obtain ⟨y, hy⟩ := ne_empty_iff_isNonempty.mp hSectionNe
    obtain ⟨j, hj, hxBase, _⟩ := mem_realPlaneVerticalSection_finiteRectangleUnion.mp hy
    have hxg : x ∈ g ‘ j := (hBaseVal j hj).symm ▸ hxBase
    rw [hSupports j hj] at hxg
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxg
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    have hiK := (mem_sep_iff.mp hi).1
    have hxCell : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiD).symm ▸ hxD
    rw [hConstant i hiK x hxCell] at hLevel
    have hColumnBound := (hHeightRows i hiK).2.2
    rw [← hTotals i hiK] at hColumnBound
    have hThreshold := (extendedNonnegativeRealLE_trans hLevel hColumnBound).to_realLE
      (range_subset_of_mem_function hα _ (value_mem_range hα hiK))
    exact mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨i, mem_sep_iff.mpr ⟨hiK, hThreshold⟩, hiD⟩, hxD⟩
  have hCX := realHalfOpenIntervals_isSemiring.1 C hC
  exact (hμ.realMass_mul_le_of_subset
    (show realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆ (reals : V) from sep_subset)
    (subset_trans hSC hCX) hLevelSub
    (hμ.value_real_of_subset_finite hCX hSC (realHalfOpenInterval_mass_mem_reals hMass hC)) hr hMarkov).2

/-- Finite rectangle-cover estimate together with measurable and finite
stage-level properties, ready for increasing-union continuation. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_estimate
    {μ a b N c p r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    IsOuterMeasureMeasurable μ reals (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) ∧
    μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) ∈ (reals : V) ∧
    realLE (realMul r (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r))) (p ‘ N) :=
  ⟨hμ.realPlane_finiteRectangle_section_level_measurable hIntervals hN ha hb hr,
    hμ.realPlane_finiteRectangle_section_level_value_real hMass hN ha hb hr,
    hμ.realPlane_finiteRectangle_section_level_volume_bound hIntervals hMass hN ha hb hp hCosts hr⟩

end LO.FirstOrder.SetTheory
