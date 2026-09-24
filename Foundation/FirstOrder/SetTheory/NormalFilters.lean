module

public import Foundation.FirstOrder.SetTheory.NonstationaryDiagonal
public import Foundation.FirstOrder.SetTheory.OrdinalFunctionClosure
public import Foundation.FirstOrder.SetTheory.NormalFunctionRange

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Normality means closure under diagonal intersections of internal sequences.
Containing all final segments is a separate hypothesis. -/
def IsNormalFilterOn (F α : V) : Prop :=
  IsOrdinal α ∧ IsFilterOn F α ∧
    ∀ D ∈ F ^ α, diagonalIntersection D α ∈ F

/-- The dual notion: an ideal closed under diagonal unions. -/
def IsNormalIdealOn (I α : V) : Prop :=
  IsOrdinal α ∧ IsIdealOn I α ∧
    ∀ D ∈ I ^ α, diagonalUnion D α ∈ I

def ContainsFinalSegments (F α : V) : Prop := ∀ i ∈ α, α \ succ i ∈ F

instance IsNormalFilterOn.definable : ℒₛₑₜ-relation[V] IsNormalFilterOn := by
  unfold IsNormalFilterOn
  definability
instance IsNormalIdealOn.definable : ℒₛₑₜ-relation[V] IsNormalIdealOn := by
  unfold IsNormalIdealOn
  definability
instance ContainsFinalSegments.definable : ℒₛₑₜ-relation[V] ContainsFinalSegments := by
  unfold ContainsFinalSegments
  definability

/-- Removing a set whose complement is in the filter does not change membership.
This handles the zero convention, and more generally bounded modifications. -/
theorem IsFilterOn.sdiff_mem_iff {F α A B : V} (hF : IsFilterOn F α)
    (hA : A ⊆ α) (hB : α \ B ∈ F) : A \ B ∈ F ↔ A ∈ F := by
  constructor
  · intro h
    exact hF.upward _ h _ (fun x hx ↦ (mem_sdiff_iff.mp hx).1) hA
  · intro h
    have he : A \ B = A ∩ (α \ B) := by
      apply mem_ext
      intro x
      simp only [mem_sdiff_iff, mem_inter_iff]
      exact ⟨fun hx ↦ ⟨hx.1, hA x hx.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
    exact he.symm ▸ hF.inter_mem _ h _ hB

theorem IsIdealOn.union_mem_iff_of_mem {I α A B : V} (hI : IsIdealOn I α)
    (hB : B ∈ I) : A ∪ B ∈ I ↔ A ∈ I := by
  constructor
  · intro h
    exact hI.downward _ h _ (fun x hx ↦ mem_union_iff.mpr (Or.inl hx))
  · exact fun h ↦ hI.union_mem _ h _ hB

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsNormalFilterOn.dual_isNormalIdeal {F α : V} (hF : IsNormalFilterOn F α) :
    IsNormalIdealOn (dualSetIdeal F α) α := by
  refine ⟨hF.1, hF.2.1.dual_isIdeal, ?_⟩
  intro D hD
  have hv (i : V) (hi : i ∈ α) : α \ (D ‘ i) ∈ F :=
    (mem_dualSetIdeal.mp (range_subset_of_mem_function hD _ (value_mem_range hD hi))).2
  obtain ⟨E, hE, hs⟩ := graph_exists_mem_function_of_definableFunction α F
    (fun i ↦ α \ (D ‘ i)) (by definability) hv
  have he (i : V) (hi : i ∈ α) : E ‘ i = α \ (D ‘ i) :=
    value_eq_of_kpair_mem hE ((hs i hi _).mpr rfl)
  exact mem_dualSetIdeal.mpr ⟨fun x hx ↦ (mem_diagonalUnion.mp hx).1,
    (compl_diagonalUnion hF.1 he).symm ▸ hF.2.2 E hE⟩

theorem clubFilter_isNormal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsNormalFilterOn (clubFilter κ) κ := by
  refine ⟨hκ.1, clubFilter_isFilter hκ hreg hω, fun D hD ↦ ?_⟩
  exact diagonalIntersection_mem_clubFilter hAC hκ hreg hω
    (fun i hi ↦ range_subset_of_mem_function hD _ (value_mem_range hD hi))

theorem nonstationaryIdeal_isNormal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsNormalIdealOn (nonstationaryIdeal κ) κ :=
  (clubFilter_isNormal hAC hκ hreg hω).dual_isNormalIdeal

theorem clubFilter_containsFinalSegments {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) : ContainsFinalSegments (clubFilter κ) κ := by
  intro i hi
  exact (mem_nonstationaryIdeal.mp
    (bounded_nonstationary hκ hω hi (subset_refl (succ i)))).2

/-- With the existing convention the diagonal also contains zero.
Removing just zero gives exactly the nonzero limit ordinals. -/
theorem diagonalIntersection_successor_tails {D κ : V} (hκ : IsOrdinal κ)
    (hD : ∀ i ∈ κ, D ‘ i = κ \ succ (succ i)) :
    diagonalIntersection D κ \ succ (0 : V) = limitOrdinalsBelow κ := by
  apply mem_ext
  intro δ
  constructor
  · intro hδ
    obtain ⟨hδ, hn⟩ := mem_sdiff_iff.mp hδ
    obtain ⟨hδκ, hall⟩ := mem_diagonalIntersection.mp hδ
    refine mem_limitOrdinalsBelow.mpr ⟨hδκ, hκ.of_mem hδκ, ?_, ?_⟩
    · intro he
      exact hn (he.symm ▸ mem_succ_self (0 : V))
    · rintro ⟨i, he⟩
      have hiδ : i ∈ δ := he.symm ▸ mem_succ_self i
      have hh := hall i hiδ
      rw [hD i (hκ.transitive δ hδκ i hiδ)] at hh
      exact (mem_sdiff_iff.mp hh).2 (he.symm ▸ mem_succ_self (succ i))
  · intro hδ
    obtain ⟨hδκ, hl⟩ := mem_limitOrdinalsBelow.mp hδ
    refine mem_sdiff_iff.mpr ⟨mem_diagonalIntersection.mpr ⟨hδκ, fun i hi ↦ ?_⟩, ?_⟩
    · rw [hD i (hκ.transitive δ hδκ i hi)]
      exact mem_sdiff_iff.mpr ⟨hδκ,
        (ordinal_not_mem_succ_iff hl.1 (hl.1.of_mem (hl.succ_mem hi))).mpr (hl.succ_mem hi)⟩
    · intro hm
      rcases mem_succ_iff.mp hm with he | hm
      · exact hl.2.1 he
      · simpa [zero_def] using hm

theorem IsNormalFilterOn.limitOrdinals_mem {F κ : V} (hF : IsNormalFilterOn F κ)
    (ht : ContainsFinalSegments F κ) (hκ : IsLimitOrdinal κ) :
    limitOrdinalsBelow κ ∈ F := by
  obtain ⟨D, hD, hs⟩ := graph_exists_mem_function_of_definableFunction κ F
    (fun i ↦ κ \ succ (succ i)) (by definability) (fun i hi ↦ ht _ (hκ.succ_mem hi))
  have he (i : V) (hi : i ∈ κ) : D ‘ i = κ \ succ (succ i) :=
    value_eq_of_kpair_mem hD ((hs i hi _).mpr rfl)
  have h0 : (0 : V) ∈ κ := by
    obtain ⟨i, hi⟩ := ne_empty_iff_isNonempty.mp (show κ ≠ ∅ by simpa [zero_def] using hκ.2.1)
    letI := hκ.1
    letI := hκ.1.of_mem hi
    rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := i) with hm | he | hm
    · exact hκ.1.transitive i hi 0 hm
    · exact he.symm ▸ hi
    · simpa [zero_def] using hm
  rw [← diagonalIntersection_successor_tails hκ.1 he]
  exact (hF.2.1.sdiff_mem_iff (fun x hx ↦ (mem_diagonalIntersection.mp hx).1) (ht 0 h0)).mpr
    (hF.2.2 D hD)

/-- Every normal filter containing the final segments extends the club filter.
The minimality argument itself needs no object-level choice. -/
theorem IsNormalFilterOn.club_mem {F C κ : V} (hF : IsNormalFilterOn F κ)
    (ht : ContainsFinalSegments F κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hC : IsClubInOrdinal C κ) : C ∈ F := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  obtain ⟨f, hn, hiso⟩ := hC.exists_normal_enumeration hκ hreg (hκ.1.transitive _ hω)
  have hf := hn.2.2.2.1.1
  have hfv (i : V) (hi : i ∈ κ) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨D, hD, hs⟩ := graph_exists_mem_function_of_definableFunction κ F
    (fun i ↦ κ \ succ (f ‘ i)) (by definability) (fun i hi ↦ ht _ (hfv i hi))
  have he (i : V) (hi : i ∈ κ) : D ‘ i = κ \ succ (f ‘ i) :=
    value_eq_of_kpair_mem hD ((hs i hi _).mpr rfl)
  apply hF.2.1.upward _
    (hF.2.1.inter_mem _ (hF.limitOrdinals_mem ht hlim) _ (hF.2.2 D hD)) C _ hC.1.2.1
  intro δ hδ
  obtain ⟨hl, hd⟩ := mem_inter_iff.mp hδ
  obtain ⟨hδκ, hl⟩ := mem_limitOrdinalsBelow.mp hl
  have hbound : f ‘ δ ⊆ δ := by
    rw [hn.2.2.2.2 δ hδκ hl]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hiδ, hiy⟩ := mem_image_iff.mp hy
    have hiκ := hκ.1.transitive δ hδκ i hiδ
    have hh := (mem_diagonalIntersection.mp hd).2 i hiδ
    rw [he i hiκ] at hh
    have hfiδ := (ordinal_not_mem_succ_iff hl.1 (hκ.1.of_mem (hfv i hiκ))).mp
      (mem_sdiff_iff.mp hh).2
    exact hl.1.transitive (f ‘ i) hfiδ x ((value_eq_of_kpair_mem hf hiy).symm ▸ hxy)
  have heq : f ‘ δ = δ := subset_antisymm hbound
    (hn.2.2.2.1.index_subset_value hκ.1 hκ.1 hδκ)
  exact heq ▸ range_subset_of_mem_function hiso.mem_function _ (value_mem_range hiso.mem_function hδκ)

theorem IsNormalFilterOn.clubFilter_subset {F κ : V} (hF : IsNormalFilterOn F κ)
    (ht : ContainsFinalSegments F κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) : clubFilter κ ⊆ F := by
  intro A hA
  obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
  exact hF.2.1.upward C (hF.club_mem ht hκ hreg hω hC) A hCA hAκ

end LO.FirstOrder.SetTheory
