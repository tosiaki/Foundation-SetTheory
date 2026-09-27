module

public import Foundation.FirstOrder.SetTheory.SingularPairBlocks
public import Foundation.FirstOrder.SetTheory.CofinalitySmallUnions
public import Foundation.FirstOrder.SetTheory.BoundedOrdinalRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Assemble cofinally large homogeneous blocks while avoiding all forbidden
sets from earlier blocks. The forbidden map may encode additional constraints. -/
theorem exists_large_pair_homogeneous_of_singular_forbidden (hAC : HasChoice V)
    {κ R B A g : V} (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hg : g ∈ (℘ κ) ^ A) (hSmall : ∀ x ∈ A, g ‘ x <# κ)
    (hAvoid : ∀ x ∈ A, ∀ y ∈ A, y ∉ g ‘ x → insert x ({y} : V) ∈ R)
    (hNoBlue : ¬ ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B) :
    ∃ H, H ⊆ A ∧ H ≋ κ ∧ subsetsOfCardinality H 2 ⊆ R := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hc := cofinality_isCardinal_of_isLimitOrdinal hl
  have hωc := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hl)
  have hωκ : (ω : V) ∈ κ := by
    letI := hc.1
    rcases IsOrdinal.subset_iff.mp hωc with he | hm
    · exact he.symm ▸ hSing
    · exact hκ.1.1.transitive _ hSing _ hm
  obtain ⟨c,hcFam,_hcMono,hcv,_hcNe,hcSup⟩ := hκ.exists_cofinal_cardinal_family
  let M := {H ∈ ℘ A ; subsetsOfCardinality H 2 ⊆ R ∧ ⋃ˢ (g “ H) <# κ}
  have hMA {H : V} (hH : H ∈ M) : H ⊆ A := mem_power_iff.mp (mem_sep_iff.mp hH).1
  have hMR {H : V} (hH : H ∈ M) : subsetsOfCardinality H 2 ⊆ R := (mem_sep_iff.mp hH).2.1
  have hMS {H : V} (hH : H ∈ M) : ⋃ˢ (g “ H) <# κ := (mem_sep_iff.mp hH).2.2
  obtain ⟨q,hq,hqGraph⟩ := graph_exists_mem_function_of_definableFunction M (℘ κ)
    (fun H ↦ ⋃ˢ (g “ H)) (by definability) (by
      intro H hH
      apply mem_power_iff.mpr
      intro z hz
      obtain ⟨D,hD,hzD⟩ := mem_sUnion_iff.mp hz
      obtain ⟨x,hx,hxD⟩ := mem_image_iff.mp hD
      exact mem_power_iff.mp (mem_of_mem_functions hg hxD).2 z hzD)
  have hqv H (hH : H ∈ M) : q ‘ H = ⋃ˢ (g “ H) :=
    value_eq_of_kpair_mem hq ((hqGraph H hH _).mpr rfl)
  let small := subsetsBelowCardinality M (cofinality κ)
  let D : V → V := fun W ↦ ⋃ˢ (q “ W)
  have hD W (hW : W ∈ small) : D W <# κ := by
    have hh := (mem_subsetsBelowCardinality_iff_of_isCardinal hc).mp hW
    have hi := hAC.range_cardLE (restrict_mem_function_of_subset hq hh.1)
    have hs : (q “ W) <# cofinality κ := ⟨hi.trans hh.2.1,fun h ↦ hh.2.2 (h.trans hi)⟩
    apply hAC.sUnion_cardLT_of_lt_cofinality hκ.1 hωκ hs
    intro E hE
    obtain ⟨H,hH,hHE⟩ := mem_image_iff.mp hE
    have he := value_eq_of_kpair_mem hq hHE
    rw [← he,hqv H (hh.1 _ hH)]
    exact hMS (hh.1 _ hH)
  obtain ⟨choose,hChoose,hChooseSpec⟩ := hAC.select_definable_relation
    ((cofinality κ) ×ˢ small) M
    (fun p H ↦ H ⊆ A \ D (kpair.π₂ p) ∧ (c ‘ (kpair.π₁ p)) ≤# H)
    (by unfold D; definability) (by
      intro p hp
      obtain ⟨i,hi,W,hW,rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨H,hH,hBound,hHom,hU⟩ := exists_large_small_forbidden_pair_block hAC hκ hSing
        hPart hA hSize hg hSmall hNoBlue (hD W hW) (hcv i hi)
      refine ⟨H,mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun x hx ↦
        (mem_sdiff_iff.mp (hH x hx)).1),hHom,hU⟩,?_⟩
      simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using And.intro hH hBound)
  have hHistory i (hi : i ∈ cofinality κ) r (hr : r ∈ M ^ i) : range r ∈ small := by
    have hle := hAC.range_cardLE hr
    have hiC := cardLE_of_subset (hc.1.transitive _ hi)
    exact (mem_subsetsBelowCardinality_iff_of_isCardinal hc).mpr
      ⟨range_subset_of_mem_function hr,hle.trans hiC,fun h ↦ hc.2 i hi ⟨hiC,h.trans hle⟩⟩
  let Step : V → V := fun r ↦ choose ‘ (⟨domain r,range r⟩ₖ)
  have hStepDef : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  obtain ⟨F,hF,hFRec⟩ := exists_bounded_ordinal_recursion Step hStepDef hc.1 (by
    intro i hi r hr
    have hp : ⟨domain r,range r⟩ₖ ∈ ((cofinality κ) ×ˢ small) := by
      rw [domain_eq_of_mem_function hr]
      exact kpair_mem_iff.mpr ⟨hi,hHistory i hi r hr⟩
    exact range_subset_of_mem_function hChoose _ (value_mem_range hChoose hp))
  have hFM i (hi : i ∈ cofinality κ) : F ‘ i ∈ M :=
    range_subset_of_mem_function hF _ (value_mem_range hF hi)
  have hFS i (hi : i ∈ cofinality κ) :
      F ‘ i ⊆ A \ D (F “ i) ∧ (c ‘ i) ≤# (F ‘ i) := by
    obtain ⟨r,hr,hRange,hVal⟩ := hFRec i hi
    have hHist := hHistory i hi r hr
    have hp := kpair_mem_iff.mpr ⟨hi,hHist⟩
    have hh := hChooseSpec ⟨i,range r⟩ₖ hp
    simp only [kpair.π₁_kpair,kpair.π₂_kpair] at hh
    have he : F ‘ i = choose ‘ (⟨i,range r⟩ₖ) := by
      rw [hVal]
      unfold Step
      rw [domain_eq_of_mem_function hr]
    rw [← he,hRange] at hh
    exact hh
  let U := ⋃ˢ range F
  have hUA : U ⊆ A := by
    intro x hx
    obtain ⟨H,hH,hxH⟩ := mem_sUnion_iff.mp hx
    exact hMA (range_subset_of_mem_function hF _ hH) _ hxH
  have hSizeU : U ≋ κ := by
    have hp := hAC.card_spec U
    have hSup : indexedCardinalSup c ⊆ card U := hcFam.sup_subset (fun i hi ↦
      (cardLE_iff_subset_of_isCardinal (hcFam.2.2 i hi) hp.1).mp
        ((hFS i hi).2.trans ((cardLE_of_subset
          (subset_sUnion_of_mem (value_mem_range hF hi))).trans hp.2.ge)))
    rw [hcSup] at hSup
    exact ⟨cardLE_of_subset (subset_trans hUA hA),(cardLE_of_subset hSup).trans hp.2.le⟩
  have hCross i (hi : i ∈ cofinality κ) j (hj : j ∈ cofinality κ) (hij : i ∈ j)
      x (hx : x ∈ F ‘ i) y (hy : y ∈ F ‘ j) : insert x ({y} : V) ∈ R := by
    apply hAvoid x (hMA (hFM i hi) _ hx) y (hMA (hFM j hj) _ hy)
    intro hyBad
    have hNot := (mem_sdiff_iff.mp ((hFS j hj).1 y hy)).2
    have hiPair : ⟨i,F ‘ i⟩ₖ ∈ F := by
      obtain ⟨z,_,hiz⟩ := exists_of_mem_function hF i hi
      exact (value_eq_of_kpair_mem hF hiz).symm ▸ hiz
    have hiImage : F ‘ i ∈ (F “ j) := mem_image_iff.mpr ⟨i,hij,hiPair⟩
    have hxPair : ⟨x,g ‘ x⟩ₖ ∈ g := by
      obtain ⟨z,_,hxz⟩ := exists_of_mem_function hg x (hMA (hFM i hi) _ hx)
      exact (value_eq_of_kpair_mem hg hxz).symm ▸ hxz
    have hyU : y ∈ ⋃ˢ (g “ (F ‘ i)) := mem_sUnion_iff.mpr
      ⟨g ‘ x,mem_image_iff.mpr ⟨x,hx,hxPair⟩,hyBad⟩
    exact hNot (mem_sUnion_iff.mpr ⟨⋃ˢ (g “ (F ‘ i)),mem_image_iff.mpr
      ⟨F ‘ i,hiImage,(hqGraph _ (hFM i hi) _).mpr rfl⟩,hyU⟩)
  refine ⟨U,hUA,hSizeU,?_⟩
  intro p hp
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hp
  obtain ⟨I,hI,hxI⟩ := mem_sUnion_iff.mp hx
  obtain ⟨J,hJ,hyJ⟩ := mem_sUnion_iff.mp hy
  obtain ⟨i,hiI⟩ := mem_range_iff.mp hI
  obtain ⟨j,hjJ⟩ := mem_range_iff.mp hJ
  have hi := (mem_of_mem_functions hF hiI).1
  have hj := (mem_of_mem_functions hF hjJ).1
  have hxFi : x ∈ F ‘ i := (value_eq_of_kpair_mem hF hiI).symm ▸ hxI
  have hyFj : y ∈ F ‘ j := (value_eq_of_kpair_mem hF hjJ).symm ▸ hyJ
  letI := hc.1.of_mem hi
  letI := hc.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact hCross i hi j hj hij x hxFi y hyFj
  · exact hMR (hFM j hj) _ (pair_mem_subsetsOfCardinality_two (he ▸ hxFi) hyFj hxy)
  · rw [unordered_pair_comm]
    exact hCross j hj i hi hji y hyFj x hxFi

/-- The sparse-neighborhood branch at a singular cardinal. -/
theorem exists_large_first_color_of_singular (hAC : HasChoice V) {κ R B A : V}
    (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hSmall : ∀ x ∈ A, forwardPairNeighbors B A x <# κ)
    (hNoBlue : ¬ ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B) :
    ∃ H, H ⊆ A ∧ H ≋ κ ∧ subsetsOfCardinality H 2 ⊆ R := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  let bad : V → V := fun x ↦ succ x ∪ forwardPairNeighbors B A x
  have hbad x (hx : x ∈ A) : bad x <# κ := by
    have hs := hl.succ_mem (hA _ hx)
    have hle := cardLE_of_subset (hκ.1.1.transitive _ hs)
    exact hAC.union_cardLT hκ.2.1 ⟨hle,fun h ↦ hκ.1.2 _ hs ⟨hle,h⟩⟩ (hSmall x hx)
  obtain ⟨g,hg,hGraph⟩ := graph_exists_mem_function_of_definableFunction A (℘ κ)
    bad (by unfold bad; definability) (by
      intro x hx
      apply mem_power_iff.mpr
      intro z hz
      rcases mem_union_iff.mp hz with hz | hz
      · exact hκ.1.1.transitive _ (hl.succ_mem (hA _ hx)) _ hz
      · exact hA _ (mem_forwardPairNeighbors.mp hz).1)
  have hv x (hx : x ∈ A) : g ‘ x = bad x := value_eq_of_kpair_mem hg ((hGraph x hx _).mpr rfl)
  apply exists_large_pair_homogeneous_of_singular_forbidden hAC hκ hSing hPart hA hSize hg
    (fun x hx ↦ (hv x hx).symm ▸ hbad x hx) ?_ hNoBlue
  intro x hx y hy hNot
  rw [hv x hx] at hNot
  have hNotSucc : y ∉ succ x := fun h ↦ hNot (mem_union_iff.mpr (Or.inl h))
  have hxy : x ∈ y := by
    letI := hκ.1.1.of_mem (hA _ hx)
    letI := hκ.1.1.of_mem (hA _ hy)
    rcases IsOrdinal.mem_trichotomy (α := x) (β := y) with h | he | h
    · exact h
    · exact False.elim (hNotSucc (he ▸ mem_succ_self x))
    · exact False.elim (hNotSucc (mem_succ_iff.mpr (Or.inr h)))
  have hNotB : insert x ({y} : V) ∉ B := fun h ↦ hNot
    (mem_union_iff.mpr (Or.inr (mem_forwardPairNeighbors.mpr ⟨hy,hxy,h⟩)))
  have hPair := pair_mem_subsetsOfCardinality_two (hA _ hx) (hA _ hy)
    (fun he ↦ mem_irrefl y (he ▸ hxy))
  rw [← hPart.1] at hPair
  exact (mem_union_iff.mp hPair).resolve_right hNotB

/-- The asymmetric pair relation at singular cardinals. -/
theorem HasChoice.asymmetric_pair_partition_of_singular (hAC : HasChoice V) {κ : V}
    (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ) :
    HasAsymmetricPairPartitionRelation κ κ (ω : V) := by
  intro R B hPart
  by_cases hBlue : ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B
  · exact Or.inr hBlue
  · rcases omega_homogeneous_or_small_forward_neighborhoods hAC κ B with h | ⟨A,hA,hSize,hSmall⟩
    · exact False.elim (hBlue h)
    · obtain ⟨H,hH,hHS,hHom⟩ := exists_large_first_color_of_singular hAC hκ hSing hPart hA hSize hSmall hBlue
      exact Or.inl ⟨H,subset_trans hH hA,hHS,hHom⟩

end LO.FirstOrder.SetTheory
