module

public import Foundation.FirstOrder.SetTheory.NonstationaryIdeal
public import Foundation.FirstOrder.SetTheory.NormalSequencePowerClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A sequence shorter than cofinality has bounded supremum, without choice. -/
theorem IsLimitOrdinal.sup_range_mem_of_cofinality {κ β f : V}
    (hκ : IsLimitOrdinal κ) (hβ : β ∈ cofinality κ) (hf : f ∈ κ ^ β) :
    ⋃ˢ range f ∈ κ := by
  have hSub : ⋃ˢ range f ⊆ κ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  letI := hκ.1
  letI := IsOrdinal.sUnion (fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hf y hy))
  rcases IsOrdinal.subset_iff.mp hSub with he | hm
  · exact (not_isCofinal_range_of_mem_function_of_mem_cofinality hκ hβ hf
      ⟨range_subset_of_mem_function hf, he⟩).elim
  · exact hm

theorem IsClubInOrdinal.inter_above_of_cofinality {C D κ x : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsLimitOrdinal κ)
    (hω : (ω : V) ∈ cofinality κ) (hx : x ∈ κ) : ∃ δ ∈ C ∩ D, x ∈ δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hC.2 hD.2 hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hκ.sup_range_mem_of_cofinality hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hcn (n : V) (hn : n ∈ (ω : V)) := hC.2.next_spec (hfn n hn)
  have hdn (n : V) (hn : n ∈ (ω : V)) := hD.2.next_spec (hC.1.2.1 _ (hcn n hn).1)
  have hcs (n : V) (hn : n ∈ (ω : V)) : nextClubPoint C (f ‘ n) ∈ f ‘ (succ n) := by
    rw [hfs n hn]
    exact (hdn n hn).2
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hcs n hn) _ (hcn n hn).2
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := by
    intro he
    have hh := he ▸ hxδ
    simpa [zero_def] using hh
  have hLimC : IsOrdinalLimitPoint C δ := by
    refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      have he := value_eq_of_kpair_mem hf hny
      rw [← he] at hzy
      have hcδ := hδord.transitive _ (hfδ (succ n) (ω_succ_closed hn)) _ (hcs n hn)
      exact mem_sUnion_iff.mpr ⟨nextClubPoint C (f ‘ n),
        mem_inter_iff.mpr ⟨(hcn n hn).1, hcδ⟩,
        (hκ.1.of_mem (hC.1.2.1 _ (hcn n hn).1)).transitive _ (hcn n hn).2 z hzy⟩
  have hLimD : IsOrdinalLimitPoint D δ := by
    refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      have he := value_eq_of_kpair_mem hf hny
      rw [← he] at hzy
      have hsD : f ‘ (succ n) ∈ D := by rw [hfs n hn]; exact (hdn n hn).1
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n),
        mem_inter_iff.mpr ⟨hsD, hfδ (succ n) (ω_succ_closed hn)⟩,
        (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hGrow n hn) z hzy⟩
  exact ⟨δ, mem_inter_iff.mpr ⟨hC.1.2.2 δ hδκ hLimC, hD.1.2.2 δ hδκ hLimD⟩, hxδ⟩

theorem IsClubInOrdinal.inter_of_cofinality {C D κ : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsClubInOrdinal (C ∩ D) κ := by
  refine ⟨hC.1.inter hD.1, hκ.1, (hC.1.inter hD.1).2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (hC.1.2.1 y (mem_inter_iff.mp hy).1) x hxy
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := hC.inter_above_of_cofinality hD hκ hω hx
    exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩

theorem clubFamilyStep_spec_of_cofinality {D α κ x : V} (hκ : IsLimitOrdinal κ)
    (hα : α ∈ cofinality κ) (hx : x ∈ κ)
    (hD : ∀ i ∈ α, IsUnboundedInOrdinal (D ‘ i) κ) :
    clubFamilyStep D α κ x ∈ κ ∧ x ∈ clubFamilyStep D α κ x ∧
      ∀ i ∈ α, nextClubPoint (D ‘ i) x ∈ clubFamilyStep D α κ x := by
  have hNext (i : V) (hi : i ∈ α) : nextClubPoint (D ‘ i) x ∈ κ :=
    (hD i hi).2.1 _ ((hD i hi).next_spec hx).1
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction α κ
    (fun i ↦ nextClubPoint (D ‘ i) x) (by definability) hNext
  have hv (i : V) (hi : i ∈ α) : g ‘ i = nextClubPoint (D ‘ i) x :=
    value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  have hr : range g = clubFamilyNextValues D α κ x := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hg hiy).1
      exact mem_clubFamilyNextValues.mpr ⟨range_subset_of_mem_function hg y hy,
        i, hi, (value_eq_of_kpair_mem hg hiy).symm.trans (hv i hi)⟩
    · rintro hy
      obtain ⟨_, i, hi, he⟩ := mem_clubFamilyNextValues.mp hy
      exact ((hv i hi).trans he.symm) ▸ value_mem_range hg hi
  have hSup : ⋃ˢ clubFamilyNextValues D α κ x ∈ κ := hr ▸ hκ.sup_range_mem_of_cofinality hα hg
  have hU : ⋃ˢ insert x (clubFamilyNextValues D α κ x) ∈ κ := by
    have he : ⋃ˢ insert x (clubFamilyNextValues D α κ x) = x ∪ ⋃ˢ clubFamilyNextValues D α κ x := by
      ext y
      simp only [mem_sUnion_iff, mem_insert, mem_union_iff]
      aesop
    letI := hκ.1.of_mem hx
    letI := hκ.1.of_mem hSup
    rw [he]
    rcases IsOrdinal.subset_or_supset (α := x) (β := ⋃ˢ clubFamilyNextValues D α κ x) with hs | hs
    · exact (union_eq_iff_left.mpr hs).symm ▸ hSup
    · exact (union_eq_iff_right.mpr hs).symm ▸ hx
  have hUord := hκ.1.of_mem hU
  have hlim := hκ
  refine ⟨hlim.succ_mem hU, ?_, ?_⟩
  · letI := hκ.1.of_mem hx
    letI := hUord
    have hxm : x ∈ insert x (clubFamilyNextValues D α κ x) := mem_insert.mpr (Or.inl rfl)
    rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hxm) with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)
  · intro i hi
    have hm : nextClubPoint (D ‘ i) x ∈ insert x (clubFamilyNextValues D α κ x) :=
      mem_insert.mpr (Or.inr (mem_clubFamilyNextValues.mpr ⟨hNext i hi, i, hi, rfl⟩))
    letI := hκ.1.of_mem (hNext i hi)
    letI := hUord
    rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hm) with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)

theorem club_indexed_intersection_above_of_cofinality {D α κ x : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) (hα : α ∈ cofinality κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) (hx : x ∈ κ) :
    ∃ δ ∈ intersectionWithin κ (range D), x ∈ δ := by
  have hStep (y : V) (hy : y ∈ κ) := clubFamilyStep_spec_of_cofinality hκ
    hα hy (fun i hi ↦ (hClubs i hi).2)
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (clubFamilyStep D α κ)
    (by
      exact Language.DefinableFunction₄.comp (F := clubFamilyStep)
        (by definability) (by definability) (by definability) (by definability)) hx
    (fun y hy ↦ (hStep y hy).1)
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hκ.sup_range_mem_of_cofinality hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2.1
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := by
    intro he
    have hh : x ∈ (0 : V) := he ▸ hxδ
    simpa [zero_def] using hh
  have hIn (i : V) (hi : i ∈ α) : δ ∈ D ‘ i := by
    apply (hClubs i hi).1.2.2 δ hδκ
    refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      have he := value_eq_of_kpair_mem hf hny
      rw [← he] at hzy
      have hc := (hClubs i hi).2.next_spec (hfn n hn)
      have hcNext : nextClubPoint (D ‘ i) (f ‘ n) ∈ f ‘ (succ n) :=
        (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2.2 i hi
      have hcδ := hδord.transitive _ (hfδ (succ n) (ω_succ_closed hn)) _ hcNext
      exact mem_sUnion_iff.mpr ⟨nextClubPoint (D ‘ i) (f ‘ n), mem_inter_iff.mpr ⟨hc.1, hcδ⟩,
        (hκ.1.of_mem ((hClubs i hi).1.2.1 _ hc.1)).transitive _ hc.2 z hzy⟩
  refine ⟨δ, mem_intersectionWithin.mpr ⟨hδκ, ?_⟩, hxδ⟩
  intro C hC
  obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
  exact value_eq_of_kpair_mem hD hiC ▸ hIn i (mem_of_mem_functions hD hiC).1

theorem club_indexed_intersection_of_cofinality {D α κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) (hα : α ∈ cofinality κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) :
    IsClubInOrdinal (intersectionWithin κ (range D)) κ := by
  have hClosed := closedInOrdinal_intersectionWithin hκ.1 (H := range D) (by
    intro C hC
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    exact value_eq_of_kpair_mem hD hiC ▸ (hClubs i (mem_of_mem_functions hD hiC).1).1)
  refine ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_intersectionWithin.mp hδ).1 x hxδ
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := club_indexed_intersection_above_of_cofinality hκ hω hα hD hClubs hx
    exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩

/-- The set-sized, cardinal-small formulation, including the empty family. All in ZF. -/
theorem club_small_intersection_of_cofinality {H κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ)
    (hH : ∀ C ∈ H, IsClubInOrdinal C κ) (hSmall : H <# cofinality κ) :
    IsClubInOrdinal (intersectionWithin κ H) κ := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration (cofinality_isOrdinal (hasCofinalFunction_of_isLimitOrdinal hκ)) hSmall
  have hef : e ∈ (℘ κ) ^ α := mem_function_of_mem_function_of_subset he.1
    (fun C hC ↦ mem_power_iff.mpr (hH C hC).1.2.1)
  have hClubs : ∀ i ∈ α, IsClubInOrdinal (e ‘ i) κ := fun i hi ↦
    hH _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  have hh := club_indexed_intersection_of_cofinality hκ hω hα hef hClubs
  rw [he.2.2] at hh
  exact hh

theorem clubFilter_isFilter_of_cofinality {κ : V} (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsFilterOn (clubFilter κ) κ := by
  have hlim := hκ
  have hωκ := cofinality_subset_of_isLimitOrdinal hκ _ hω
  constructor
  · intro A hA
    exact (mem_clubFilter.mp hA).1
  · exact hlim.club_self.mem_clubFilter
  · intro he
    obtain ⟨_, C, hC, hCE⟩ := mem_clubFilter.mp he
    obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hωκ)
    exact not_mem_empty (hCE y hy)
  · intro A hA B hB
    obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_clubFilter.mp hB
    refine mem_clubFilter.mpr ⟨fun x hx ↦ hAκ x (mem_inter_iff.mp hx).1,
      C ∩ D, hC.inter_of_cofinality hD hκ hω, ?_⟩
    intro x hx
    exact mem_inter_iff.mpr ⟨hCA x (mem_inter_iff.mp hx).1, hDB x (mem_inter_iff.mp hx).2⟩
  · intro A hA B hAB hBκ
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
    exact mem_clubFilter.mpr ⟨hBκ, C, hC, subset_trans hCA hAB⟩

theorem clubFilter_isCofinalityComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsCardinalCompleteFilterOn (clubFilter κ) κ (cofinality κ) := by
  refine ⟨clubFilter_isFilter_of_cofinality hκ hω, ?_⟩
  intro H hH hSmall
  obtain ⟨q, hq, hChoose⟩ := hAC.exists_power_choiceFunction (℘ κ)
  have hChosen (A : V) (hA : A ∈ H) :
      IsClubInOrdinal (q ‘ (clubsWithin A κ)) κ ∧ (q ‘ (clubsWithin A κ)) ⊆ A := by
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp (hH A hA)
    exact mem_clubsWithin.mp (hChoose _
      (fun D hD ↦ mem_power_iff.mpr (mem_clubsWithin.mp hD).1.1.2.1)
      ⟨C, mem_clubsWithin.mpr ⟨hC, hCA⟩⟩)
  obtain ⟨g, hg, hgSpec⟩ := graph_exists_mem_function_of_definableFunction H (℘ κ)
    (fun A ↦ q ‘ (clubsWithin A κ)) (by definability)
    (fun A hA ↦ mem_power_iff.mpr (hChosen A hA).1.1.2.1)
  have hgVal (A : V) (hA : A ∈ H) : g ‘ A = q ‘ (clubsWithin A κ) :=
    value_eq_of_kpair_mem hg ((hgSpec A hA _).mpr rfl)
  have hClubs : ∀ C ∈ range g, IsClubInOrdinal C κ := by
    intro C hC
    obtain ⟨A, hAC⟩ := mem_range_iff.mp hC
    have hA := (mem_of_mem_functions hg hAC).1
    have he := (value_eq_of_kpair_mem hg hAC).symm.trans (hgVal A hA)
    exact he.symm ▸ (hChosen A hA).1
  have hle : range g ≤# H := hAC.range_cardLE hg
  have hRangeSmall : range g <# cofinality κ :=
    ⟨hle.trans hSmall.1, fun hback ↦ hSmall.2 (hback.trans hle)⟩
  have hClub := club_small_intersection_of_cofinality hκ hω hClubs hRangeSmall
  refine mem_clubFilter.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1,
    intersectionWithin κ (range g), hClub, ?_⟩
  intro x hx
  obtain ⟨hxκ, hxAll⟩ := mem_intersectionWithin.mp hx
  refine mem_intersectionWithin.mpr ⟨hxκ, fun A hA ↦ ?_⟩
  have hxg := hxAll (g ‘ A) (value_mem_range hg hA)
  rw [hgVal A hA] at hxg
  exact (hChosen A hA).2 x hxg

theorem IsUnboundedInOrdinal.exists_limitPoint_above_of_cofinality {A κ x : V}
    (hA : IsUnboundedInOrdinal A κ) (hκ : IsLimitOrdinal κ)
    (hω : (ω : V) ∈ cofinality κ) (hx : x ∈ κ) : ∃ δ ∈ κ, x ∈ δ ∧ IsOrdinalLimitPoint A δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hA hA hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hκ.sup_range_mem_of_cofinality hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hstep (n : V) (hn : n ∈ (ω : V)) : f ‘ (succ n) ∈ A ∧ f ‘ n ∈ f ‘ (succ n) := by
    have h1 := hA.next_spec (hfn n hn)
    have h2 := hA.next_spec (hA.2.1 _ h1.1)
    rw [hfs n hn]
    exact ⟨h2.1, (hκ.1.of_mem (hA.2.1 _ h2.1)).transitive _ h2.2 _ h1.2⟩
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), (hstep n hn).2⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  refine ⟨δ, hδκ, hxδ, hδord, ?_, subset_antisymm ?_ ?_⟩
  · intro he
    have hh : x ∈ (0 : V) := he ▸ hxδ
    simpa [zero_def] using hh
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    obtain ⟨n, hny⟩ := mem_range_iff.mp hy
    have hn := (mem_of_mem_functions hf hny).1
    have he := value_eq_of_kpair_mem hf hny
    rw [← he] at hzy
    exact mem_sUnion_iff.mpr ⟨f ‘ (succ n),
      mem_inter_iff.mpr ⟨(hstep n hn).1, hfδ (succ n) (ω_succ_closed hn)⟩,
      (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hstep n hn).2 z hzy⟩

theorem IsUnboundedInOrdinal.limitPoints_club_of_cofinality {A κ : V} (hA : IsUnboundedInOrdinal A κ)
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsClubInOrdinal (ordinalLimitPoints A κ) κ := by
  refine ⟨ordinalLimitPoints_closed hκ.1, hκ.1, sep_subset, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_ordinalLimitPoints.mp hδ).1 x hxδ
  · intro x hx
    obtain ⟨δ, hδ, hxδ, hlim⟩ := hA.exists_limitPoint_above_of_cofinality hκ hω hx
    exact mem_sUnion_iff.mpr ⟨δ, mem_ordinalLimitPoints.mpr ⟨hδ, hlim⟩, hxδ⟩

theorem nonstationaryIdeal_isIdeal_of_cofinality {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsIdealOn (nonstationaryIdeal κ) κ :=
  (clubFilter_isFilter_of_cofinality hκ hω).dual_isIdeal

theorem nonstationaryIdeal_isCofinalityComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsCardinalCompleteIdealOn (nonstationaryIdeal κ) κ (cofinality κ) :=
  (clubFilter_isCofinalityComplete hAC hκ hω).dual_isCardinalComplete hAC

end LO.FirstOrder.SetTheory

