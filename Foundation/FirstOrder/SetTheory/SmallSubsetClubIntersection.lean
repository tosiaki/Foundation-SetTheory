module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClub
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def smallSubsetClubChoices (q H X κ a : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun b ↦ ∃ C ∈ H, b = q ‘ ⟨C, a⟩ₖ) (by definability)

@[simp] theorem mem_smallSubsetClubChoices {q H X κ a b : V} :
    b ∈ smallSubsetClubChoices q H X κ a ↔
      b ∈ subsetsBelowCardinality X κ ∧ ∃ C ∈ H, b = q ‘ ⟨C, a⟩ₖ := mem_sep_iff

instance smallSubsetClubChoices.definable (q H X κ : V) :
    ℒₛₑₜ-function₁[V] (smallSubsetClubChoices q H X κ) := by
  have hd : ℒₛₑₜ-relation[V] (fun B a ↦ ∀ b, b ∈ B ↔
      b ∈ subsetsBelowCardinality X κ ∧ ∃ C ∈ H, b = q ‘ ⟨C, a⟩ₖ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetClubChoices q H X κ (v 1) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubChoices]

theorem smallSubsets_club_intersection (hAC : HasChoice V) {H X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hClubs : ∀ C ∈ H, IsClubInSmallSubsets C X κ) (hSmall : H <# κ) :
    IsClubInSmallSubsets (intersectionWithin (subsetsBelowCardinality X κ) H) X κ := by
  let P := subsetsBelowCardinality X κ
  have hClosed := smallSubsets_closed_intersection hAC hκ hr hω (fun C hC ↦ (hClubs C hC).1)
  refine ⟨hClosed, hClosed.1, fun a ha ↦ ?_⟩
  obtain ⟨q, hq, hqSpec⟩ := hAC.select_definable_relation (H ×ˢ P) P
    (fun p b ↦ b ∈ kpair.π₁ p ∧ kpair.π₂ p ⊆ b) (by definability) (by
      intro p hp
      obtain ⟨C, hC, a, ha, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨b, hb, hab⟩ := (hClubs C hC).2.2 a ha
      exact ⟨b, (hClubs C hC).1.1 b hb, by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hb hab⟩)
  have hqv (C b : V) (hC : C ∈ H) (hb : b ∈ P) :
      q ‘ ⟨C, b⟩ₖ ∈ C ∧ b ⊆ q ‘ ⟨C, b⟩ₖ := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hqSpec _ (kpair_mem_iff.mpr ⟨hC, hb⟩)
  let F : V → V := fun b ↦ b ∪ ⋃ˢ smallSubsetClubChoices q H X κ b
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hFp (b : V) (hb : b ∈ P) : F b ∈ P := by
    have hval (C : V) (hC : C ∈ H) : q ‘ ⟨C, b⟩ₖ ∈ P :=
      (hClubs C hC).1.1 _ (hqv C b hC hb).1
    obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction H P
      (fun C ↦ q ‘ ⟨C, b⟩ₖ) (by definability) hval
    have hEq : range g = smallSubsetClubChoices q H X κ b := by
      apply mem_ext
      intro y
      constructor
      · intro hy
        obtain ⟨C, hCy⟩ := mem_range_iff.mp hy
        have hC := (mem_of_mem_functions hg hCy).1
        exact mem_smallSubsetClubChoices.mpr ⟨range_subset_of_mem_function hg y hy,
          C, hC, (hgg C hC y).mp hCy⟩
      · rintro hy
        obtain ⟨_, C, hC, he⟩ := mem_smallSubsetClubChoices.mp hy
        exact mem_range_iff.mpr ⟨C, (hgg C hC y).mpr he⟩
    have hle := hAC.range_cardLE hg
    have hUnion := hAC.sUnion_mem_subsetsBelowCardinality hκ hr hω
      (range_subset_of_mem_function hg)
      (show range g <# κ from ⟨hle.trans hSmall.1, fun h ↦ hSmall.2 (h.trans hle)⟩)
    rw [hEq] at hUnion
    have hbs := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hb
    have hus := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hUnion
    apply (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
    exact ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hbs.1 x) (hus.1 x),
      hAC.union_cardLT (hκ.1.transitive _ hω) hbs.2 hus.2⟩
  have hFgrow (b : V) : b ⊆ F b := subset_union_left _ _
  have hFchoice (C b : V) (hC : C ∈ H) (hb : b ∈ P) : q ‘ ⟨C, b⟩ₖ ⊆ F b := by
    apply subset_trans (subset_sUnion_of_mem ?_) (subset_union_right _ _)
    exact mem_smallSubsetClubChoices.mpr ⟨(hClubs C hC).1.1 _ (hqv C b hC hb).1, C, hC, rfl⟩
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration F hFd ha hFp
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ P :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hStep (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) :=
    (hfs n hn).symm ▸ hFgrow (f ‘ n)
  have hInc := subsetIncreasing_omega_of_successor hf hStep
  let b := ⋃ˢ range f
  have hb : b ∈ P := (smallSubsets_club_self hAC hκ hr hω).1.2
    ω hω (by intro he; exact not_mem_empty (he ▸ zero_mem_ω)) f hInc
  refine ⟨b, mem_intersectionWithin.mpr ⟨hb, fun C hC ↦ ?_⟩, ?_⟩
  · obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) C
      (fun n ↦ q ‘ ⟨C, f ‘ n⟩ₖ) (by definability) (fun n hn ↦ (hqv C _ hC (hfn n hn)).1)
    have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = q ‘ ⟨C, f ‘ n⟩ₖ :=
      value_eq_of_kpair_mem hg ((hgg n hn _).mpr rfl)
    have hfg (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ g ‘ n :=
      (hgv n hn).symm ▸ (hqv C _ hC (hfn n hn)).2
    have hgf (n : V) (hn : n ∈ (ω : V)) : g ‘ n ⊆ f ‘ (succ n) := by
      rw [hgv n hn, hfs n hn]
      exact hFchoice C _ hC (hfn n hn)
    have hgInc := subsetIncreasing_omega_of_successor hg
      (fun n hn ↦ subset_trans (hgf n hn) (hfg (succ n) (ω_succ_closed hn)))
    have hEq : ⋃ˢ range g = b := by
      apply subset_antisymm
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        obtain ⟨n, hny⟩ := mem_range_iff.mp hy
        have hn := (mem_of_mem_functions hg hny).1
        have hxg : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hny).symm ▸ hxy
        exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hgf n hn x hxg⟩
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        obtain ⟨n, hny⟩ := mem_range_iff.mp hy
        have hn := (mem_of_mem_functions hf hny).1
        have hxf : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hny).symm ▸ hxy
        exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, hfg n hn x hxf⟩
    exact hEq ▸ (hClubs C hC).1.2 ω hω
      (by intro he; exact not_mem_empty (he ▸ zero_mem_ω)) g hgInc
  · rw [← hf0]
    exact subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)

end LO.FirstOrder.SetTheory
