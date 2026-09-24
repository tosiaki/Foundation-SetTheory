module

public import Foundation.FirstOrder.SetTheory.ClubFilter
public import Foundation.FirstOrder.SetTheory.FilterCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Arbitrary intersections are relative to the ordinal; the empty intersection is the ordinal. -/
theorem closedInOrdinal_intersectionWithin {H κ : V} (hκ : IsOrdinal κ)
    (hH : ∀ C ∈ H, IsClosedInOrdinal C κ) : IsClosedInOrdinal (intersectionWithin κ H) κ := by
  refine ⟨hκ, fun x hx ↦ (mem_intersectionWithin.mp hx).1, ?_⟩
  intro δ hδ hlim
  exact mem_intersectionWithin.mpr ⟨hδ, fun C hC ↦ (hH C hC).2.2 δ hδ
    (hlim.mono (fun x hx ↦ (mem_intersectionWithin.mp hx).2 C hC))⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- An injection into an ordinal supplies a well-order; no choice is required. -/
theorem exists_small_ordinal_enumeration {H κ : V} (hκ : IsOrdinal κ) (hSmall : H <# κ) :
    ∃ α ∈ κ, ∃ e : V, Bijective e α H := by
  obtain ⟨g, hg, hgInj⟩ := hSmall.1
  let Y := range g
  have hY : Y ⊆ κ := range_subset_of_mem_function hg
  letI := hκ
  let hwo := IsOrdinal.wellOrderOn_memRelOn_subset (α := κ) hY
  let α := Ordinal.wellOrderTypeVal (IsOrdinal.memRelOn Y) Y hwo
  have hαord := (Ordinal.wellOrderTypeVal_spec (IsOrdinal.memRelOn Y) Y hwo).1
  have hακ : α ⊆ κ := wellOrderTypeVal_memRelOn_subset_subset hY
  obtain ⟨f, hf⟩ := Ordinal.wellOrderType_isOrderIso (S := IsOrdinal.memRelOn Y) (Y := Y) (hSwo := hwo)
  have hαY : α ≋ Y := CardEQ.of_bijective (IsOrderIso.bijective hf)
  have hHY : H ≋ Y := CardEQ.of_bijective ⟨mem_function_range_of_mem_function hg, hgInj, rfl⟩
  have hαH := hαY.trans hHY.symm
  have hαmem : α ∈ κ := by
    letI := hαord
    rcases IsOrdinal.subset_iff.mp hακ with he | hm
    · exact (hSmall.2 (he ▸ hαH.le)).elim
    · exact hm
  obtain ⟨e, he⟩ := hαH.exists_bijective
  exact ⟨α, hαmem, e, he⟩

/-- A general bounded, definable omega iteration, constructed by ordinal recursion. -/
theorem exists_bounded_omega_iteration (F : V → V) (hDef : ℒₛₑₜ-function₁[V] F)
    {X x : V} (hx : x ∈ X) (hF : ∀ y ∈ X, F y ∈ X) :
    ∃ f ∈ X ^ (ω : V), f ‘ 0 = x ∧ ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n) := by
  let S := IsOrdinal.SuccLimitRecursionStep x F
  have hSdef : ℒₛₑₜ-function₁[V] S := IsOrdinal.succLimitRecursionStep_definable x F hDef
  let T := IsOrdinal.transfiniteRecursionValueFn S
  letI hTdef : ℒₛₑₜ-function₁[V] T := IsOrdinal.transfiniteRecursionValueFn_definable S hSdef
  have hT0 : T 0 = x := IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn x F hDef
  have hTS (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) :=
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn x F hDef (IsOrdinal.nat hn)
  have hInv : ∀ n ∈ (ω : V), T n ∈ X := by
    apply naturalNumber_induction (P := fun n ↦ T n ∈ X) (by definability)
    · exact hT0.symm ▸ hx
    · intro n hn ih
      exact (hTS n hn).symm ▸ hF _ ih
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) X T hTdef hInv
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = T n :=
    value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  exact ⟨f, hf, (hv 0 zero_mem_ω).trans hT0, fun n hn ↦
    (hv (succ n) (ω_succ_closed hn)).trans ((hTS n hn).trans (congrArg F (hv n hn).symm))⟩

noncomputable def clubFamilyNextValues (D α κ x : V) : V :=
  sep κ (fun y ↦ ∃ i ∈ α, y = nextClubPoint (D ‘ i) x) (by definability)

@[simp] theorem mem_clubFamilyNextValues {D α κ x y : V} :
    y ∈ clubFamilyNextValues D α κ x ↔ y ∈ κ ∧ ∃ i ∈ α, y = nextClubPoint (D ‘ i) x := mem_sep_iff

instance clubFamilyNextValues.definable : ℒₛₑₜ-function₄[V] clubFamilyNextValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H D α κ x ↦ ∀ y, y ∈ H ↔
      y ∈ κ ∧ ∃ i ∈ α, y = nextClubPoint (D ‘ i) x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = clubFamilyNextValues (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_clubFamilyNextValues]

/-- Adjoining x makes the step strict even for an empty family. -/
noncomputable def clubFamilyStep (D α κ x : V) : V :=
  succ (⋃ˢ (insert x (clubFamilyNextValues D α κ x)))

instance clubFamilyStep.definable : ℒₛₑₜ-function₄[V] clubFamilyStep := by
  unfold clubFamilyStep
  apply Language.DefinableFunction₁.comp (F := succ)
  apply Language.DefinableFunction₁.comp (F := sUnion)
  apply Language.DefinableFunction₂.comp (F := insert)
  · definability
  · exact Language.DefinableFunction₄.comp (F := clubFamilyNextValues)
      (by definability) (by definability) (by definability) (by definability)

theorem clubFamilyStep_spec {D α κ x : V} (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ⊆ κ) (hα : α ∈ κ) (hx : x ∈ κ)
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
  have hSup : ⋃ˢ clubFamilyNextValues D α κ x ∈ κ := hr ▸ hreg.sup_range_mem hκ hω hα hg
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
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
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

end LO.FirstOrder.SetTheory
