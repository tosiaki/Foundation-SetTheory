module

public import Foundation.FirstOrder.SetTheory.StrongLimit
public import Foundation.FirstOrder.SetTheory.OrdinalFunctionClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def cardinalsBelow (κ : V) : V := sep κ IsCardinal (by definability)
noncomputable def strongLimitsBelow (κ : V) : V := sep κ IsStrongLimitCardinal (by definability)
noncomputable def limitCardinalsBelow (κ : V) : V := sep κ IsLimitCardinal (by definability)

@[simp] theorem mem_cardinalsBelow {κ α : V} :
    α ∈ cardinalsBelow κ ↔ α ∈ κ ∧ IsCardinal α := mem_sep_iff
@[simp] theorem mem_strongLimitsBelow {κ α : V} :
    α ∈ strongLimitsBelow κ ↔ α ∈ κ ∧ IsStrongLimitCardinal α := mem_sep_iff
@[simp] theorem mem_limitCardinalsBelow {κ α : V} :
    α ∈ limitCardinalsBelow κ ↔ α ∈ κ ∧ IsLimitCardinal α := mem_sep_iff

instance cardinalsBelow.definable : ℒₛₑₜ-function₁[V] cardinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsCardinal α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = cardinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_cardinalsBelow]

instance strongLimitsBelow.definable : ℒₛₑₜ-function₁[V] strongLimitsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsStrongLimitCardinal α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = strongLimitsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_strongLimitsBelow]

instance limitCardinalsBelow.definable : ℒₛₑₜ-function₁[V] limitCardinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsLimitCardinal α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = limitCardinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_limitCardinalsBelow]

theorem IsClosedInOrdinal.club_of_contains_club {A C κ : V}
    (hA : IsClosedInOrdinal A κ) (hC : IsClubInOrdinal C κ) (hCA : C ⊆ A) :
    IsClubInOrdinal A κ := by
  refine ⟨hA, hA.1, hA.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hA.1.transitive y (hA.2.1 y hy) x hxy
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hx)
    exact mem_sUnion_iff.mpr ⟨y, hCA y hy, hxy⟩

theorem cardinalsBelow_closed {κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (cardinalsBelow κ) κ := by
  refine ⟨hκ, sep_subset, fun α hα hp ↦ mem_cardinalsBelow.mpr ⟨hα, ?_⟩⟩
  rw [← hp.2.2]
  exact isCardinal_sUnion (fun μ hμ ↦ (mem_cardinalsBelow.mp (mem_inter_iff.mp hμ).1).2)

/-- The cardinals below a limit cardinal form a club, in ZF. -/
theorem IsLimitCardinal.cardinalsBelow_club {κ : V} (hκ : IsLimitCardinal κ) :
    IsClubInOrdinal (cardinalsBelow κ) κ := by
  refine ⟨cardinalsBelow_closed hκ.1.1, hκ.1.1, sep_subset, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨μ, hμ, hxμ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.1.transitive μ (mem_cardinalsBelow.mp hμ).1 x hxμ
  · intro x hx
    exact mem_sUnion_iff.mpr ⟨hartogs x,
      mem_cardinalsBelow.mpr ⟨hκ.hartogs_mem hx, hartogs_isCardinal x⟩,
      ordinal_mem_hartogs (hκ.1.1.of_mem hx)⟩

/-- Positive limit points of cardinals above ω are limit cardinals.
AC is used only to replace an arbitrary Hartogs argument by its cardinal. -/
theorem cardinal_limitPoint_isLimitCardinal (hAC : HasChoice V) {κ α : V}
    (hp : IsOrdinalLimitPoint (cardinalsBelow κ) α) (hω : (ω : V) ⊆ α) :
    IsLimitCardinal α := by
  have hc : IsCardinal α := hp.2.2 ▸ isCardinal_sUnion
    (fun μ hμ ↦ (mem_cardinalsBelow.mp (mem_inter_iff.mp hμ).1).2)
  refine ⟨hc, hω, ?_⟩
  rintro ⟨X, he⟩
  let ν := card X
  have hν := (hAC.card_spec X).1
  have he' : α = hartogs ν := he.trans (hAC.card_spec X).2.hartogs_eq.symm
  have hn : ν ∈ α := he'.symm ▸ (hartogs_least_cardinal_above_of_isCardinal hν).2.1
  obtain ⟨μ, hμ, hnμ⟩ := mem_sUnion_iff.mp (hp.2.2.symm ▸ hn)
  obtain ⟨hμC, hμα⟩ := mem_inter_iff.mp hμ
  have hsub := (hartogs_least_cardinal_above_of_isCardinal hν).2.2 μ
    (mem_cardinalsBelow.mp hμC).2 hnμ
  exact mem_irrefl μ (hsub μ (he' ▸ hμα))

theorem limitCardinalsBelow_closed (hAC : HasChoice V) {κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (limitCardinalsBelow κ) κ := by
  refine ⟨hκ, sep_subset, fun α hα hp ↦ mem_limitCardinalsBelow.mpr ⟨hα, ?_⟩⟩
  apply cardinal_limitPoint_isLimitCardinal hAC
    (hp.mono (fun μ hμ ↦ mem_cardinalsBelow.mpr
      ⟨(mem_limitCardinalsBelow.mp hμ).1, (mem_limitCardinalsBelow.mp hμ).2.1⟩))
  by_contra hn
  have hempty : limitCardinalsBelow κ ∩ α = ∅ := by
    apply mem_ext
    intro μ
    constructor
    · intro hμ
      obtain ⟨hμL, hμα⟩ := mem_inter_iff.mp hμ
      exact (hn (subset_trans (mem_limitCardinalsBelow.mp hμL).2.2.1
        (hp.1.transitive _ hμα))).elim
    · exact fun h ↦ (not_mem_empty h).elim
  apply hp.2.1
  simpa [hempty, zero_def] using hp.2.2.symm

/-- Limit cardinals form a club below a regular uncountable limit cardinal. -/
theorem IsLimitCardinal.limitCardinalsBelow_club {κ : V} (hκ : IsLimitCardinal κ)
    (hAC : HasChoice V) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (limitCardinalsBelow κ) κ := by
  have hC := hκ.cardinalsBelow_club.2.limitPoints_club hκ.1 hreg hω
  obtain ⟨_, D, hD, hd⟩ := mem_nonstationaryIdeal_iff.mp
    (bounded_nonstationary hκ.1 hω hω (subset_refl (succ (ω : V))))
  apply (limitCardinalsBelow_closed hAC hκ.1.1).club_of_contains_club
    (hC.inter hD hκ.1 hreg hω)
  intro α hα
  obtain ⟨hp, hαD⟩ := mem_inter_iff.mp hα
  obtain ⟨hακ, hp⟩ := mem_ordinalLimitPoints.mp hp
  have hωα := (ordinal_not_mem_succ_iff hp.1 isCardinal_ω.1).mp
    (fun h ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hαD, h⟩))
  exact mem_limitCardinalsBelow.mpr ⟨hακ,
    cardinal_limitPoint_isLimitCardinal hAC hp (hp.1.transitive _ hωα)⟩

theorem strongLimitsBelow_closed {κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (strongLimitsBelow κ) κ := by
  refine ⟨hκ, sep_subset, fun α hα hp ↦ mem_strongLimitsBelow.mpr ⟨hα, ?_⟩⟩
  have hc : IsCardinal α := hp.2.2 ▸ isCardinal_sUnion
    (fun μ hμ ↦ (mem_strongLimitsBelow.mp (mem_inter_iff.mp hμ).1).2.1)
  have hne : ∃ x, x ∈ α := by
    by_contra hn
    push_neg at hn
    apply hp.2.1
    apply mem_ext
    intro x
    simp [hn x, zero_def]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨μ, hμ, _⟩ := mem_sUnion_iff.mp (hp.2.2.symm ▸ hx)
  obtain ⟨hμS, hμα⟩ := mem_inter_iff.mp hμ
  refine ⟨hc, subset_trans (mem_strongLimitsBelow.mp hμS).2.2.1 (hp.1.transitive _ hμα), ?_⟩
  intro ν hν hνC
  obtain ⟨ρ, hρ, hνρ⟩ := mem_sUnion_iff.mp (hp.2.2.symm ▸ hν)
  obtain ⟨hρS, hρα⟩ := mem_inter_iff.mp hρ
  have hs := (mem_strongLimitsBelow.mp hρS).2.2.2 ν hνρ hνC
  have hle := cardLE_of_subset (hp.1.transitive _ hρα)
  exact ⟨hs.1.trans hle, fun h ↦ hs.2 (hle.trans h)⟩

/-- In a regular uncountable strong limit, the smaller strong limits form a club. -/
theorem HasChoice.strongLimitsBelow_club (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (strongLimitsBelow κ) κ := by
  have hl := hAC.strongLimit_isLimitCardinal hκ
  have hv (i : V) (hi : i ∈ κ) : card ((2 : V) ^ hartogs i) ∈ κ := by
    exact (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hκ.1).mp
      ⟨(hAC.card_spec _).2.le.trans (hκ.2.2 _ (hl.hartogs_mem hi) (hartogs_isCardinal i)).1,
        fun h ↦ (hκ.2.2 _ (hl.hartogs_mem hi) (hartogs_isCardinal i)).2
          (h.trans (hAC.card_spec _).2.le)⟩
  obtain ⟨f, hf, hs⟩ := graph_exists_mem_function_of_definableFunction κ κ
    (fun i ↦ card ((2 : V) ^ hartogs i)) (by definability) hv
  have he (i : V) (hi : i ∈ κ) : f ‘ i = card ((2 : V) ^ hartogs i) :=
    value_eq_of_kpair_mem hf ((hs i hi _).mpr rfl)
  have hC := (ordinalFunctionClosurePoints_club hAC hκ.1 hreg hω hf).inter
    hl.cardinalsBelow_club hκ.1 hreg hω
  obtain ⟨_, D, hD, hDsub⟩ := mem_nonstationaryIdeal_iff.mp
    (bounded_nonstationary hκ.1 hω hω (subset_refl (succ (ω : V))))
  apply (strongLimitsBelow_closed hκ.1.1).club_of_contains_club
    (hC.inter hD hκ.1 hreg hω)
  intro α hα
  obtain ⟨hαC, hαD⟩ := mem_inter_iff.mp hα
  obtain ⟨hαF, hαCard⟩ := mem_inter_iff.mp hαC
  obtain ⟨hακ, hCard⟩ := mem_cardinalsBelow.mp hαCard
  have hωα : (ω : V) ∈ α := (ordinal_not_mem_succ_iff hCard.1 isCardinal_ω.1).mp
    (fun h ↦ not_mem_empty (hDsub ▸ mem_inter_iff.mpr ⟨hαD, h⟩))
  refine mem_strongLimitsBelow.mpr ⟨hακ, hCard, hCard.1.transitive _ hωα, ?_⟩
  intro μ hμα hμ
  have hμκ := hκ.1.1.transitive α hακ μ hμα
  have hb := (mem_ordinalFunctionClosurePoints.mp hαF).2 μ hμα
  rw [he μ hμκ] at hb
  have hlt := (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hCard).mpr hb
  have hle : (2 : V) ^ μ ≤# card ((2 : V) ^ hartogs μ) :=
    (function_cardLE_of_domain_subset (show IsNonempty (2 : V) from ⟨0, by simp⟩)
      ((hartogs_isOrdinal μ).transitive _ (ordinal_mem_hartogs hμ.1))).trans (hAC.card_spec _).2.ge
  exact ⟨hle.trans hlt.1, fun h ↦ hlt.2 (h.trans hle)⟩

end LO.FirstOrder.SetTheory
