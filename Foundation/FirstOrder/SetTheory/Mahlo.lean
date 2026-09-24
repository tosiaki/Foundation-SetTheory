module

public import Foundation.FirstOrder.SetTheory.CardinalClubs

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def regularCardinalsBelow (κ : V) : V :=
  sep κ (fun α ↦ IsCardinal α ∧ IsRegular α) (by definability)
noncomputable def inaccessiblesBelow (κ : V) : V := sep κ IsInaccessible (by definability)
noncomputable def weaklyInaccessiblesBelow (κ : V) : V := sep κ IsWeaklyInaccessible (by definability)

@[simp] theorem mem_regularCardinalsBelow {κ α : V} :
    α ∈ regularCardinalsBelow κ ↔ α ∈ κ ∧ IsCardinal α ∧ IsRegular α := mem_sep_iff
@[simp] theorem mem_inaccessiblesBelow {κ α : V} :
    α ∈ inaccessiblesBelow κ ↔ α ∈ κ ∧ IsInaccessible α := mem_sep_iff
@[simp] theorem mem_weaklyInaccessiblesBelow {κ α : V} :
    α ∈ weaklyInaccessiblesBelow κ ↔ α ∈ κ ∧ IsWeaklyInaccessible α := mem_sep_iff

instance regularCardinalsBelow.definable : ℒₛₑₜ-function₁[V] regularCardinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsCardinal α ∧ IsRegular α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = regularCardinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_regularCardinalsBelow]

instance inaccessiblesBelow.definable : ℒₛₑₜ-function₁[V] inaccessiblesBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsInaccessible α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = inaccessiblesBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_inaccessiblesBelow]

instance weaklyInaccessiblesBelow.definable : ℒₛₑₜ-function₁[V] weaklyInaccessiblesBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsWeaklyInaccessible α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = weaklyInaccessiblesBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_weaklyInaccessiblesBelow]

/-- A regular uncountable cardinal with stationarily many regular cardinals below it. -/
def IsWeaklyMahlo (κ : V) : Prop :=
  IsCardinal κ ∧ IsRegular κ ∧ (ω : V) ∈ κ ∧
    IsStationaryInOrdinal (regularCardinalsBelow κ) κ

/-- A strong limit which is weakly Mahlo. -/
def IsMahlo (κ : V) : Prop := IsStrongLimitCardinal κ ∧ IsWeaklyMahlo κ

instance IsWeaklyMahlo.definable : ℒₛₑₜ-predicate[V] IsWeaklyMahlo := by
  unfold IsWeaklyMahlo
  definability
instance IsMahlo.definable : ℒₛₑₜ-predicate[V] IsMahlo := by
  unfold IsMahlo
  definability

theorem IsMahlo.isWeaklyMahlo {κ : V} (hκ : IsMahlo κ) : IsWeaklyMahlo κ := hκ.2

theorem IsMahlo.isInaccessible {κ : V} (hκ : IsMahlo κ) : IsInaccessible κ :=
  ⟨hκ.1, hκ.2.2.1, fun he ↦ mem_irrefl (ω : V) (he ▸ hκ.2.2.2.1)⟩

theorem IsStationaryInOrdinal.unbounded {S κ : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) : IsUnboundedInOrdinal S κ := by
  refine ⟨hκ.1, hS.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (hS.2.1 y hy) x hxy
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hS.exists_above hκ hω hx
    exact mem_sUnion_iff.mpr ⟨y, hy, hxy⟩

theorem IsStationaryInOrdinal.cardEQ {S κ : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : S ≋ κ := by
  obtain ⟨f, hf⟩ := (hS.unbounded hκ hω).exists_bijective hκ hreg hω
  exact (CardEQ.of_bijective hf).symm

theorem IsWeaklyMahlo.isLimitCardinal {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : IsLimitCardinal κ := by
  apply cardinal_limitPoint_isLimitCardinal hAC (κ := κ) _ (hκ.1.1.transitive _ hκ.2.2.1)
  refine ⟨hκ.1.1, ?_, subset_antisymm ?_ ?_⟩
  · intro he
    have hh : (ω : V) ∈ (0 : V) := he ▸ hκ.2.2.1
    simpa [zero_def] using hh
  · intro x hx
    obtain ⟨μ, hμ, hxμ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.1.transitive μ (mem_inter_iff.mp hμ).2 x hxμ
  · intro x hx
    obtain ⟨μ, hμ, hxμ⟩ := hκ.2.2.2.exists_above hκ.1 hκ.2.2.1 hx
    obtain ⟨hμκ, hμC, _⟩ := mem_regularCardinalsBelow.mp hμ
    exact mem_sUnion_iff.mpr ⟨μ, mem_inter_iff.mpr ⟨mem_cardinalsBelow.mpr ⟨hμκ, hμC⟩, hμκ⟩, hxμ⟩

theorem IsWeaklyMahlo.isWeaklyInaccessible {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : IsWeaklyInaccessible κ :=
  ⟨hκ.isLimitCardinal hAC, hκ.2.1, fun he ↦ mem_irrefl (ω : V) (he ▸ hκ.2.2.1)⟩

/-- In fact, inaccessibles below a Mahlo cardinal are stationary, not merely equinumerous. -/
theorem IsMahlo.inaccessiblesBelow_stationary {κ : V} (hκ : IsMahlo κ)
    (hAC : HasChoice V) : IsStationaryInOrdinal (inaccessiblesBelow κ) κ := by
  have hS := (hκ.2.2.2.2.inter_club
    (hAC.strongLimitsBelow_club hκ.1 hκ.2.2.1 hκ.2.2.2.1)
    hκ.2.1 hκ.2.2.1 hκ.2.2.2.1).above hκ.2.1 hκ.2.2.1 hκ.2.2.2.1 hκ.2.2.2.1
  apply hS.mono _ sep_subset
  intro α hα
  obtain ⟨hα, hn⟩ := mem_sdiff_iff.mp hα
  obtain ⟨hr, hs⟩ := mem_inter_iff.mp hα
  obtain ⟨hακ, _, hreg⟩ := mem_regularCardinalsBelow.mp hr
  exact mem_inaccessiblesBelow.mpr ⟨hακ, (mem_strongLimitsBelow.mp hs).2, hreg,
    fun he ↦ hn (he.symm ▸ mem_succ_self (ω : V))⟩

theorem IsMahlo.inaccessiblesBelow_cardEQ {κ : V} (hκ : IsMahlo κ)
    (hAC : HasChoice V) : inaccessiblesBelow κ ≋ κ :=
  (hκ.inaccessiblesBelow_stationary hAC).cardEQ hκ.2.1 hκ.2.2.1 hκ.2.2.2.1

theorem IsWeaklyMahlo.weaklyInaccessiblesBelow_stationary {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : IsStationaryInOrdinal (weaklyInaccessiblesBelow κ) κ := by
  have hC := (hκ.isLimitCardinal hAC).limitCardinalsBelow_club hAC hκ.2.1 hκ.2.2.1
  have hS := (hκ.2.2.2.inter_club hC hκ.1 hκ.2.1 hκ.2.2.1).above
    hκ.1 hκ.2.1 hκ.2.2.1 hκ.2.2.1
  apply hS.mono _ sep_subset
  intro α hα
  obtain ⟨hα, hn⟩ := mem_sdiff_iff.mp hα
  obtain ⟨hr, hp⟩ := mem_inter_iff.mp hα
  obtain ⟨hακ, hc, hreg⟩ := mem_regularCardinalsBelow.mp hr
  have hωα := (ordinal_not_mem_succ_iff hc.1 isCardinal_ω.1).mp hn
  exact mem_weaklyInaccessiblesBelow.mpr ⟨hακ,
    (mem_limitCardinalsBelow.mp hp).2,
    hreg, fun he ↦ mem_irrefl (ω : V) (he ▸ hωα)⟩

theorem IsWeaklyMahlo.weaklyInaccessiblesBelow_cardEQ {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : weaklyInaccessiblesBelow κ ≋ κ :=
  (hκ.weaklyInaccessiblesBelow_stationary hAC).cardEQ hκ.1 hκ.2.1 hκ.2.2.1

end LO.FirstOrder.SetTheory
