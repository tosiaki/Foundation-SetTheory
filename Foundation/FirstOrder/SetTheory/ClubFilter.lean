module

public import Foundation.FirstOrder.SetTheory.OrdinalClubIntersection
public import Foundation.FirstOrder.SetTheory.OrdinalClubSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def ordinalClubs (κ : V) : V :=
  sep (℘ κ) (fun C ↦ IsClubInOrdinal C κ) (by definability)

@[simp] theorem mem_ordinalClubs {C κ : V} : C ∈ ordinalClubs κ ↔ IsClubInOrdinal C κ := by
  simp only [ordinalClubs, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.2.1, h⟩⟩

instance ordinalClubs.definable : ℒₛₑₜ-function₁[V] ordinalClubs := by
  have hd : ℒₛₑₜ-relation[V] (fun H κ ↦ ∀ C, C ∈ H ↔ IsClubInOrdinal C κ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalClubs (v 1) ↔ _
  simp only [mem_ext_iff, mem_ordinalClubs]

/-- The club filter consists of supersets, within kappa, of clubs. -/
noncomputable def clubFilter (κ : V) : V :=
  sep (℘ κ) (fun A ↦ ∃ C : V, IsClubInOrdinal C κ ∧ C ⊆ A) (by definability)

@[simp] theorem mem_clubFilter {A κ : V} : A ∈ clubFilter κ ↔
    A ⊆ κ ∧ ∃ C : V, IsClubInOrdinal C κ ∧ C ⊆ A := by
  simp only [clubFilter, mem_sep_iff, mem_power_iff]

instance clubFilter.definable : ℒₛₑₜ-function₁[V] clubFilter := by
  have hd : ℒₛₑₜ-relation[V] (fun F κ ↦ ∀ A, A ∈ F ↔
      A ⊆ κ ∧ ∃ C : V, IsClubInOrdinal C κ ∧ C ⊆ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = clubFilter (v 1) ↔ _
  simp only [mem_ext_iff, mem_clubFilter]

theorem IsClubInOrdinal.mem_clubFilter {C κ : V} (hC : IsClubInOrdinal C κ) : C ∈ clubFilter κ :=
  LO.FirstOrder.SetTheory.mem_clubFilter.mpr ⟨hC.1.2.1, C, hC, subset_refl C⟩

theorem clubFilter_least {F κ : V} (hF : IsFilterOn F κ)
    (hClubs : ∀ C : V, IsClubInOrdinal C κ → C ∈ F) : clubFilter κ ⊆ F := by
  intro A hA
  obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
  exact hF.upward C (hClubs C hC) A hCA hAκ

theorem stationary_iff_meets_clubFilter {S κ : V} (hκ : IsOrdinal κ) (hS : S ⊆ κ) :
    IsStationaryInOrdinal S κ ↔ ∀ A ∈ clubFilter κ, IsNonempty (S ∩ A) := by
  constructor
  · intro hStat A hA
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
    obtain ⟨x, hx⟩ := hStat.2.2 C hC
    exact ⟨x, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1, hCA x (mem_inter_iff.mp hx).2⟩⟩
  · intro h
    exact ⟨hκ, hS, fun C hC ↦ h C hC.mem_clubFilter⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem clubFilter_isFilter {κ : V} (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsFilterOn (clubFilter κ) κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  constructor
  · intro A hA
    exact (mem_clubFilter.mp hA).1
  · exact hlim.club_self.mem_clubFilter
  · intro he
    obtain ⟨_, C, hC, hCE⟩ := mem_clubFilter.mp he
    obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hω)
    exact not_mem_empty (hCE y hy)
  · intro A hA B hB
    obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_clubFilter.mp hB
    refine mem_clubFilter.mpr ⟨fun x hx ↦ hAκ x (mem_inter_iff.mp hx).1,
      C ∩ D, hC.inter hD hκ hreg hω, ?_⟩
    intro x hx
    exact mem_inter_iff.mpr ⟨hCA x (mem_inter_iff.mp hx).1, hDB x (mem_inter_iff.mp hx).2⟩
  · intro A hA B hAB hBκ
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
    exact mem_clubFilter.mpr ⟨hBκ, C, hC, subset_trans hCA hAB⟩

theorem ordinalClubs_finiteIntersectionProperty {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    HasFiniteIntersectionProperty (ordinalClubs κ) := by
  intro H hH hFin hNe
  exact (clubFilter_isFilter hκ hreg hω).finiteIntersectionProperty H
    (fun C hC ↦ (mem_ordinalClubs.mp (hH C hC)).mem_clubFilter) hFin hNe

theorem clubFilter_eq_generatedFilter {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    clubFilter κ = generatedFilter (ordinalClubs κ) κ := by
  have hSub : ∀ C ∈ ordinalClubs κ, C ⊆ κ := fun C hC ↦ (mem_ordinalClubs.mp hC).1.2.1
  have hGen := generatedFilter_isFilterOn (S := ordinalClubs κ) ⟨ω, hω⟩ hSub
    (ordinalClubs_finiteIntersectionProperty hκ hreg hω)
  apply subset_antisymm
  · exact clubFilter_least hGen (fun C hC ↦ subset_generatedFilter hSub C (mem_ordinalClubs.mpr hC))
  · exact generatedFilter_minimal (clubFilter_isFilter hκ hreg hω)
      (fun C hC ↦ (mem_ordinalClubs.mp hC).mem_clubFilter)

end LO.FirstOrder.SetTheory
