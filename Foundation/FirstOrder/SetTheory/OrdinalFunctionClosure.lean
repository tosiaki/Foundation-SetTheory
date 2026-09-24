module

public import Foundation.FirstOrder.SetTheory.StationaryBasics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem ordinal_not_mem_succ_iff {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    a ∉ succ b ↔ b ∈ a := by
  letI := ha
  letI := hb
  constructor
  · intro hn
    rcases IsOrdinal.mem_trichotomy (α := b) (β := a) with hm | he | hm
    · exact hm
    · exact (hn (mem_succ_iff.mpr (Or.inl he.symm))).elim
    · exact (hn (mem_succ_iff.mpr (Or.inr hm))).elim
  · intro hba hm
    rcases mem_succ_iff.mp hm with he | hm
    · exact mem_irrefl b (he ▸ hba)
    · exact mem_irrefl a (ha.transitive b hba a hm)

noncomputable def ordinalFunctionClosurePoints (f κ : V) : V :=
  sep κ (fun α ↦ ∀ i ∈ α, f ‘ i ∈ α) (by definability)

@[simp] theorem mem_ordinalFunctionClosurePoints {f κ α : V} :
    α ∈ ordinalFunctionClosurePoints f κ ↔ α ∈ κ ∧ ∀ i ∈ α, f ‘ i ∈ α := mem_sep_iff

instance ordinalFunctionClosurePoints.definable : ℒₛₑₜ-function₂[V] ordinalFunctionClosurePoints := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C f κ ↦ ∀ α, α ∈ C ↔ α ∈ κ ∧ ∀ i ∈ α, f ‘ i ∈ α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalFunctionClosurePoints (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ordinalFunctionClosurePoints]

theorem ordinalFunctionClosurePoints_closed {f κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (ordinalFunctionClosurePoints f κ) κ := by
  refine ⟨hκ, fun x hx ↦ (mem_ordinalFunctionClosurePoints.mp hx).1, ?_⟩
  intro α hα hlim
  refine mem_ordinalFunctionClosurePoints.mpr ⟨hα, fun i hi ↦ ?_⟩
  obtain ⟨β, hβ, hiβ⟩ := mem_sUnion_iff.mp (hlim.2.2.symm ▸ hi)
  obtain ⟨hβC, hβα⟩ := mem_inter_iff.mp hβ
  exact hlim.1.transitive β hβα _ ((mem_ordinalFunctionClosurePoints.mp hβC).2 i hiβ)

/-- Closure points of an internal self-map of a regular uncountable cardinal
form a club. Here AC is inherited from normality of the club filter. -/
theorem ordinalFunctionClosurePoints_club (hAC : HasChoice V) {f κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hf : f ∈ κ ^ κ) :
    IsClubInOrdinal (ordinalFunctionClosurePoints f κ) κ := by
  have hval (i : V) (hi : i ∈ κ) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨D, hD, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (fun i ↦ κ \ succ (f ‘ i)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_sdiff_iff.mp hx).1))
  have hv (i : V) (hi : i ∈ κ) : D ‘ i = κ \ succ (f ‘ i) :=
    value_eq_of_kpair_mem hD ((hSpec i hi _).mpr rfl)
  have hdF := diagonalIntersection_mem_clubFilter hAC hκ hreg hω (fun i hi ↦
    (hv i hi).symm ▸ (mem_nonstationaryIdeal.mp
      (bounded_nonstationary hκ hω (hval i hi) (subset_refl (succ (f ‘ i))))).2)
  have he : diagonalIntersection D κ = ordinalFunctionClosurePoints f κ := by
    apply mem_ext
    intro α
    constructor
    · intro hα
      obtain ⟨hα, hall⟩ := mem_diagonalIntersection.mp hα
      refine mem_ordinalFunctionClosurePoints.mpr ⟨hα, fun i hi ↦ ?_⟩
      have hiκ := hκ.1.transitive α hα i hi
      have hh := hall i hi
      rw [hv i hiκ] at hh
      exact (ordinal_not_mem_succ_iff (hκ.1.of_mem hα) (hκ.1.of_mem (hval i hiκ))).mp (mem_sdiff_iff.mp hh).2
    · intro hα
      obtain ⟨hα, hall⟩ := mem_ordinalFunctionClosurePoints.mp hα
      refine mem_diagonalIntersection.mpr ⟨hα, fun i hi ↦ ?_⟩
      have hiκ := hκ.1.transitive α hα i hi
      rw [hv i hiκ]
      exact mem_sdiff_iff.mpr ⟨hα, (ordinal_not_mem_succ_iff (hκ.1.of_mem hα)
        (hκ.1.of_mem (hval i hiκ))).mpr (hall i hi)⟩
  obtain ⟨_, C, hC, hSub⟩ := mem_clubFilter.mp (he ▸ hdF)
  have hClosed := ordinalFunctionClosurePoints_closed (f := f) hκ.1
  refine ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨α, hα, hxα⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive α (hClosed.2.1 α hα) x hxα
  · intro x hx
    obtain ⟨α, hα, hxα⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hx)
    exact mem_sUnion_iff.mpr ⟨α, hSub α hα, hxα⟩

end LO.FirstOrder.SetTheory
