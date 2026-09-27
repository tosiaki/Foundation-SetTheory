module

public import Foundation.FirstOrder.SetTheory.RationalLevelSuccessors
public import Foundation.FirstOrder.SetTheory.BoundedOrdinalRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsNextRationalLevel (A F θ : V) : Prop :=
  IsBoundedRationalLevel A θ ∧
    (∀ f ∈ A, ∀ β ∈ θ, (f ↾ β) ∈ F ‘ β) ∧
    ∀ α ∈ θ, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
      ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q

instance IsNextRationalLevel.definable : ℒₛₑₜ-relation₃[V] IsNextRationalLevel := by
  unfold IsNextRationalLevel
  definability

/-- A single ambient set contains every level whose index lies below kappa. -/
theorem IsBoundedRationalLevel.mem_ambient {A α κ : V} (h : IsBoundedRationalLevel A α)
    (hακ : α ⊆ κ) : A ∈ ℘ (℘ (κ ×ˢ (rationals : V))) := by
  apply mem_power_iff.mpr
  intro f hf
  apply mem_power_iff.mpr
  intro p hp
  obtain ⟨i, hi, q, hq, rfl⟩ := mem_prod_iff.mp
    (subset_prod_of_mem_function (h.2.2 f hf).1.2.1 p hp)
  exact kpair_mem_iff.mpr ⟨hακ i hi, hq⟩

theorem IsRationalLevelSystem.mem_ambient {F θ κ : V} (h : IsRationalLevelSystem F θ)
    (hθκ : θ ⊆ κ) : F ∈ ℘ (κ ×ˢ ℘ (℘ (κ ×ˢ (rationals : V)))) := by
  apply mem_power_iff.mpr
  intro p hp
  obtain ⟨i, hi, A, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function h.mem_function p hp)
  have he := value_eq_of_kpair_mem h.mem_function hp
  exact kpair_mem_iff.mpr ⟨hθκ i hi, he ▸
    (h.level hi).mem_ambient (subset_trans (h.1.transitive _ hi) hθκ)⟩

/-- A definable step satisfying the shared next-level invariant can be iterated.
The induction checks the entire earlier graph, not just the last level. -/
theorem exists_rationalLevelSystem_of_step {κ : V} (hκ : IsOrdinal κ)
    (Step : V → V) (hd : ℒₛₑₜ-function₁[V] Step)
    (hStep : ∀ θ ∈ κ, ∀ F, IsRationalLevelSystem F θ → IsNextRationalLevel (Step F) F θ) :
    ∃ F, IsRationalLevelSystem F κ := by
  let v := IsOrdinal.transfiniteRecursionValueFn Step
  letI hvd : ℒₛₑₜ-function₁[V] v := IsOrdinal.transfiniteRecursionValueFn_definable Step hd
  let R := IsOrdinal.transfiniteRecursionValueFnReplacementGraph Step hd
  have hR α := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec Step hd α
  have hRf α : R α ∈ (range (R α)) ^ α := family_mem_function (hR α).1 (hR α).2.1
  have hRV α i (hi : i ∈ α) : (R α) ‘ i = v i :=
    value_eq_of_kpair_mem (hRf α) (((hR α).2.2 i hi _).mpr rfl)
  have hRM α p : p ∈ R α ↔ ∃ i ∈ α, p = ⟨i, v i⟩ₖ := by
    constructor
    · intro hp
      obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hRf α) p hp)
      exact ⟨i, hi, by rw [((hR α).2.2 i hi y).mp hp]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ((hR α).2.2 i hi _).mpr rfl
  letI hRd : ℒₛₑₜ-function₁[V] R := by
    have hh : ℒₛₑₜ-relation[V] (fun y x ↦ ∀ p, p ∈ y ↔ ∃ i ∈ x, p = ⟨i, v i⟩ₖ) := by
      definability
    apply hh.of_iff
    intro w
    change w 0 = R (w 1) ↔ _
    simp only [mem_ext_iff, hRM]
  have hVal α (hα : IsOrdinal α) : v α = Step (R α) :=
    (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal Step hd hα).symm
  have hBuild α (hα : IsOrdinal α)
      (hPrev : ∀ β ∈ α, IsNextRationalLevel (v β) (R β) β) :
      IsRationalLevelSystem (R α) α := by
    refine ⟨hα, (hR α).1, (hR α).2.1, ?_, ?_, ?_⟩
    · intro β hβ
      rw [hRV α β hβ]
      exact (hPrev β hβ).1
    · intro β hβ γ hγ f hf
      rw [hRV α β hβ] at hf
      rw [hRV α γ (hα.transitive _ hβ _ hγ), ← hRV β γ hγ]
      exact (hPrev β hβ).2.1 f hf γ hγ
    · intro β hβ γ hγ f hf q hq
      rw [hRV α γ (hα.transitive _ hβ _ hγ), ← hRV β γ hγ] at hf
      rw [hRV α β hβ]
      exact (hPrev β hβ).2.2 γ hγ f hf q hq
  have hAll : ∀ α : Ordinal V, α.val ∈ κ → IsNextRationalLevel (v α.val) (R α.val) α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ∈ κ → IsNextRationalLevel (v α) (R α) α) (by definability)
    intro α ih hακ
    have hs := hBuild α.val α.ordinal (fun β hβ ↦
      ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) (hκ.transitive _ hακ _ hβ))
    rw [hVal α.val α.ordinal]
    exact hStep α.val hακ (R α.val) hs
  exact ⟨R κ, hBuild κ hκ (fun β hβ ↦ hAll ⟨β, hκ.of_mem hβ⟩ hβ)⟩

/-- Choice uniformly selects the next level from a set of partial systems.
The ambient bound avoids any use of global choice. -/
theorem exists_rationalLevelSystem (hAC : HasChoice V) {κ : V} (hκ : IsOrdinal κ)
    (hCount : ∀ θ ∈ κ, θ ≤# (ω : V)) : ∃ F, IsRationalLevelSystem F κ := by
  let M := ℘ (℘ (κ ×ˢ (rationals : V)))
  let D := {F ∈ ℘ (κ ×ˢ M); domain F ∈ κ ∧ IsRationalLevelSystem F (domain F)}
  obtain ⟨t, ht, hts⟩ := hAC.select_definable_relation D M
    (fun F A ↦ IsNextRationalLevel A F (domain F)) (by definability) (by
      intro F hF
      obtain ⟨_, hθ, hs⟩ := mem_sep_iff.mp hF
      obtain ⟨A, hA⟩ := hs.exists_next_level hAC (hCount _ hθ)
      exact ⟨A, hA.1.mem_ambient (hκ.transitive _ hθ), hA⟩)
  let Step : V → V := fun F ↦ t ‘ F
  have hd : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  apply exists_rationalLevelSystem_of_step hκ Step hd
  intro θ hθ F hF
  have hFD : F ∈ D := mem_sep_iff.mpr ⟨hF.mem_ambient (hκ.transitive _ hθ),
    hF.2.2.1.symm ▸ hθ, hF.2.2.1.symm ▸ hF⟩
  have hh := hts F hFD
  simpa only [hF.2.2.1] using hh

theorem exists_omegaOne_rationalLevelSystem (hAC : HasChoice V) :
    ∃ F : V, IsRationalLevelSystem F (hartogs (ω : V)) :=
  exists_rationalLevelSystem hAC (hartogs_isCardinal _).1
    (fun _ hθ ↦ cardLE_of_mem_hartogs hθ)

end LO.FirstOrder.SetTheory
