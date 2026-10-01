module

public import Foundation.FirstOrder.SetTheory.NormalFilters
public import Foundation.FirstOrder.SetTheory.PressingDown

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pressing down on every ideal-positive domain, expressed using whole fibers. -/
def HasIdealPressingDown (I α : V) : Prop :=
  ∀ S, S ⊆ α → S ∉ I → ∀ f, IsRegressiveOn f S α →
    ∃ β ∈ α, functionLevelSet f S β ∉ I

instance HasIdealPressingDown.definable : ℒₛₑₜ-relation[V] HasIdealPressingDown := by
  unfold HasIdealPressingDown
  definability

theorem IsNormalIdealOn.pressingDown {I α : V} (h : IsNormalIdealOn I α) :
    HasIdealPressingDown I α := by
  intro S hS hpos f hf
  by_contra hn
  push_neg at hn
  obtain ⟨D, hD, hg⟩ := graph_exists_mem_function_of_definableFunction α I
    (functionLevelSet f S) (by definability) hn
  have hv β (hβ : β ∈ α) : D ‘ β = functionLevelSet f S β :=
    value_eq_of_kpair_mem hD ((hg β hβ _).mpr rfl)
  apply hpos
  apply h.2.1.downward _ (h.2.2 D hD) S
  intro x hx
  have hvα := h.1.transitive x (hS x hx) _ (hf.2 x hx)
  exact mem_diagonalUnion.mpr ⟨hS x hx, f ‘ x, hf.2 x hx,
    (hv _ hvα).symm ▸ mem_functionLevelSet.mpr ⟨hx, rfl⟩⟩

/-- Choose the least witnessing index of membership in a diagonal union.
This selection uses the well-order of ordinals, not AC. -/
noncomputable def diagonalWitnessSet (D x : V) : V := {i ∈ x; x ∈ D ‘ i}

instance diagonalWitnessSet.definable : ℒₛₑₜ-function₂[V] diagonalWitnessSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A D x ↦ ∀ i, i ∈ A ↔ i ∈ x ∧ x ∈ D ‘ i) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = diagonalWitnessSet (v 1) (v 2) ↔ _
  simp only [diagonalWitnessSet, mem_ext_iff, mem_sep_iff]

noncomputable def diagonalWitnessIndex (D x : V) : V := ⋂ˢ diagonalWitnessSet D x

instance diagonalWitnessIndex.definable : ℒₛₑₜ-function₂[V] diagonalWitnessIndex := by
  unfold diagonalWitnessIndex
  definability

theorem diagonalWitnessIndex_spec {D α x : V} (hα : IsOrdinal α)
    (hx : x ∈ diagonalUnion D α) :
    diagonalWitnessIndex D x ∈ x ∧ x ∈ D ‘ (diagonalWitnessIndex D x) := by
  obtain ⟨hxα, i, hix, hxi⟩ := mem_diagonalUnion.mp hx
  have hn : IsNonempty (diagonalWitnessSet D x) :=
    ⟨i, mem_sep_iff.mpr ⟨hix, hxi⟩⟩
  letI := hn
  have hm : diagonalWitnessIndex D x ∈ diagonalWitnessSet D x :=
    IsOrdinal.sInter_mem (fun j hj ↦ (hα.of_mem hxα).of_mem (mem_sep_iff.mp hj).1)
  exact mem_sep_iff.mp hm

theorem HasIdealPressingDown.isNormalIdeal {I α : V} (h : HasIdealPressingDown I α)
    (hα : IsOrdinal α) (hI : IsIdealOn I α) : IsNormalIdealOn I α := by
  refine ⟨hα, hI, ?_⟩
  intro D hD
  by_contra hpos
  let S := diagonalUnion D α
  have hS : S ⊆ α := fun x hx ↦ (mem_diagonalUnion.mp hx).1
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction S α
    (diagonalWitnessIndex D) (by definability) (fun x hx ↦
      hα.transitive x (hS x hx) _ (diagonalWitnessIndex_spec hα hx).1)
  have hv x (hx : x ∈ S) : f ‘ x = diagonalWitnessIndex D x :=
    value_eq_of_kpair_mem hf ((hg x hx _).mpr rfl)
  obtain ⟨β, hβ, hposβ⟩ := h S hS hpos f
    ⟨hf, fun x hx ↦ (hv x hx).symm ▸ (diagonalWitnessIndex_spec hα hx).1⟩
  apply hposβ
  apply hI.downward _ (range_subset_of_mem_function hD _ (value_mem_range hD hβ))
  intro x hx
  obtain ⟨hxS, hfx⟩ := mem_functionLevelSet.mp hx
  have hs := (diagonalWitnessIndex_spec hα hxS).2
  rw [← hv x hxS, hfx] at hs
  exact hs

/-- Normality is equivalent to pressing down, in ZF, for an ideal on any ordinal. -/
theorem isNormalIdealOn_iff_pressingDown {I α : V}
    (hα : IsOrdinal α) (hI : IsIdealOn I α) :
    IsNormalIdealOn I α ↔ HasIdealPressingDown I α :=
  ⟨IsNormalIdealOn.pressingDown, fun h ↦ h.isNormalIdeal hα hI⟩

theorem IsNormalIdealOn.exists_positive_constant_subset {I α S f : V}
    (h : IsNormalIdealOn I α) (hS : S ⊆ α) (hpos : S ∉ I)
    (hf : IsRegressiveOn f S α) :
    ∃ β ∈ α, ∃ T, T ⊆ S ∧ T ∉ I ∧ ∀ x ∈ T, f ‘ x = β := by
  obtain ⟨β, hβ, hlevel⟩ := h.pressingDown S hS hpos f hf
  exact ⟨β, hβ, functionLevelSet f S β, sep_subset, hlevel,
    fun x hx ↦ (mem_functionLevelSet.mp hx).2⟩

theorem isNormalIdealOn_iff_positive_constant_subset {I α : V}
    (hα : IsOrdinal α) (hI : IsIdealOn I α) :
    IsNormalIdealOn I α ↔
      ∀ S, S ⊆ α → S ∉ I → ∀ f, IsRegressiveOn f S α →
        ∃ β ∈ α, ∃ T, T ⊆ S ∧ T ∉ I ∧ ∀ x ∈ T, f ‘ x = β := by
  constructor
  · intro h S hS hpos f hf
    exact h.exists_positive_constant_subset hS hpos hf
  · intro h
    apply HasIdealPressingDown.isNormalIdeal (hα := hα) (hI := hI)
    intro S hS hpos f hf
    obtain ⟨β, hβ, T, hTS, hT, hconst⟩ := h S hS hpos f hf
    refine ⟨β, hβ, fun hlevel ↦ hT (hI.downward _ hlevel T ?_)⟩
    exact fun x hx ↦ mem_functionLevelSet.mpr ⟨hTS x hx, hconst x hx⟩

end LO.FirstOrder.SetTheory
