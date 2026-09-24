module

public import Foundation.FirstOrder.SetTheory.GeneratedFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The standard convention excludes zero. The intersection restricts to ordinals below delta. -/
def IsOrdinalLimitPoint (A δ : V) : Prop :=
  IsOrdinal δ ∧ δ ≠ 0 ∧ ⋃ˢ (A ∩ δ) = δ

def IsClosedInOrdinal (A α : V) : Prop :=
  IsOrdinal α ∧ A ⊆ α ∧ ∀ δ ∈ α, IsOrdinalLimitPoint A δ → δ ∈ A

def IsUnboundedInOrdinal (A α : V) : Prop := IsOrdinal α ∧ IsCofinal A α

def IsClubInOrdinal (A α : V) : Prop := IsClosedInOrdinal A α ∧ IsUnboundedInOrdinal A α

def IsStationaryInOrdinal (S α : V) : Prop :=
  IsOrdinal α ∧ S ⊆ α ∧ ∀ C : V, IsClubInOrdinal C α → IsNonempty (S ∩ C)

instance IsOrdinalLimitPoint.definable : ℒₛₑₜ-relation[V] IsOrdinalLimitPoint := by
  unfold IsOrdinalLimitPoint
  definability
instance IsClosedInOrdinal.definable : ℒₛₑₜ-relation[V] IsClosedInOrdinal := by
  unfold IsClosedInOrdinal
  definability
instance IsUnboundedInOrdinal.definable : ℒₛₑₜ-relation[V] IsUnboundedInOrdinal := by
  unfold IsUnboundedInOrdinal
  definability
instance IsClubInOrdinal.definable : ℒₛₑₜ-relation[V] IsClubInOrdinal := by
  unfold IsClubInOrdinal
  definability
instance IsStationaryInOrdinal.definable : ℒₛₑₜ-relation[V] IsStationaryInOrdinal := by
  unfold IsStationaryInOrdinal
  definability

theorem IsOrdinalLimitPoint.mono {A B δ : V} (h : IsOrdinalLimitPoint A δ) (hAB : A ⊆ B) :
    IsOrdinalLimitPoint B δ := by
  refine ⟨h.1, h.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact h.1.transitive y (mem_inter_iff.mp hy).2 x hxy
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ hx)
    exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr
      ⟨hAB y (mem_inter_iff.mp hy).1, (mem_inter_iff.mp hy).2⟩, hxy⟩

theorem IsClosedInOrdinal.inter {A B α : V} (hA : IsClosedInOrdinal A α)
    (hB : IsClosedInOrdinal B α) : IsClosedInOrdinal (A ∩ B) α := by
  refine ⟨hA.1, fun x hx ↦ hA.2.1 x (mem_inter_iff.mp hx).1, ?_⟩
  intro δ hδ hlim
  exact mem_inter_iff.mpr ⟨hA.2.2 δ hδ (hlim.mono (fun x hx ↦ (mem_inter_iff.mp hx).1)),
    hB.2.2 δ hδ (hlim.mono (fun x hx ↦ (mem_inter_iff.mp hx).2))⟩

theorem IsOrdinal.closed_self {α : V} (hα : IsOrdinal α) : IsClosedInOrdinal α α :=
  ⟨hα, subset_refl α, fun _ hδ _ ↦ hδ⟩

theorem IsLimitOrdinal.club_self {α : V} (hα : IsLimitOrdinal α) : IsClubInOrdinal α α :=
  ⟨hα.1.closed_self, hα.1, subset_refl α, hα.sUnion_eq⟩

/-- Closure applies to any nonempty bounded family, not only an increasing enumeration. -/
theorem IsClosedInOrdinal.sup_mem {A α H : V} (hA : IsClosedInOrdinal A α)
    (hH : H ⊆ A) (hne : IsNonempty H) (hSup : ⋃ˢ H ∈ α) : ⋃ˢ H ∈ A := by
  by_contra hn
  let δ := ⋃ˢ H
  have hδ : IsOrdinal δ := hA.1.of_mem hSup
  have hHδ : H ⊆ δ := by
    intro y hy
    letI := hA.1.of_mem (hA.2.1 y (hH y hy))
    letI := hδ
    rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hy) with he | hyδ
    · exact (hn (he ▸ hH y hy)).elim
    · exact hyδ
  have hδne : δ ≠ 0 := by
    intro he
    obtain ⟨y, hy⟩ := hne
    have hh := hHδ y hy
    simpa [he, zero_def] using hh
  apply hn
  apply hA.2.2 δ hSup
  refine ⟨hδ, hδne, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hδ.transitive y (mem_inter_iff.mp hy).2 x hxy
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨hH y hy, hHδ y hy⟩, hxy⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Regularity bounds every internally indexed family of length below kappa. No AC. -/
theorem IsRegular.sup_range_mem {κ β f : V} (hreg : IsRegular κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hβ : β ∈ κ) (hf : f ∈ κ ^ β) : ⋃ˢ range f ∈ κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hSub : ⋃ˢ range f ⊆ κ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  letI := hκ.1
  letI := IsOrdinal.sUnion (fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hf y hy))
  rcases IsOrdinal.subset_iff.mp hSub with he | hm
  · exact (not_isCofinal_range_of_mem_function_of_mem_cofinality hlim
      (show β ∈ cofinality κ from hreg.symm ▸ hβ) hf ⟨range_subset_of_mem_function hf, he⟩).elim
  · exact hm

/-- Nonempty sequences are essential because zero is not a limit point. -/
def IsClosedUnderShortIncreasingSuprema (A κ : V) : Prop :=
  A ⊆ κ ∧ ∀ β ∈ κ, β ≠ 0 → ∀ f : V,
    IsStrictIncreasingFunction f β A → ⋃ˢ range f ∈ A

instance IsClosedUnderShortIncreasingSuprema.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderShortIncreasingSuprema := by
  unfold IsClosedUnderShortIncreasingSuprema
  definability

theorem IsClosedInOrdinal.shortIncreasingSuprema {A κ : V} (hA : IsClosedInOrdinal A κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    IsClosedUnderShortIncreasingSuprema A κ := by
  refine ⟨hA.2.1, ?_⟩
  intro β hβ hβne f hf
  have hfκ := mem_function_of_mem_function_of_subset hf.1 hA.2.1
  apply hA.sup_mem (range_subset_of_mem_function hf.1) ?_ (hreg.sup_range_mem hκ hω hβ hfκ)
  have hβnon : IsNonempty β := ne_empty_iff_isNonempty.mp (by simpa [zero_def] using hβne)
  obtain ⟨i, hi⟩ := hβnon
  exact ⟨f ‘ i, value_mem_range hf.1 hi⟩

end LO.FirstOrder.SetTheory
