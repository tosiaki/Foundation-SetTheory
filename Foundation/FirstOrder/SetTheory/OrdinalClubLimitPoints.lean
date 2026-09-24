module

public import Foundation.FirstOrder.SetTheory.ClubFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def ordinalLimitPoints (A α : V) : V :=
  sep α (fun δ ↦ IsOrdinalLimitPoint A δ) (by definability)

@[simp] theorem mem_ordinalLimitPoints {A α δ : V} :
    δ ∈ ordinalLimitPoints A α ↔ δ ∈ α ∧ IsOrdinalLimitPoint A δ := mem_sep_iff

instance ordinalLimitPoints.definable : ℒₛₑₜ-function₂[V] ordinalLimitPoints := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H A α ↦ ∀ δ, δ ∈ H ↔ δ ∈ α ∧ IsOrdinalLimitPoint A δ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalLimitPoints (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ordinalLimitPoints]

theorem IsOrdinalLimitPoint.isLimitOrdinal {A δ : V} (h : IsOrdinalLimitPoint A δ) :
    IsLimitOrdinal δ := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro ⟨β, he⟩
  have hβδ : β ∈ δ := he.symm ▸ mem_succ_self β
  obtain ⟨y, hy, hβy⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ hβδ)
  have hyδ := (mem_inter_iff.mp hy).2
  rw [he] at hyδ
  rcases mem_succ_iff.mp hyδ with hyβ | hyβ
  · exact mem_irrefl β (hyβ ▸ hβy)
  · exact mem_irrefl β ((h.1.of_mem hβδ).transitive y hyβ β hβy)

/-- A limit point of limit points is a limit point of the original set. -/
theorem IsOrdinalLimitPoint.of_limitPoints {A α δ : V}
    (h : IsOrdinalLimitPoint (ordinalLimitPoints A α) δ) : IsOrdinalLimitPoint A δ := by
  refine ⟨h.1, h.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact h.1.transitive y (mem_inter_iff.mp hy).2 x hxy
  · intro x hx
    obtain ⟨γ, hγ, hxγ⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ hx)
    have hγlim := (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hγ).1).2
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hγlim.2.2.symm ▸ hxγ)
    exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hy).1,
      h.1.transitive γ (mem_inter_iff.mp hγ).2 y (mem_inter_iff.mp hy).2⟩, hxy⟩

theorem ordinalLimitPoints_closed {A α : V} (hα : IsOrdinal α) :
    IsClosedInOrdinal (ordinalLimitPoints A α) α :=
  ⟨hα, sep_subset, fun δ hδ hlim ↦ mem_ordinalLimitPoints.mpr ⟨hδ, hlim.of_limitPoints⟩⟩

noncomputable def limitOrdinalsBelow (α : V) : V := sep α IsLimitOrdinal (by definability)

@[simp] theorem mem_limitOrdinalsBelow {α δ : V} :
    δ ∈ limitOrdinalsBelow α ↔ δ ∈ α ∧ IsLimitOrdinal δ := mem_sep_iff

instance limitOrdinalsBelow.definable : ℒₛₑₜ-function₁[V] limitOrdinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun H α ↦ ∀ δ, δ ∈ H ↔ δ ∈ α ∧ IsLimitOrdinal δ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = limitOrdinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_limitOrdinalsBelow]

theorem limitOrdinalsBelow_closed {α : V} (hα : IsOrdinal α) :
    IsClosedInOrdinal (limitOrdinalsBelow α) α :=
  ⟨hα, sep_subset, fun δ hδ hlim ↦ mem_limitOrdinalsBelow.mpr ⟨hδ, hlim.isLimitOrdinal⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsUnboundedInOrdinal.exists_limitPoint_above {A κ x : V}
    (hA : IsUnboundedInOrdinal A κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hx : x ∈ κ) : ∃ δ ∈ κ, x ∈ δ ∧ IsOrdinalLimitPoint A δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hA hA hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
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

theorem IsUnboundedInOrdinal.limitPoints_club {A κ : V} (hA : IsUnboundedInOrdinal A κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (ordinalLimitPoints A κ) κ := by
  refine ⟨ordinalLimitPoints_closed hκ.1, hκ.1, sep_subset, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_ordinalLimitPoints.mp hδ).1 x hxδ
  · intro x hx
    obtain ⟨δ, hδ, hxδ, hlim⟩ := hA.exists_limitPoint_above hκ hreg hω hx
    exact mem_sUnion_iff.mpr ⟨δ, mem_ordinalLimitPoints.mpr ⟨hδ, hlim⟩, hxδ⟩

theorem limitOrdinalsBelow_club_of_regular {κ : V} (hκ : IsCardinal κ)
    (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : IsClubInOrdinal (limitOrdinalsBelow κ) κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  refine ⟨limitOrdinalsBelow_closed hκ.1, hκ.1, sep_subset, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_limitOrdinalsBelow.mp hδ).1 x hxδ
  · intro x hx
    obtain ⟨δ, hδ, hxδ, hp⟩ := hlim.club_self.2.exists_limitPoint_above hκ hreg hω hx
    exact mem_sUnion_iff.mpr ⟨δ, mem_limitOrdinalsBelow.mpr ⟨hδ, hp.isLimitOrdinal⟩, hxδ⟩

end LO.FirstOrder.SetTheory
