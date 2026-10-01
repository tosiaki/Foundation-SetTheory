module

public import Foundation.FirstOrder.SetTheory.IdealSplittingLevels

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- All intersections of choices of cells at the earlier levels. Null and
empty intersections are retained here; positivity is imposed separately. -/
noncomputable def idealLimitPieces (X L θ : V) : V :=
  {A ∈ ℘ X; ∃ b ∈ (℘ X) ^ θ,
    (∀ i ∈ θ, b ‘ i ∈ L ‘ i) ∧ A = intersectionWithin X (range b)}

@[simp] theorem mem_idealLimitPieces {X L θ A : V} :
    A ∈ idealLimitPieces X L θ ↔ A ⊆ X ∧ ∃ b ∈ (℘ X) ^ θ,
      (∀ i ∈ θ, b ‘ i ∈ L ‘ i) ∧ A = intersectionWithin X (range b) := by
  simp only [idealLimitPieces, mem_sep_iff, mem_power_iff]

instance idealLimitPieces.definable : ℒₛₑₜ-function₃[V] idealLimitPieces := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H X L θ ↦ ∀ A, A ∈ H ↔ A ⊆ X ∧
    ∃ b ∈ (℘ X) ^ θ, (∀ i ∈ θ, b ‘ i ∈ L ‘ i) ∧ A = intersectionWithin X (range b)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = idealLimitPieces (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_idealLimitPieces]

theorem idealLimitPieces_disjoint {I X L θ : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i)) :
    ∀ A ∈ idealLimitPieces X L θ, ∀ C ∈ idealLimitPieces X L θ, A ≠ C → A ∩ C = ∅ := by
  intro A hA C hC hne
  obtain ⟨_, b, hb, hbl, rfl⟩ := mem_idealLimitPieces.mp hA
  obtain ⟨_, c, hc, hcl, rfl⟩ := mem_idealLimitPieces.mp hC
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨hxb, hxc⟩ := mem_inter_iff.mp hx
    have he (i : V) (hi : i ∈ θ) : b ‘ i = c ‘ i := by
      by_contra hh
      have hxbi := (mem_intersectionWithin.mp hxb).2 _ (value_mem_range hb hi)
      have hxci := (mem_intersectionWithin.mp hxc).2 _ (value_mem_range hc hi)
      exact not_mem_empty (((hL i hi).2.2 _ (hbl i hi) _ (hcl i hi) hh) ▸ mem_inter_iff.mpr ⟨hxbi, hxci⟩)
    have hbc : b = c := by
      apply function_ext hb hc
      intro i hi D _ hiD
      obtain ⟨E, _, hiE⟩ := exists_of_mem_function hc i hi
      have hED := (value_eq_of_kpair_mem hc hiE).symm.trans ((he i hi).symm.trans (value_eq_of_kpair_mem hb hiD))
      exact hED ▸ hiE
    exact (hne (congrArg (fun b ↦ intersectionWithin X (range b)) hbc)).elim
  · intro hx; exact (not_mem_empty hx).elim

/-- Every point surviving all levels belongs to a limit cell. Unique cells
through a point supply its branch without a choice hypothesis. -/
theorem mem_union_idealLimitPieces {I X L θ x : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i)) :
    x ∈ ⋃ˢ (idealLimitPieces X L θ) ↔ x ∈ X ∧ ∀ i ∈ θ, ∃ A ∈ L ‘ i, x ∈ A := by
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨_, b, hb, hbl, rfl⟩ := mem_idealLimitPieces.mp hA
    obtain ⟨hxX, hxB⟩ := mem_intersectionWithin.mp hxA
    exact ⟨hxX, fun i hi ↦ ⟨b ‘ i, hbl i hi, hxB _ (value_mem_range hb hi)⟩⟩
  · rintro ⟨hxX, hx⟩
    let b : V := {p ∈ θ ×ˢ (℘ X); kpair.π₂ p ∈ L ‘ (kpair.π₁ p) ∧ x ∈ kpair.π₂ p}
    have hpair (i A : V) : ⟨i, A⟩ₖ ∈ b ↔ i ∈ θ ∧ A ∈ ℘ X ∧ A ∈ L ‘ i ∧ x ∈ A := by
      simp only [b, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
      tauto
    have hb : b ∈ (℘ X) ^ θ := by
      apply mem_function.intro
      · intro p hp; exact (mem_sep_iff.mp hp).1
      · intro i hi
        obtain ⟨A, hA, hxA⟩ := hx i hi
        refine ⟨A, (hpair i A).mpr ⟨hi, (hL i hi).1 A hA, hA, hxA⟩, ?_⟩
        intro C hC
        obtain ⟨_, _, hCl, hxC⟩ := (hpair i C).mp hC
        by_contra hne
        exact not_mem_empty (((hL i hi).2.2 C hCl A hA hne) ▸ mem_inter_iff.mpr ⟨hxC, hxA⟩)
    have hval (i : V) (hi : i ∈ θ) : b ‘ i ∈ L ‘ i ∧ x ∈ b ‘ i := by
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hb i hi
      have he := value_eq_of_kpair_mem hb hiA
      exact he.symm ▸ ((hpair i A).mp hiA).2.2
    refine mem_sUnion_iff.mpr ⟨intersectionWithin X (range b), mem_idealLimitPieces.mpr
      ⟨fun y hy ↦ (mem_intersectionWithin.mp hy).1, b, hb, fun i hi ↦ (hval i hi).1, rfl⟩, ?_⟩
    apply mem_intersectionWithin.mpr
    refine ⟨hxX, ?_⟩
    intro A hA
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    exact (value_eq_of_kpair_mem hb hiA) ▸ (hval i (mem_of_mem_functions hb hiA).1).2

theorem idealLimitPieces_positiveDisjoint {I X L θ : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i)) :
    IsPositiveDisjointFamily I X ((idealLimitPieces X L θ) \ I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA; exact mem_power_iff.mpr (mem_idealLimitPieces.mp (mem_sdiff_iff.mp hA).1).1
  · intro A hA; exact (mem_sdiff_iff.mp hA).2
  · intro A hA C hC hne
    exact idealLimitPieces_disjoint hL A (mem_sdiff_iff.mp hA).1 C (mem_sdiff_iff.mp hC).1 hne

theorem idealLimitPieces_positive_countable {I X L θ : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i))
    (hcc : HasCountableDisjointPositiveSets I X) :
    ((idealLimitPieces X L θ) \ I) ≤# (ω : V) := by
  have hh := idealLimitPieces_positiveDisjoint hL
  exact hcc _ hh.1 hh.2.1 hh.2.2

end LO.FirstOrder.SetTheory
