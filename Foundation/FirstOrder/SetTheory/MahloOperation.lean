module

public import Foundation.FirstOrder.SetTheory.NormalStationaryTransport
public import Foundation.FirstOrder.SetTheory.StationaryNonreflection
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Reflection is restricted to nonzero limit ordinals of uncountable
cofinality. This restriction is essential for the finite-union law. -/
noncomputable def mahloOperation (A α : V) : V :=
  sep α (fun β ↦ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
    IsStationaryInOrdinal (A ∩ β) β) (by definability)

@[simp] theorem mem_mahloOperation {A α β : V} : β ∈ mahloOperation A α ↔
    β ∈ α ∧ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
      IsStationaryInOrdinal (A ∩ β) β := mem_sep_iff

instance mahloOperation.definable : ℒₛₑₜ-function₂[V] mahloOperation := by
  have hd : ℒₛₑₜ-relation₃[V] (fun M A α ↦ ∀ β, β ∈ M ↔ β ∈ α ∧
    IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧ IsStationaryInOrdinal (A ∩ β) β) := by definability
  apply hd.of_iff
  intro v
  change v 0 = mahloOperation (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_mahloOperation]

theorem mahloOperation_mono {A B α : V} (h : A ⊆ B) :
    mahloOperation A α ⊆ mahloOperation B α := by
  intro β hβ
  obtain ⟨hb, hl, hω, hs⟩ := mem_mahloOperation.mp hβ
  exact mem_mahloOperation.mpr ⟨hb, hl, hω, hs.mono
    (fun x hx ↦ mem_inter_iff.mpr ⟨h x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩)
    (fun x hx ↦ (mem_inter_iff.mp hx).2)⟩

@[simp] theorem mahloOperation_empty (α : V) : mahloOperation ∅ α = ∅ := by
  apply mem_ext
  intro β
  simp only [not_mem_empty, iff_false]
  intro hβ
  obtain ⟨_, hl, _, hs⟩ := mem_mahloOperation.mp hβ
  obtain ⟨x, hx⟩ := hs.2.2 β hl.club_self
  exact not_mem_empty (mem_inter_iff.mp (mem_inter_iff.mp hx).1).1

theorem stationary_union_iff_of_cofinality {A B α : V}
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hA : A ⊆ α) (hB : B ⊆ α) :
    IsStationaryInOrdinal (A ∪ B) α ↔ IsStationaryInOrdinal A α ∨ IsStationaryInOrdinal B α := by
  have hu : A ∪ B ⊆ α := fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hB x)
  constructor
  · intro hs
    by_contra hn
    have hna : ¬ IsStationaryInOrdinal A α := fun h ↦ hn (Or.inl h)
    have hnb : ¬ IsStationaryInOrdinal B α := fun h ↦ hn (Or.inr h)
    have hI := nonstationaryIdeal_isIdeal_of_cofinality hα hω
    exact (nonstationary_iff_not_stationary hα.1 hu).mp
      (hI.union_mem A ((nonstationary_iff_not_stationary hα.1 hA).mpr hna)
        B ((nonstationary_iff_not_stationary hα.1 hB).mpr hnb)) hs
  · intro hs
    exact hs.elim (fun h ↦ h.mono (fun x hx ↦ mem_union_iff.mpr (Or.inl hx)) hu)
      (fun h ↦ h.mono (fun x hx ↦ mem_union_iff.mpr (Or.inr hx)) hu)

theorem mahloOperation_union (A B α : V) :
    mahloOperation (A ∪ B) α = mahloOperation A α ∪ mahloOperation B α := by
  apply mem_ext
  intro β
  constructor
  · intro h
    obtain ⟨hb, hl, hω, hs⟩ := mem_mahloOperation.mp h
    have he : (A ∪ B) ∩ β = (A ∩ β) ∪ (B ∩ β) := by
      ext x
      simp only [mem_inter_iff, mem_union_iff]
      tauto
    rw [he] at hs
    have hOr := (stationary_union_iff_of_cofinality hl hω
      (fun x hx ↦ (mem_inter_iff.mp hx).2) (fun x hx ↦ (mem_inter_iff.mp hx).2)).mp hs
    exact mem_union_iff.mpr (hOr.elim
      (fun h ↦ Or.inl (mem_mahloOperation.mpr ⟨hb, hl, hω, h⟩))
      (fun h ↦ Or.inr (mem_mahloOperation.mpr ⟨hb, hl, hω, h⟩)))
  · intro h
    exact (mem_union_iff.mp h).elim
      (mahloOperation_mono (fun x hx ↦ mem_union_iff.mpr (Or.inl hx)) β)
      (mahloOperation_mono (fun x hx ↦ mem_union_iff.mpr (Or.inr hx)) β)

theorem mahloOperation_nonstationary {A α : V}
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hA : A ∈ nonstationaryIdeal α) : mahloOperation A α ∈ nonstationaryIdeal α := by
  obtain ⟨_, C, hC, hd⟩ := mem_nonstationaryIdeal_iff.mp hA
  refine mem_nonstationaryIdeal_iff.mpr ⟨sep_subset, ordinalLimitPoints C α,
    hC.2.limitPoints_club_of_cofinality hα hω, ?_⟩
  apply mem_ext
  intro β
  simp only [not_mem_empty, iff_false]
  intro h
  obtain ⟨hβC, hβM⟩ := mem_inter_iff.mp h
  obtain ⟨hβα, hp⟩ := mem_ordinalLimitPoints.mp hβC
  have hs := (mem_mahloOperation.mp hβM).2.2.2
  obtain ⟨x, hx⟩ := hs.2.2 _ (hC.1.club_initial_segment hβα hp)
  exact not_mem_empty (hd ▸ mem_inter_iff.mpr
    ⟨(mem_inter_iff.mp (mem_inter_iff.mp hx).2).1,
      (mem_inter_iff.mp (mem_inter_iff.mp hx).1).1⟩)

theorem mahloOperation_difference_subset (A B α : V) :
    mahloOperation A α \ mahloOperation B α ⊆ mahloOperation (A \ B) α := by
  have h : A ⊆ B ∪ (A \ B) := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union_iff.mpr (Or.inl hb)
    · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hx, hb⟩))
  intro β hβ
  obtain ⟨ha, hb⟩ := mem_sdiff_iff.mp hβ
  have hh := mahloOperation_mono (α := α) h β ha
  rw [mahloOperation_union] at hh
  exact (mem_union_iff.mp hh).resolve_left hb

/-- Equality modulo nonstationary symmetric difference is respected. -/
theorem mahloOperation_compatible {A B α : V}
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (h : (A \ B) ∪ (B \ A) ∈ nonstationaryIdeal α) :
    (mahloOperation A α \ mahloOperation B α) ∪
      (mahloOperation B α \ mahloOperation A α) ∈ nonstationaryIdeal α := by
  have hI := nonstationaryIdeal_isIdeal_of_cofinality hα hω
  have hab := hI.downward _ h (A \ B) (fun x hx ↦ mem_union_iff.mpr (Or.inl hx))
  have hba := hI.downward _ h (B \ A) (fun x hx ↦ mem_union_iff.mpr (Or.inr hx))
  exact hI.union_mem _ (hI.downward _ (mahloOperation_nonstationary hα hω hab) _
      (mahloOperation_difference_subset A B α))
    _ (hI.downward _ (mahloOperation_nonstationary hα hω hba) _
      (mahloOperation_difference_subset B A α))

/-- Representative-free lift to the existing internal Boolean quotient. -/
instance mahloOperation.definable_left (α : V) :
    ℒₛₑₜ-function₁[V] (fun A ↦ mahloOperation A α) := by definability

noncomputable def mahloQuotientOperation (α j m c X : V) : V :=
  quotientLift (booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c)
    (℘ α) (fun A ↦ mahloOperation A α) X

instance mahloQuotientOperation.definable (α j m c : V) :
    ℒₛₑₜ-function₁[V] (mahloQuotientOperation α j m c) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ z, z ∈ Y ↔ z ∈ ℘ α ∧ ∃ A ∈ X,
    ⟨mahloOperation A α, z⟩ₖ ∈ booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c) := by definability
  apply hd.of_iff
  intro v
  change v 0 = mahloQuotientOperation α j m c (v 1) ↔ _
  simp only [mem_ext_iff, mahloQuotientOperation, mem_quotientLift_iff]

namespace IsPowerSetBooleanAlgebraOn
variable {α j m c : V} (h : IsPowerSetBooleanAlgebraOn α j m c)
include h

theorem symmDiff_eq {A B : V} (hA : A ∈ ℘ α) (hB : B ∈ ℘ α) :
    booleanSymmDiff j m c A B = (A \ B) ∪ (B \ A) := by
  unfold booleanSymmDiff
  rw [h.join_eq _ (h.algebra.difference_mem hA hB) _ (h.algebra.difference_mem hB hA),
    h.difference_eq hA hB, h.difference_eq hB hA]

theorem mahlo_relation_compatible (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    {A B : V} (hA : A ∈ ℘ α) (hB : B ∈ ℘ α)
    (hab : ⟨A, B⟩ₖ ∈ booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c) :
    ⟨mahloOperation A α, mahloOperation B α⟩ₖ ∈
      booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c := by
  have hmA : mahloOperation A α ∈ ℘ α := mem_power_iff.mpr sep_subset
  have hmB : mahloOperation B α ∈ ℘ α := mem_power_iff.mpr sep_subset
  have hh := (mem_booleanIdealRelation.mp hab).2.2
  rw [h.symmDiff_eq hA hB] at hh
  refine mem_booleanIdealRelation.mpr ⟨hmA, hmB, ?_⟩
  rw [h.symmDiff_eq hmA hmB]
  exact mahloOperation_compatible hα hω hh

theorem mahloQuotientOperation_eq_class (hα : IsLimitOrdinal α)
    (hω : (ω : V) ∈ cofinality α) {A : V} (hA : A ∈ ℘ α) :
    let R := booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c
    mahloQuotientOperation α j m c (eqClass R (℘ α) A) =
      eqClass R (℘ α) (mahloOperation A α) := by
  have hR := h.algebra.idealRelation_isEquivalence (h.ideal (nonstationaryIdeal_isIdeal_of_cofinality hα hω))
  exact hR.quotientLift_eq_eqClass hR
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
    (fun _ ha _ hb ↦ h.mahlo_relation_compatible hα hω ha hb) hA

theorem mahloQuotientOperation_mem (hα : IsLimitOrdinal α)
    (hω : (ω : V) ∈ cofinality α) {X : V}
    (hX : X ∈ booleanQuotient (nonstationaryIdeal α) (℘ α) j m c) :
    mahloQuotientOperation α j m c X ∈ booleanQuotient (nonstationaryIdeal α) (℘ α) j m c := by
  obtain ⟨A, hA, rfl⟩ := exists_eqClass_of_mem_quotientSet hX
  rw [h.mahloQuotientOperation_eq_class hα hω hA]
  exact eqClass_mem_quotientSet (mem_power_iff.mpr sep_subset)

/-- The induced operation is an internal function on the quotient carrier. -/
theorem exists_mahloQuotientFunction (hα : IsLimitOrdinal α)
    (hω : (ω : V) ∈ cofinality α) :
    let Q := booleanQuotient (nonstationaryIdeal α) (℘ α) j m c
    ∃ F ∈ Q ^ Q, ∀ X ∈ Q, F ‘ X = mahloQuotientOperation α j m c X := by
  let Q := booleanQuotient (nonstationaryIdeal α) (℘ α) j m c
  obtain ⟨F, hF, hg⟩ := graph_exists_mem_function_of_definableFunction Q Q
    (mahloQuotientOperation α j m c) (by infer_instance)
    (fun _ hX ↦ h.mahloQuotientOperation_mem hα hω hX)
  exact ⟨F, hF, fun X hX ↦ value_eq_of_kpair_mem hF ((hg X hX _).mpr rfl)⟩

end IsPowerSetBooleanAlgebraOn
end LO.FirstOrder.SetTheory
