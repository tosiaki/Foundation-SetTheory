module

public import Foundation.FirstOrder.SetTheory.RamseyCardinal
public import Foundation.FirstOrder.SetTheory.SmallSubsets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite sets of naturals that contain their own finite cardinality. -/
noncomputable def finiteSizeMemberSets : V :=
  {s ∈ finiteSubsets (ω : V); ∃ n ∈ (ω : V), s ≋ n ∧ n ∈ s}

theorem finiteSizeMemberSets_iff {s n : V} (hs : s ⊆ (ω : V)) (hn : n ∈ (ω : V)) (he : s ≋ n) :
    s ∈ (finiteSizeMemberSets : V) ↔ n ∈ s := by
  constructor
  · intro hh
    obtain ⟨_, m, hm, hem, hms⟩ := mem_sep_iff.mp hh
    have hnm := IsCardinal.eq_of_cardEQ (isCardinal_of_mem_ω hn) (isCardinal_of_mem_ω hm)
      (he.symm.trans hem)
    exact hnm.symm ▸ hms
  · intro hh
    exact mem_sep_iff.mpr ⟨mem_finiteSubsets.mpr ⟨hs, n, hn, he⟩, n, hn, he, hh⟩

theorem finiteSizeMemberSets_splits (hAC : HasChoice V) {H : V}
    (hH : H ⊆ (ω : V)) (hSize : H ≋ (ω : V)) :
    ∃ n ∈ (ω : V), (∃ s ∈ subsetsOfCardinality H n, s ∈ (finiteSizeMemberSets : V)) ∧
      (∃ s ∈ subsetsOfCardinality H n, s ∉ (finiteSizeMemberSets : V)) := by
  have hRest0 := hAC.sdiff_cardEQ_of_small (subset_refl (ω : V)) hSize
    ((IsFinite.singleton (0 : V)).cardLT_of_omega_subset (subset_refl _))
  obtain ⟨e, he, _⟩ := hRest0.ge
  obtain ⟨n, hn, _⟩ := exists_of_mem_function he 0 zero_mem_ω
  obtain ⟨hnH, hn0⟩ := mem_sdiff_iff.mp hn
  have hnω := hH n hnH
  have hnz : n ≠ 0 := fun hh ↦ hn0 (mem_singleton_iff.mpr hh)
  obtain ⟨m, hm, hnm⟩ := (mem_ω_eq_zero_or_eq_succ hnω).resolve_left hnz
  have hRest := hAC.sdiff_cardEQ_of_small (subset_refl (ω : V)) hSize
    ((IsFinite.singleton n).cardLT_of_omega_subset (subset_refl _))
  obtain ⟨s, hs⟩ := isNonempty_subsetsOfCardinality_iff.mpr
    ((cardLE_of_subset (IsOrdinal.ω.transitive _ hm)).trans hRest.ge)
  obtain ⟨t, ht⟩ := isNonempty_subsetsOfCardinality_iff.mpr
    ((cardLE_of_subset (IsOrdinal.ω.transitive _ hnω)).trans hRest.ge)
  have hs' := mem_subsetsOfCardinality.mp hs
  have ht' := mem_subsetsOfCardinality.mp ht
  have hns : n ∉ s := fun hh ↦ (mem_sdiff_iff.mp (hs'.1 n hh)).2 (mem_singleton_iff.mpr rfl)
  have hnt : n ∉ t := fun hh ↦ (mem_sdiff_iff.mp (ht'.1 n hh)).2 (mem_singleton_iff.mpr rfl)
  have hsH : insert n s ⊆ H := by
    intro x hx
    exact (mem_insert.mp hx).elim (fun hh ↦ hh.symm ▸ hnH)
      (fun hh ↦ (mem_sdiff_iff.mp (hs'.1 x hh)).1)
  have hsN : insert n s ≋ n := by
    rw [hnm]
    exact hs'.2.insert_succ (hnm ▸ hns)
  have htH : t ⊆ H := fun x hx ↦ (mem_sdiff_iff.mp (ht'.1 x hx)).1
  exact ⟨n, hnω, ⟨insert n s, mem_subsetsOfCardinality.mpr ⟨hsH, hsN⟩,
    (finiteSizeMemberSets_iff (subset_trans hsH hH) hnω hsN).mpr (mem_insert.mpr (Or.inl rfl))⟩,
    ⟨t, mem_subsetsOfCardinality.mpr ⟨htH, ht'.2⟩,
      fun hh ↦ hnt ((finiteSizeMemberSets_iff (subset_trans htH hH) hnω ht'.2).mp hh)⟩⟩

theorem not_hasRamseyProperty_omega (hAC : HasChoice V) : ¬ HasRamseyProperty (ω : V) := by
  intro h
  let R : V := finiteSizeMemberSets
  let B := finiteSubsets (ω : V) \ R
  have hu : R ∪ B = finiteSubsets (ω : V) := by
    apply mem_ext_iff.mpr
    intro s
    constructor
    · intro hs
      exact (mem_union_iff.mp hs).elim (fun hh ↦ (mem_sep_iff.mp hh).1)
        (fun hh ↦ (mem_sdiff_iff.mp hh).1)
    · intro hs
      by_cases hh : s ∈ R
      · exact mem_union_iff.mpr (Or.inl hh)
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hs, hh⟩))
  have hd : R ∩ B = ∅ := by
    apply subset_antisymm _ (empty_subset _)
    intro s hs
    have hh := mem_inter_iff.mp hs
    exact ((mem_sdiff_iff.mp hh.2).2 hh.1).elim
  obtain ⟨H, hH, hs, hhom⟩ := h R B hu hd
  obtain ⟨n, hn, ⟨s, hsH, hsR⟩, ⟨t, htH, htR⟩⟩ := finiteSizeMemberSets_splits hAC hH hs
  rcases hhom n hn with hh | hh
  · exact htR (hh t htH)
  · exact (mem_sdiff_iff.mp (hh s hsH)).2 hsR

theorem IsRamseyCardinal.isWeaklyCompact {κ : V} (h : IsRamseyCardinal κ)
    (hAC : HasChoice V) : IsWeaklyCompact κ := by
  have hn : κ ≠ (ω : V) := fun hh ↦ not_hasRamseyProperty_omega hAC (hh ▸ h.2.2)
  letI := h.1.1
  have hω : (ω : V) ∈ κ := by
    rcases IsOrdinal.subset_iff.mp h.2.1 with hh | hh
    · exact (hn hh.symm).elim
    · exact hh
  exact ⟨h.1, hω, h.2.2.pair_partition⟩

end LO.FirstOrder.SetTheory
