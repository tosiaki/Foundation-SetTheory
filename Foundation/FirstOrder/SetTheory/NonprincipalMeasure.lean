module

public import Foundation.FirstOrder.SetTheory.TwoValuedMeasureUltrafilter
public import Foundation.FirstOrder.SetTheory.UltrafilterMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem realOne_ne_realZero : (realOne : V) ≠ realZero := by
  intro he
  have hq := realOfRational_injective
    (rationalOfNat_mem_rationals (V := V) one_mem_ω)
    (rationalOfNat_mem_rationals (V := V) zero_mem_ω) he
  exact one_ne_zero ((rationalOfNat_eq_iff one_mem_ω zero_mem_ω).mp hq)

def HasNonprincipalSigmaUltrafilter (X : V) : Prop :=
  ∃ U, IsUltrafilterOn U X ∧ IsSigmaCompleteFilterOn U X ∧ ¬ IsPrincipalFilterOn U X

def HasNontrivialTwoValuedProbabilityMeasure (X : V) : Prop :=
  ∃ μ, IsProbabilityMeasureOn μ (℘ X) X ∧ IsTwoValuedMeasureOn μ (℘ X) X ∧
    IsNontrivialMeasureOn μ (℘ X) X

instance HasNonprincipalSigmaUltrafilter.definable :
    ℒₛₑₜ-predicate[V] HasNonprincipalSigmaUltrafilter := by
  unfold HasNonprincipalSigmaUltrafilter
  definability

instance HasNontrivialTwoValuedProbabilityMeasure.definable :
    ℒₛₑₜ-predicate[V] HasNontrivialTwoValuedProbabilityMeasure := by
  unfold HasNontrivialTwoValuedProbabilityMeasure
  definability

theorem nonprincipalSigmaUltrafilter_iff_nontrivialTwoValuedProbabilityMeasure {X : V} :
    HasNonprincipalSigmaUltrafilter X ↔ HasNontrivialTwoValuedProbabilityMeasure X := by
  constructor
  · rintro ⟨U, hU, hσ, hnp⟩
    obtain ⟨hp, ht⟩ := hU.indicator_isMeasure hσ
    refine ⟨ultrafilterMeasure U X, hp, ht, hp.1, ?_⟩
    intro x hx
    have hs : ({x} : V) ⊆ X := fun y hy ↦ (mem_singleton_iff.mp hy) ▸ hx
    refine ⟨mem_power_iff.mpr hs, ultrafilterMeasure_value_of_not_mem hs ?_⟩
    intro hh
    exact hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hx, hh⟩)
  · rintro ⟨μ, hp, ht, hn⟩
    have hne : ∃ C ∈ ℘ X, μ ‘ C ≠ realZero :=
      ⟨X, mem_power_iff.mpr (subset_refl X), fun hz ↦ realOne_ne_realZero (hp.2.symm.trans hz)⟩
    obtain ⟨hU, hσ⟩ := ht.measureOneSets_ultrafilter hne
    refine ⟨measureOneSets μ X, hU, hσ, ?_⟩
    intro hpr
    obtain ⟨x, hx, hsing⟩ := hU.isPrincipal_iff_singleton_mem.mp hpr
    exact realOne_ne_realZero ((mem_measureOneSets.mp hsing).2.symm.trans (hn.2 x hx).2)

/-- A sigma-complete ultrafilter on an at most countable set is principal. -/
theorem IsUltrafilterOn.isPrincipal_of_countable {U X : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X) (hsmall : X ≤# (ω : V)) :
    IsPrincipalFilterOn U X := by
  obtain ⟨e, he, hr⟩ := exists_surjection_of_cardLE (hU.1.member_nonempty hU.1.space_mem) hsmall
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ X :=
    range_subset_of_mem_function he _ (value_mem_range he hn)
  obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ X)
    (fun n ↦ {e ‘ n}) (by definability) (by
      intro n hn
      exact mem_power_iff.mpr (fun x hx ↦ (mem_singleton_iff.mp hx) ▸ hev n hn))
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = {e ‘ n} :=
    value_eq_of_kpair_mem hf ((hgraph n hn _).mpr rfl)
  have hu : ⋃ˢ (range f) = X := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
    · intro x hx
      obtain ⟨n, hnx⟩ := mem_range_iff.mp (hr.symm ▸ hx)
      have hn := (mem_of_mem_functions he hnx).1
      refine mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, ?_⟩
      rw [hv n hn, value_eq_of_kpair_mem he hnx]
      simp
  obtain ⟨n, hn, hnU⟩ := (hU.mem_sequence_union_iff hσ hf).mp (hu.symm ▸ hU.1.space_mem)
  exact hU.isPrincipal_iff_singleton_mem.mpr ⟨e ‘ n, hev n hn, hv n hn ▸ hnU⟩

theorem HasNonprincipalSigmaUltrafilter.uncountable {κ : V}
    (h : HasNonprincipalSigmaUltrafilter κ) (hκ : IsCardinal κ) : (ω : V) ∈ κ := by
  obtain ⟨U, hU, hσ, hnp⟩ := h
  have hn : ¬ κ ⊆ (ω : V) := fun hh ↦ hnp (hU.isPrincipal_of_countable hσ (cardLE_of_subset hh))
  letI := hκ.1
  rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := κ) with hh | hh | hh
  · exact hh
  · exact (hn (hh ▸ subset_refl (ω : V))).elim
  · exact (hn (IsOrdinal.ω.transitive _ hh)).elim

end LO.FirstOrder.SetTheory
