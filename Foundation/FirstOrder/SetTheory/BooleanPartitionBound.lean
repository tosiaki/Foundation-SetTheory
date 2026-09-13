module

public import Foundation.FirstOrder.SetTheory.BooleanAntichainRefinement

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def booleanAntichainHits (A m z p : V) : V :=
  sep A (fun a ↦ m ‘ ⟨a, p⟩ₖ ≠ z) (by definability)

@[simp] theorem mem_booleanAntichainHits {A m z p a : V} :
    a ∈ booleanAntichainHits A m z p ↔ a ∈ A ∧ m ‘ ⟨a, p⟩ₖ ≠ z := mem_sep_iff

instance booleanAntichainHits.definable : ℒₛₑₜ-function₄[V] booleanAntichainHits := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H A m z p : V ↦
      ∀ a, a ∈ H ↔ a ∈ A ∧ m ‘ ⟨a, p⟩ₖ ≠ z) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanAntichainHits (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanAntichainHits]

/-- Distinct members of an antichain have distinct nonzero meets with p.
Hence the members meeting p are equinumerous with an antichain below p. -/
theorem IsBooleanAlgebraOn.antichain_hits_projection
    {A B j m c z o p : V} (h : IsBooleanAlgebraOn B j m c z o)
    (hA : IsBooleanAntichainOn A B m z) (hp : p ∈ B) :
    ∃ K : V, IsBooleanAntichainOn K B m z ∧ K ⊆ booleanInterval B m p ∧
      booleanAntichainHits A m z p ≋ K := by
  let H := booleanAntichainHits A m z p
  have hx : ∀ a ∈ H, a ∈ B := fun a ha ↦ hA.1 a (mem_booleanAntichainHits.mp ha).1
  let F : V → V := fun a ↦ m ‘ ⟨a, p⟩ₖ
  have hF : ∀ a ∈ H, F a ∈ booleanInterval B m p := fun a ha ↦
    (h.mem_interval_iff_le hp).mpr ⟨h.meet_mem (hx a ha) hp, h.meet_le_right (hx a ha) hp⟩
  have hNz : ∀ a ∈ H, F a ≠ z := fun a ha ↦ (mem_booleanAntichainHits.mp ha).2
  have hDis : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → m ‘ ⟨F a, F b⟩ₖ = z := by
    intro a ha b hb hab
    exact h.disjoint_of_le_disjoint (h.meet_mem (hx a ha) hp) (h.meet_mem (hx b hb) hp)
      (hx a ha) (hx b hb) (h.meet_le_left (hx a ha) hp) (h.meet_le_left (hx b hb) hp)
      (hA.2.2 a (mem_booleanAntichainHits.mp ha).1 b (mem_booleanAntichainHits.mp hb).1 hab)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction H (booleanInterval B m p) F
    (by dsimp [F]; definability) hF
  have hv : ∀ a ∈ H, f ‘ a = F a := fun a ha ↦ value_eq_of_kpair_mem hf ((hGraph a ha _).mpr rfl)
  have hi : Injective f := by
    intro a b t hat hbt
    have ha := (mem_of_mem_functions hf hat).1
    have hb := (mem_of_mem_functions hf hbt).1
    have he : F a = F b := ((hGraph a ha t).mp hat).symm.trans ((hGraph b hb t).mp hbt)
    by_contra hab
    have hh := hDis a ha b hb hab
    rw [he, h.meet_self (h.meet_mem (hx b hb) hp)] at hh
    exact hNz b hb hh
  have hSub := range_subset_of_mem_function hf
  refine ⟨range f, ⟨fun t ht ↦ (mem_booleanInterval.mp (hSub t ht)).1, ?_, ?_⟩,
    hSub, CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hi, rfl⟩⟩
  · intro hz
    obtain ⟨a, ha, haz⟩ := function_range_preimage hf hz
    exact hNz a ha ((hv a ha).symm.trans haz)
  · intro s hs t ht hst
    obtain ⟨a, ha, has⟩ := function_range_preimage hf hs
    obtain ⟨b, hb, hbt⟩ := function_range_preimage hf ht
    have hsF : s = F a := has.symm.trans (hv a ha)
    have htF : t = F b := hbt.symm.trans (hv b hb)
    rw [hsF, htF]
    exact hDis a ha b hb (fun he ↦ hst (hsF.trans (he ▸ htF.symm)))

variable [V ⊧ₘ* 𝗭𝗙]

namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

theorem antichain_hits_cardLT (hAC : HasChoice V) {A p : V}
    (hA : IsBooleanAntichainOn A B m z) (hp : p ∈ B) (hpz : p ≠ z) :
    booleanAntichainHits A m z p <# booleanIntervalSaturation B m c z p := by
  obtain ⟨K, hK, hSub, he⟩ := h.1.antichain_hits_projection hA hp
  have hLT := (h.interval_isComplete hp hpz).antichain_cardLT_saturation hAC
    ((h.1.interval_antichain_iff hp hSub).mpr hK)
  exact ⟨he.le.trans hLT.1, fun hLE ↦ hLT.2 (hLE.trans he.le)⟩

/-- Uniform local saturation bounds and a bound on the partition size
bound every ambient antichain. No single large component is assumed. -/
theorem antichain_cardLE_of_partition_bound (hAC : HasChoice V) {A P ν : V}
    (hA : IsBooleanAntichainOn A B m z) (hP : IsBooleanPartitionOf P B m c z o)
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hPν : P ≤# ν)
    (hLocal : ∀ p ∈ P, booleanIntervalSaturation B m c z p ⊆ ν) : A ≤# ν := by
  let F : V → V := booleanAntichainHits A m z
  have hF : ℒₛₑₜ-function₁[V] F := by
    exact Language.DefinableFunction₄.comp (F := booleanAntichainHits)
      (by definability) (by definability) (by definability) (by definability)
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction P (℘ A) F hF
    (fun p _ ↦ mem_power_iff.mpr sep_subset)
  have hv : ∀ p ∈ P, g ‘ p = F p := fun p hp ↦ value_eq_of_kpair_mem hg ((hGraph p hp _).mpr rfl)
  have hUnion : ⋃ˢ range g = A := by
    apply subset_antisymm
    · intro a ha
      obtain ⟨D, hD, haD⟩ := mem_sUnion_iff.mp ha
      obtain ⟨p, hp, he⟩ := function_range_preimage hg hD
      have haF : a ∈ F p := (he.symm.trans (hv p hp)) ▸ haD
      exact (mem_booleanAntichainHits.mp haF).1
    · intro a ha
      obtain ⟨p, hp, hpa⟩ := h.1.partition_meets_nonzero hP (hA.1 a ha) (fun he ↦ hA.2.1 (he ▸ ha))
      have haF : a ∈ F p := mem_booleanAntichainHits.mpr
        ⟨ha, by simpa only [h.1.meet_comm (hA.1 a ha) (hP.1.1 p hp)] using hpa⟩
      exact mem_sUnion_iff.mpr ⟨g ‘ p, value_mem_range hg hp, (hv p hp) ▸ haF⟩
  rw [← hUnion]
  apply hAC.sUnion_cardLE_of_bound hν hων ((hAC.range_cardLE hg).trans hPν)
  intro D hD
  obtain ⟨p, hp, he⟩ := function_range_preimage hg hD
  have hpz : p ≠ z := fun he ↦ hP.1.2.1 (he ▸ hp)
  have hLE := (h.antichain_hits_cardLT hAC hA (hP.1.1 p hp) hpz).1.trans (cardLE_of_subset (hLocal p hp))
  simpa only [← he, hv p hp, F] using hLE

theorem saturation_subset_hartogs_of_partition_bound (hAC : HasChoice V) {P ν : V}
    (hP : IsBooleanPartitionOf P B m c z o) (hν : IsCardinal ν)
    (hων : (ω : V) ⊆ ν) (hPν : P ≤# ν)
    (hLocal : ∀ p ∈ P, booleanIntervalSaturation B m c z p ⊆ ν) :
    booleanSaturation B m c z o ⊆ hartogs ν := by
  have hH := hartogs_least_cardinal_above_of_isCardinal hν
  apply (booleanSaturation_spec B m c z o).2
  apply (h.saturated_iff_no_antichain hH.1 (subset_trans hων (hH.1.1.transitive _ hH.2.1))).mpr
  rintro ⟨A, hA, he⟩
  exact hartogs_not_cardLE ν (he.ge.trans (h.antichain_cardLE_of_partition_bound hAC hA hP hν hων hPν hLocal))

end IsCompleteBooleanAlgebraOn
end LO.FirstOrder.SetTheory
