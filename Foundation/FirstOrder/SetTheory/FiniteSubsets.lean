module

public import Foundation.FirstOrder.SetTheory.CardinalPowerBelow
public import Foundation.FirstOrder.SetTheory.FiniteWitnesses

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def finiteSubsets (X : V) : V := {s ∈ ℘ X ; IsFinite s}

@[simp] lemma mem_finiteSubsets {s X : V} : s ∈ finiteSubsets X ↔ s ⊆ X ∧ IsFinite s := by
  simp only [finiteSubsets, mem_sep_iff, mem_power_iff]

instance finiteSubsets.definable : ℒₛₑₜ-function₁[V] finiteSubsets := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ s, s ∈ Y ↔ s ⊆ X ∧ IsFinite s) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteSubsets (v 1) ↔ _
  simp only [mem_ext_iff, mem_finiteSubsets]

variable [V ⊧ₘ* 𝗭𝗙]

lemma IsFinite.power {X : V} (hX : IsFinite X) : IsFinite (℘ X) := by
  obtain ⟨n, hn, he⟩ := hX
  exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hn).of_cardLE
    (he.le.power.trans (two_pow_cardEQ_power n).ge)

lemma finiteSubsets_eq_subsetsBelow_omega (X : V) :
    finiteSubsets X = subsetsBelowCardinality X ω := by
  ext s
  simp only [mem_finiteSubsets, mem_subsetsBelowCardinality]
  constructor
  · rintro ⟨hs, n, hn, he⟩
    exact ⟨hs, n, hn, isCardinal_of_mem_ω hn, he⟩
  · rintro ⟨hs, n, hn, _, he⟩
    exact ⟨hs, n, hn, he⟩

lemma finite_power_cardLE_infinite_cardinal {κ n : V} (hκ : IsCardinal κ)
    (hωκ : (ω : V) ⊆ κ) (hn : n ∈ (ω : V)) : κ ^ n ≤# κ := by
  apply naturalNumber_induction (P := fun n ↦ κ ^ n ≤# κ) (by definability) ?_ ?_ n hn
  · have hZero : κ ^ (0 : V) = (1 : V) := by
      ext f
      simp only [mem_function_iff, zero_def, empty_prod, subset_empty_iff_eq_empty,
        not_mem_empty, false_implies, forall_const, and_true, one_def', mem_singleton_iff]
    rw [hZero]
    exact cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ one_mem_ω) hωκ)
  · intro k _ ih
    exact (function_insert_cardLE_prod κ k k).trans
      ((ih.prod (CardLE.refl κ)).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le)

lemma base_cardLE_finiteSubsets (X : V) : X ≤# finiteSubsets X := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction X (finiteSubsets X)
    (fun x ↦ ({x} : V)) (by definability) (by
      intro x hx
      exact mem_finiteSubsets.mpr ⟨by intro y hy; exact (mem_singleton_iff.mp hy) ▸ hx,
        IsFinite.singleton x⟩)
  refine ⟨f, hf, ?_⟩
  intro x y z hx hy
  have hxX := (mem_of_mem_functions hf hx).1
  have hyX := (mem_of_mem_functions hf hy).1
  have heq : ({x} : V) = {y} := ((hGraph x hxX z).mp hx).symm.trans ((hGraph y hyX z).mp hy)
  exact mem_singleton_iff.mp (heq ▸ (by simp : x ∈ ({x} : V)))

/-- Finite subsets of an infinite cardinal have that cardinality. This
version uses the existing AC theorem for subsets of bounded cardinality. -/
theorem HasChoice.finiteSubsets_cardEQ (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : finiteSubsets κ ≋ κ := by
  have hInf : ¬ IsFinite κ := fun h ↦ h.not_cardLE_of_omega_subset hωκ (CardLE.refl κ)
  have he := hAC.subsetsBelowCardinality_cardEQ hInf isCardinal_ω one_mem_ω (cardLE_of_subset hωκ)
  rw [card_eq_self_of_isCardinal hκ] at he
  have hBound : cardinalPowerBelow κ ω ⊆ κ := by
    apply cardinalPowerBelow_subset
    intro n hn _
    simpa only [card_eq_self_of_isCardinal hκ] using
      hAC.card_mono (finite_power_cardLE_infinite_cardinal hκ hωκ hn)
  refine ⟨?_, base_cardLE_finiteSubsets κ⟩
  rw [finiteSubsets_eq_subsetsBelow_omega]
  exact he.le.trans (cardLE_of_subset hBound)

theorem HasChoice.finiteSubsets_cardEQ_of_cardEQ (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hX : X ≋ κ) : finiteSubsets X ≋ κ := by
  have hInf : ¬ IsFinite X := fun h ↦ h.not_cardLE_of_omega_subset hωκ hX.ge
  have hκInf : ¬ IsFinite κ := fun h ↦ h.not_cardLE_of_omega_subset hωκ (CardLE.refl κ)
  have hCard : card X = κ := ((card_eq_iff X κ).mpr (Or.inl ⟨hκ, hX.symm⟩)).symm
  have heX := hAC.subsetsBelowCardinality_cardEQ hInf isCardinal_ω one_mem_ω
    ((cardLE_of_subset hωκ).trans hX.ge)
  have heκ := hAC.subsetsBelowCardinality_cardEQ hκInf isCardinal_ω one_mem_ω (cardLE_of_subset hωκ)
  rw [hCard] at heX
  rw [card_eq_self_of_isCardinal hκ] at heκ
  rw [← finiteSubsets_eq_subsetsBelow_omega] at heX heκ
  exact (heX.trans heκ.symm).trans (hAC.finiteSubsets_cardEQ hκ hωκ)

end LO.FirstOrder.SetTheory
