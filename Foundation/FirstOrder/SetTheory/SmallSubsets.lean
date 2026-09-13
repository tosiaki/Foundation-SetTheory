module

public import Foundation.FirstOrder.SetTheory.FiniteSubsets

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

lemma IsFinite.cardLE_of_omega_subset {A κ : V} (hA : IsFinite A) (hωκ : (ω : V) ⊆ κ) : A ≤# κ := by
  obtain ⟨n, hn, he⟩ := hA
  exact he.le.trans (cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ hn) hωκ))

lemma HasChoice.union_cardLE_of_bound (hAC : HasChoice V) {A B κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hA : A ≤# κ) (hB : B ≤# κ) : A ∪ B ≤# κ := by
  let H : V := {A} ∪ {B}
  have hFin : IsFinite H := (IsFinite.singleton A).union (IsFinite.singleton B)
  have hBound : ∀ C ∈ H, C ≤# κ := by
    intro C hC
    rcases mem_union_iff.mp hC with hC | hC
    · exact (mem_singleton_iff.mp hC).symm ▸ hA
    · exact (mem_singleton_iff.mp hC).symm ▸ hB
  have hEq : ⋃ˢ H = A ∪ B := by ext x; simp [H]
  rw [← hEq]
  exact hAC.sUnion_cardLE_of_bound hκ hωκ (hFin.cardLE_of_omega_subset hωκ) hBound

/-- A finite union of two small sets is small even when κ is singular. -/
lemma HasChoice.union_cardLT (hAC : HasChoice V) {A B κ : V}
    (hωκ : (ω : V) ⊆ κ) (hA : A <# κ) (hB : B <# κ) : A ∪ B <# κ := by
  have hOrdered : ∀ X Y : V, X <# κ → Y <# κ → X ≤# Y → X ∪ Y <# κ := by
    intro X Y _hX hY hXY
    by_cases hFin : IsFinite Y
    · have hU : IsFinite (X ∪ Y) := (hFin.of_cardLE hXY).union hFin
      exact ⟨hU.cardLE_of_omega_subset hωκ, hU.not_cardLE_of_omega_subset hωκ⟩
    · have hc := hAC.card_spec Y
      have hω := hAC.omega_subset_card_of_infinite hFin
      have hU := (hAC.union_cardLE_of_bound hc.1 hω (hXY.trans hc.2.ge) hc.2.ge).trans hc.2.le
      exact ⟨hU.trans hY.1, fun h ↦ hY.2 (h.trans hU)⟩
  have ha := hAC.card_spec A
  have hb := hAC.card_spec B
  letI : IsOrdinal (card A) := ha.1.1
  letI : IsOrdinal (card B) := hb.1.1
  rcases IsOrdinal.subset_or_supset (α := card A) (β := card B) with h | h
  · exact hOrdered A B hA hB (ha.2.ge.trans ((cardLE_of_subset h).trans hb.2.le))
  · simpa only [union_comm] using hOrdered B A hB hA (hb.2.ge.trans ((cardLE_of_subset h).trans ha.2.le))

/-- Removing fewer than κ points from a κ-sized set leaves κ points. -/
theorem HasChoice.sdiff_cardEQ_of_small (hAC : HasChoice V) {X D κ : V}
    (hωκ : (ω : V) ⊆ κ) (hX : X ≋ κ) (hD : D <# κ) : X \ D ≋ κ := by
  have hUpper : X \ D ≤# κ := (cardLE_of_subset (fun x hx ↦ (mem_sdiff_iff.mp hx).1)).trans hX.le
  refine ⟨hUpper, ?_⟩
  by_contra hNo
  have hUnion := hAC.union_cardLT hωκ (show X \ D <# κ from ⟨hUpper, hNo⟩) hD
  apply hUnion.2
  apply hX.ge.trans (cardLE_of_subset ?_)
  intro x hx
  by_cases hxD : x ∈ D
  · exact mem_union_iff.mpr (Or.inr hxD)
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hx, hxD⟩))

end LO.FirstOrder.SetTheory
