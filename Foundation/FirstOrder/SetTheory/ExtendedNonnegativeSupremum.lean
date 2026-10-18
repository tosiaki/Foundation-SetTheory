module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeReal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsExtendedNonnegativeUpperBound (A u : V) : Prop :=
  u ∈ (extendedNonnegativeReals : V) ∧ ∀ x ∈ A, extendedNonnegativeRealLE x u

def IsExtendedNonnegativeSupremum (A s : V) : Prop :=
  IsExtendedNonnegativeUpperBound A s ∧
    ∀ u, IsExtendedNonnegativeUpperBound A u → extendedNonnegativeRealLE s u

instance IsExtendedNonnegativeUpperBound.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeUpperBound := by
  unfold IsExtendedNonnegativeUpperBound
  definability

instance IsExtendedNonnegativeSupremum.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeSupremum := by
  unfold IsExtendedNonnegativeSupremum
  definability

/-- Supremum of an arbitrary family, with empty supremum zero and
unbounded supremum infinity. Padding by zero handles both uniformly. -/
noncomputable def extendedNonnegativeSupremum (A : V) : V := by
  classical
  exact if IsBoundedAbove (A ∪ {realZero}) then ⋃ˢ (A ∪ {realZero}) else nonnegativeRealInfinity

theorem extendedNonnegativeSupremum_spec {A : V}
    (hA : A ⊆ (extendedNonnegativeReals : V)) :
    IsExtendedNonnegativeSupremum A (extendedNonnegativeSupremum A) := by
  classical
  let B := A ∪ {(realZero : V)}
  have hz : (realZero : V) ∈ B := mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
  have hBE : B ⊆ (extendedNonnegativeReals : V) := by
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact hA x hx
    · exact (mem_singleton_iff.mp hx).symm ▸ zero_mem_extendedNonnegativeReals
  have hAB : A ⊆ B := fun x hx ↦ mem_union_iff.mpr (Or.inl hx)
  have hFiniteUpper : ∀ u, IsExtendedNonnegativeUpperBound A u →
      u ∈ (reals : V) → IsUpperBound B u := by
    intro u hu huR
    refine ⟨huR, ?_⟩
    intro x hx
    have hxu : extendedNonnegativeRealLE x u := by
      rcases mem_union_iff.mp hx with hx | hx
      · exact hu.2 x hx
      · rw [mem_singleton_iff.mp hx]
        exact zero_extendedNonnegativeRealLE hu.1
    have hxR : x ∈ (reals : V) := by
      rcases mem_extendedNonnegativeReals.mp hxu.1 with hxTop | hxFinite
      · have hTopSub : (rationals : V) ⊆ u := by
          simpa only [hxTop, nonnegativeRealInfinity] using hxu.2.2
        have he := subset_antisymm hTopSub (subset_rationals_of_mem_reals huR)
        exact (ne_nonnegativeRealInfinity_of_real huR he.symm).elim
      · exact hxFinite.2.1
    exact ⟨hxR, huR, hxu.2.2⟩
  by_cases hBound : IsBoundedAbove B
  · have hSup := sUnion_isLeastUpperBound_of_exists_mem_of_boundedAbove ⟨realZero, hz⟩ hBound
    have hNonneg := hSup.1.2 realZero hz
    have hsE := mem_extendedNonnegativeReals.mpr (Or.inr hNonneg)
    have he : extendedNonnegativeSupremum A = ⋃ˢ B := by
      change (if IsBoundedAbove B then ⋃ˢ B else nonnegativeRealInfinity) = ⋃ˢ B
      exact if_pos hBound
    rw [he]
    refine ⟨⟨hsE, ?_⟩, ?_⟩
    · intro x hx
      exact ⟨hA x hx, hsE, (hSup.1.2 x (hAB x hx)).2.2⟩
    · intro u hu
      rcases mem_extendedNonnegativeReals.mp hu.1 with rfl | huFinite
      · exact extendedNonnegativeRealLE_infinity hsE
      · exact ⟨hsE, hu.1, (hSup.2 u (hFiniteUpper u hu huFinite.2.1)).2.2⟩
  · have he : extendedNonnegativeSupremum A = nonnegativeRealInfinity := by
      change (if IsBoundedAbove B then ⋃ˢ B else nonnegativeRealInfinity) = nonnegativeRealInfinity
      exact if_neg hBound
    rw [he]
    refine ⟨⟨infinity_mem_extendedNonnegativeReals,
      fun x hx ↦ extendedNonnegativeRealLE_infinity (hA x hx)⟩, ?_⟩
    intro u hu
    rcases mem_extendedNonnegativeReals.mp hu.1 with rfl | huFinite
    · exact extendedNonnegativeRealLE_refl infinity_mem_extendedNonnegativeReals
    · exact (hBound ⟨u, hFiniteUpper u hu huFinite.2.1⟩).elim

theorem IsExtendedNonnegativeSupremum.unique {A s t : V}
    (hs : IsExtendedNonnegativeSupremum A s) (ht : IsExtendedNonnegativeSupremum A t) : s = t :=
  extendedNonnegativeRealLE_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

@[simp] theorem extendedNonnegativeSupremum_empty :
    extendedNonnegativeSupremum (∅ : V) = realZero := by
  have hs := extendedNonnegativeSupremum_spec (empty_subset (extendedNonnegativeReals : V))
  apply hs.unique
  refine ⟨⟨zero_mem_extendedNonnegativeReals, ?_⟩, ?_⟩
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro u hu
    exact zero_extendedNonnegativeRealLE hu.1

theorem extendedNonnegativeSupremum_eq_infinity_of_mem {A : V}
    (hA : A ⊆ (extendedNonnegativeReals : V)) (hTop : nonnegativeRealInfinity ∈ A) :
    extendedNonnegativeSupremum A = nonnegativeRealInfinity := by
  have hs := extendedNonnegativeSupremum_spec hA
  exact extendedNonnegativeRealLE_antisymm
    (extendedNonnegativeRealLE_infinity hs.1.1) (hs.1.2 _ hTop)

end LO.FirstOrder.SetTheory
