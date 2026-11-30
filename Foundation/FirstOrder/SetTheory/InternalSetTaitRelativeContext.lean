module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedSequents
public import Foundation.FirstOrder.SetTheory.InternalSetTaitGuardPrefix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A translated open sequent may use a native finite prefix of assumptions
that its free variables belong to the interpreted domain. -/
def InternalSetRelativelyProvable (U G Γ : V) : Prop :=
  ∃ n ∈ (ω : V), InternalSetTaitProvable U (internalSetRelativizeSequent G Γ ∪ internalSetGuardPrefix G n)

instance InternalSetRelativelyProvable.definable : ℒₛₑₜ-relation₃[V] InternalSetRelativelyProvable := by
  unfold InternalSetRelativelyProvable
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  · apply Language.DefinableRel.comp (P := InternalSetTaitProvable)
    · exact .projection 1
    · exact Language.DefinableFunction₂.comp (F := union)
        (Language.DefinableFunction₂.comp (F := internalSetRelativizeSequent) (.projection 2) (.projection 3))
        (Language.DefinableFunction₂.comp (F := internalSetGuardPrefix) (.projection 2) (.projection 0))

theorem internalSetRelativizeSequent_insert_union (G p Γ Δ : V) :
    internalSetRelativizeSequent G (insert p Γ) ∪ Δ =
      insert (internalSetRelativize G p) (internalSetRelativizeSequent G Γ ∪ Δ) := by
  ext q
  simp only [internalSetRelativizeSequent_insert, mem_union_iff, mem_insert, or_assoc]

theorem InternalSetRelativelyProvable.of_provable {U G Γ : V}
    (h : InternalSetTaitProvable U (internalSetRelativizeSequent G Γ)) :
    InternalSetRelativelyProvable U G Γ :=
  ⟨0, zero_mem_ω, by simpa [internalSetGuardPrefix_zero] using h⟩

theorem InternalSetRelativelyProvable.weaken {U G Γ Δ : V} (h : InternalSetRelativelyProvable U G Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΔ : IsInternalSetSequent Δ) (hSub : Γ ⊆ Δ) :
    InternalSetRelativelyProvable U G Δ := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,h.weaken ((hΔ.relativize (hG.mono_free (empty_subset _))).union
    (internalSetGuardPrefix_sequent hG hn)) (fun p hp ↦ mem_union_iff.mpr ?_)⟩
  exact (mem_union_iff.mp hp).imp (internalSetRelativizeSequent_mono G hSub p) id

/-- Enlarge the auxiliary prefix without changing the sequent being interpreted. -/
theorem InternalSetTaitProvable.enlarge_guardPrefix {U G Γ n m : V}
    (h : InternalSetTaitProvable U (Γ ∪ internalSetGuardPrefix G n))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hm : m ∈ (ω : V)) (hnm : n ⊆ m) :
    InternalSetTaitProvable U (Γ ∪ internalSetGuardPrefix G m) := by
  apply h.weaken ((h.sequent.subset (subset_union_left _ _)).union (internalSetGuardPrefix_sequent hG hm))
  intro p hp
  exact mem_union_iff.mpr ((mem_union_iff.mp hp).imp id (internalSetGuardPrefix_mono G hnm p))

/-- Both premises of a binary inference can use the same finite prefix. -/
theorem InternalSetRelativelyProvable.common_prefix {U G Γ Δ : V}
    (h : InternalSetRelativelyProvable U G Γ) (k : InternalSetRelativelyProvable U G Δ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    ∃ m ∈ (ω : V), InternalSetTaitProvable U (internalSetRelativizeSequent G Γ ∪ internalSetGuardPrefix G m) ∧
      InternalSetTaitProvable U (internalSetRelativizeSequent G Δ ∪ internalSetGuardPrefix G m) := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,k⟩ := k
  letI := IsOrdinal.nat hm
  letI := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := m) (β := n) with hmn | rfl | hnm
  · exact ⟨n,hn,h.enlarge_guardPrefix hG hn (IsOrdinal.subset_iff.mpr (Or.inr hmn)),k⟩
  · exact ⟨_,hm,h,k⟩
  · exact ⟨m,hm,h,k.enlarge_guardPrefix hG hm (IsOrdinal.subset_iff.mpr (Or.inr hnm))⟩

end LO.FirstOrder.SetTheory
