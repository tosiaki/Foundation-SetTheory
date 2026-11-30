module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRelativeContext
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizationSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetTaitGuardedQuantifiers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem internalSetShiftSequent_relativize {G Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetShiftSequent (internalSetRelativizeSequent G Γ) =
      internalSetRelativizeSequent G (internalSetShiftSequent Γ) := by
  ext q
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_internalSetShiftSequent.mp h
    obtain ⟨p,hp,rfl⟩ := mem_internalSetRelativizeSequent.mp hs
    exact mem_internalSetRelativizeSequent.mpr ⟨_,mem_internalSetShiftSequent.mpr ⟨p,hp,rfl⟩,
      internalSetSyntacticShift_relativize (hΓ.2 p hp) hG⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_internalSetRelativizeSequent.mp h
    obtain ⟨p,hp,rfl⟩ := mem_internalSetShiftSequent.mp hs
    exact mem_internalSetShiftSequent.mpr ⟨_,mem_internalSetRelativizeSequent.mpr ⟨p,hp,rfl⟩,
      (internalSetSyntacticShift_relativize (hΓ.2 p hp) hG).symm⟩

private theorem absorb_member {U Δ p : V} (h : InternalSetTaitProvable U (insert p Δ))
    (hΔ : IsInternalSetSequent Δ) (hp : p ∈ Δ) : InternalSetTaitProvable U Δ := by
  exact h.weaken hΔ (fun _ hx ↦ (mem_insert.mp hx).elim (fun he ↦ he ▸ hp) id)

/-- The eigenvariable is new, so a single extra initial-segment guard suffices
for the shifted premise even if its previous guard length was nonstandard. -/
theorem InternalSetRelativelyProvable.all_rule {U G Γ p : V}
    (h : InternalSetRelativelyProvable U G
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΓ : IsInternalSetSequent Γ)
    (hp : internalSetAll p ∈ Γ) : InternalSetRelativelyProvable U G Γ := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨n,hn,?_⟩
  have hp' := (isInternalSetFormula_all_iff.mp (hΓ.2 _ hp)).2
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hΔ := (hΓ.relativize hG').union (internalSetGuardPrefix_sequent hG hn)
  have hR := hp'.relativize hG'
  have hguard : IsInternalSetOpenFormula (internalSetGuardAt G 0) :=
    (hG'.syntacticSubst (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩)).neg
  have hStep := internalSetGuardPrefix_succ hG hn
  have hInc : internalSetGuardPrefix G n ⊆ internalSetGuardPrefix G (succ n) :=
    internalSetGuardPrefix_mono G (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx))
  apply absorb_member (hΔ := hΔ) (hp := mem_union_iff.mpr (Or.inl
    (mem_internalSetRelativizeSequent.mpr ⟨_,hp,internalSetRelativize_all G p |>.symm⟩)))
  apply InternalSetTaitProvable.guarded_all_intro_context hG hR hΔ
  apply h.weaken ((hΔ.shift.insert hR.syntacticFree).insert hguard)
  intro q hq
  rw [internalSetRelativizeSequent_insert, ← internalSetSyntacticFree_relativize hp' hG] at hq
  rw [internalSetShiftSequent_union,internalSetShiftSequent_relativize hΓ hG]
  rcases mem_union_iff.mp hq with hq | hq
  · rcases mem_insert.mp hq with rfl | hq
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl)))
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inl hq)))))
  · have hz := hInc _ hq
    rw [hStep] at hz
    rcases mem_insert.mp hz with h0 | hz
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inr hz)))))

/-- At zero bound arity every witness term is a free variable. Enlarge the
old guard segment to contain its index; the identity sequent supplies its guard. -/
theorem InternalSetRelativelyProvable.exs_rule {U G Γ p t : V}
    (h : InternalSetRelativelyProvable U G (insert (internalSetSyntacticSubst t p) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΓ : IsInternalSetSequent Γ)
    (hp : internalSetExs p ∈ Γ) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetRelativelyProvable U G Γ := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨i,hi,rfl⟩ : ∃ i ∈ (ω : V), t = internalSetFvar i := by
    rcases ht.2 with ⟨j,hj,_⟩ | x
    · exact (not_mem_empty hj).elim
    · exact x
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat hi
  obtain ⟨k,hk,hnk,hik⟩ : ∃ k ∈ (ω : V), n ⊆ k ∧ i ∈ k := by
    rcases IsOrdinal.subset_or_supset n (succ i) with a | a
    · exact ⟨succ i,ω_succ_closed hi,a,mem_succ_self i⟩
    · exact ⟨n,hn,subset_refl _,a _ (mem_succ_self i)⟩
  refine ⟨k,hk,?_⟩
  have hp' := (isInternalSetFormula_exs_iff.mp (hΓ.2 _ hp)).2
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hR := hp'.relativize hG'
  have hΔ := (hΓ.relativize hG').union (internalSetGuardPrefix_sequent hG hk)
  apply absorb_member (hΔ := hΔ) (hp := mem_union_iff.mpr (Or.inl
    (mem_internalSetRelativizeSequent.mpr ⟨_,hp,internalSetRelativize_exs G p |>.symm⟩)))
  apply InternalSetTaitProvable.guarded_exs_intro_of_guard_mem hG' hR ht hΔ
  · exact mem_union_iff.mpr (Or.inr (internalSetGuardAt_mem_guardPrefix G hik))
  · apply h.weaken (hΔ.insert (hR.syntacticSubst ht))
    rw [internalSetRelativizeSequent_insert, ← internalSetSyntacticSubst_relativize hp' hG ht]
    intro q hq
    rcases mem_union_iff.mp hq with hq | hq
    · rcases mem_insert.mp hq with rfl | hq
      · exact mem_insert.mpr (Or.inl rfl)
      · exact mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inl hq)))
    · exact mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inr (internalSetGuardPrefix_mono G hnk _ hq))))

theorem InternalSetRelativelyProvable.shift {U G Γ : V} (h : InternalSetRelativelyProvable U G Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΓ : IsInternalSetSequent Γ) :
    InternalSetRelativelyProvable U G (internalSetShiftSequent Γ) := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨succ n,ω_succ_closed hn,?_⟩
  have h' := h.shift
  rw [internalSetShiftSequent_union,internalSetShiftSequent_relativize hΓ hG] at h'
  apply h'.weaken ((hΓ.shift.relativize (hG.mono_free (empty_subset _))).union
    (internalSetGuardPrefix_sequent hG (ω_succ_closed hn)))
  rw [internalSetGuardPrefix_succ hG hn]
  intro q hq
  rcases mem_union_iff.mp hq with hq | hq
  · exact mem_union_iff.mpr (Or.inl hq)
  · exact mem_union_iff.mpr (Or.inr (mem_insert.mpr (Or.inr hq)))

end LO.FirstOrder.SetTheory
