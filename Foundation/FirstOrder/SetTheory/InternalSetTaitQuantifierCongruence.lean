module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticComposition
public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Universal proof transport in an arbitrary native side context. The
case proof uses the checker's shifted eigenvariable context, so old free
names need not be absent or standard. -/
theorem InternalSetTaitProvable.all_congr_context {T Γ p q : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p))
        (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll p)) (insert (internalSetAll q) Γ)) := by
  have hAllP : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hp⟩
  have hAllQ : IsInternalSetOpenFormula (internalSetAll q) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hq⟩
  let Δ : V := insert (internalSetNeg (internalSetAll p)) (insert (internalSetAll q) Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hAllQ).insert hAllP.neg
  let pShift : V := internalSetSubstAt (ω : V) (0 : V) ∅ internalSetFreeShiftMap (1 : V) p
  have hShiftAll : internalSetSyntacticShift (internalSetAll p) = internalSetAll pShift := by
    unfold internalSetSyntacticShift internalSetSubst
    rw [internalSetSubstAt_all zero_mem_ω]
    rfl
  have hPShift : IsInternalSetFormula (ω : V) (1 : V) pShift := by
    have hh := hAllP.syntacticShift
    rw [hShiftAll] at hh
    simpa only [num_succ_def,cast_zero_def] using (isInternalSetFormula_all_iff.mp hh).2
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hInst : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll pShift)) ({internalSetSyntacticFree p} : V)) := by
    have hh := internalSetTaitProvable_all_instance (T := T) hPShift ht
    simpa only [pShift,internalSetSyntacticSubst_shiftBody_eq_free hp] using hh
  have hNegShift : internalSetNeg (internalSetAll pShift) ∈ internalSetShiftSequent Δ := by
    apply mem_internalSetShiftSequent.mpr
    refine ⟨internalSetNeg (internalSetAll p),by simp [Δ],?_⟩
    rw [internalSetSyntacticShift_neg hAllP,hShiftAll]
  let Θ : V := insert (internalSetSyntacticFree q) (internalSetShiftSequent Δ)
  have hΘ : IsInternalSetSequent Θ := hΔ.shift.insert hq.syntacticFree
  have hPos : InternalSetTaitProvable T (insert (internalSetSyntacticFree p) Θ) :=
    hInst.weaken (hΘ.insert hp.syntacticFree) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hNegShift)))
      · exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hr)))
  have hΓΔ : Γ ⊆ Δ := by
    intro r hr
    exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hr)))
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticFree p)) Θ) :=
    h.weaken (hΘ.insert hp.syntacticFree.neg) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp
      · rcases mem_insert.mp hr with rfl | hr
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl)))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (internalSetShiftSequent_mono hΓΔ r hr)))))
  have hCase : InternalSetTaitProvable T Θ := hPos.cut hNeg hΘ hp.syntacticFree
  exact hCase.all_rule hΔ (by simp [Δ])

/-- Existential proof transport in the same arbitrary native context,
derived by NNF duality from universal transport. -/
theorem InternalSetTaitProvable.exs_congr_context {T Γ p q : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p))
        (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetExs p)) (insert (internalSetExs q) Γ)) := by
  have hDual : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree (internalSetNeg q)))
        (insert (internalSetSyntacticFree (internalSetNeg p)) (internalSetShiftSequent Γ))) := by
    rw [internalSetSyntacticFree_neg hq,internalSetNeg_neg hq.syntacticFree,
      internalSetSyntacticFree_neg hp]
    have hSwap : insert (internalSetSyntacticFree q)
        (insert (internalSetNeg (internalSetSyntacticFree p)) (internalSetShiftSequent Γ)) =
        insert (internalSetNeg (internalSetSyntacticFree p))
          (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)) := by
      ext r
      simp [or_left_comm]
    rw [hSwap]
    exact h
  have hAll := hDual.all_congr_context hq.neg hp.neg hΓ
  have hEq : insert (internalSetNeg (internalSetAll (internalSetNeg q)))
        (insert (internalSetAll (internalSetNeg p)) Γ) =
      insert (internalSetNeg (internalSetExs p)) (insert (internalSetExs q) Γ) := by
    rw [internalSetNeg_all,internalSetNeg_neg hq,internalSetNeg_exs]
    ext r
    simp [or_left_comm]
  rw [hEq] at hAll
  exact hAll

end LO.FirstOrder.SetTheory
