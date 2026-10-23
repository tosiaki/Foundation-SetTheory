module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierClosure
public import Foundation.FirstOrder.SetTheory.InternalSetTaitPropositionalClosure
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIdentity
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Opening a closed unary native body agrees with substitution of free
name zero. Agreement is needed only on its empty free-variable support. -/
theorem internalSetSyntacticFree_eq_subst_of_closed {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    internalSetSyntacticFree p = internalSetSyntacticSubst (internalSetFvar (0 : V)) p := by
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetBoundSingletonMap_mem_function ht) (internalSetBoundSingletonMap_mem_function ht)
    internalSetFreeShiftMap_mem_function internalSetFreeIdentityMap_mem_function
    (empty_subset _) (empty_subset _)
  · intro i _hi
    rfl
  · intro x hx
    exact (not_mem_empty hx).elim

/-- Every set of closed native sentences is fixed by free-name shifting;
finiteness is unnecessary for this set-theoretic identity. -/
theorem internalSetShiftSequent_eq_self_of_sentences {Γ : V}
    (hΓ : ∀ p ∈ Γ, IsInternalSetSentence p) : internalSetShiftSequent Γ = Γ := by
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := mem_internalSetShiftSequent.mp hq
    simpa only [internalSetSyntacticShift_eq_self_of_sentence (hΓ p hp)] using hp
  · intro hq
    exact mem_internalSetShiftSequent.mpr
      ⟨q,hq,(internalSetSyntacticShift_eq_self_of_sentence (hΓ q hq)).symm⟩

/-- Universal monotonicity for arbitrary closed unary native bodies.
The case proof is transported by actual instantiation, cut and the
checker's eigenvariable rule, not by semantic equivalence. -/
theorem InternalSetTaitProvable.all_congr_closed {T p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p)) ({internalSetSyntacticFree q} : V))) :
    InternalSetTaitProvable T ({internalSetImp (internalSetAll p) (internalSetAll q)} : V) := by
  have hP : IsInternalSetFormula (ω : V) (1 : V) p := hp.mono_free (empty_subset _)
  have hQ : IsInternalSetFormula (ω : V) (1 : V) q := hq.mono_free (empty_subset _)
  have hAllP : IsInternalSetSentence (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hp⟩
  have hAllQ : IsInternalSetSentence (internalSetAll q) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hq⟩
  have hOpenP : IsInternalSetOpenFormula (internalSetAll p) := hAllP.mono_free (empty_subset _)
  have hOpenQ : IsInternalSetOpenFormula (internalSetAll q) := hAllQ.mono_free (empty_subset _)
  let Γ : V := insert (internalSetNeg (internalSetAll p)) ({internalSetAll q} : V)
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hOpenQ).insert hOpenP.neg
  have hShift : internalSetShiftSequent Γ = Γ := by
    apply internalSetShiftSequent_eq_self_of_sentences
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hAllP.neg
    · exact (mem_singleton_iff.mp hr) ▸ hAllQ
  let Δ : V := insert (internalSetSyntacticFree q) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hQ.syntacticFree
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hInst : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll p)) ({internalSetSyntacticFree p} : V)) := by
    rw [internalSetSyntacticFree_eq_subst_of_closed hp]
    exact internalSetTaitProvable_all_instance hP ht
  have hPos : InternalSetTaitProvable T (insert (internalSetSyntacticFree p) Δ) :=
    hInst.weaken (hΔ.insert hP.syntacticFree) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp [Δ,Γ]
      · have hrp := mem_singleton_iff.mp hr
        subst r
        simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticFree p)) Δ) :=
    h.weaken (hΔ.insert hP.syntacticFree.neg) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (mem_singleton_iff.mp hr)))))
  have hCase : InternalSetTaitProvable T Δ := hPos.cut hNeg hΔ hP.syntacticFree
  have hPrem : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)) := by
    simpa only [hShift] using hCase
  exact (hPrem.all_rule hΓ (by simp [Γ])).imp_intro hOpenP

/-- Existential monotonicity follows from the universal construction by
native NNF duality, preserving the exact arbitrary native body codes. -/
theorem InternalSetTaitProvable.exs_congr_closed {T p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p)) ({internalSetSyntacticFree q} : V))) :
    InternalSetTaitProvable T ({internalSetImp (internalSetExs p) (internalSetExs q)} : V) := by
  have hP : IsInternalSetFormula (ω : V) (1 : V) p := hp.mono_free (empty_subset _)
  have hQ : IsInternalSetFormula (ω : V) (1 : V) q := hq.mono_free (empty_subset _)
  have hDual : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree (internalSetNeg q)))
        ({internalSetSyntacticFree (internalSetNeg p)} : V)) := by
    rw [internalSetSyntacticFree_neg hq,internalSetNeg_neg hQ.syntacticFree,
      internalSetSyntacticFree_neg hp]
    have hSwap : insert (internalSetSyntacticFree q) ({internalSetNeg (internalSetSyntacticFree p)} : V) =
        insert (internalSetNeg (internalSetSyntacticFree p)) ({internalSetSyntacticFree q} : V) := by
      ext r
      simp [or_comm]
    rw [hSwap]
    exact h
  have hAll := hDual.all_congr_closed hq.neg hp.neg
  have hExP : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hP⟩
  have hExQ : IsInternalSetOpenFormula (internalSetExs q) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hQ⟩
  have hA : IsInternalSetOpenFormula (internalSetAll (internalSetNeg q)) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hQ.neg⟩
  let Γ : V := insert (internalSetNeg (internalSetExs p)) ({internalSetExs q} : V)
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hExQ).insert hExP.neg
  have hAllOpen := isInternalSetSequent_singleton_iff.mp hAll.sequent
  have hEq : internalSetNeg
      (internalSetImp (internalSetAll (internalSetNeg q)) (internalSetAll (internalSetNeg p))) =
      internalSetAnd (internalSetAll (internalSetNeg q)) (internalSetExs p) := by
    rw [internalSetNeg_imp hA,internalSetNeg_all,internalSetNeg_neg hp]
  have hLeft : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetImp (internalSetAll (internalSetNeg q)) (internalSetAll (internalSetNeg p)))) Γ) := by
    rw [hEq]
    have hIdQ : InternalSetTaitProvable T (insert (internalSetAll (internalSetNeg q)) Γ) :=
      internalSetTaitProvable_closed (p := internalSetExs q) (hΓ.insert hA) (by simp [Γ]) (by simp)
    have hIdP : InternalSetTaitProvable T (insert (internalSetExs p) Γ) :=
      internalSetTaitProvable_closed (p := internalSetExs p) (hΓ.insert hExP) (by simp) (by simp [Γ])
    exact hIdQ.and_intro_context hIdP
  have hRight := hAll.weaken (hΓ.insert hAllOpen) (by simp)
  exact (hRight.cut hLeft hΓ hAllOpen).imp_intro hExP

end LO.FirstOrder.SetTheory
