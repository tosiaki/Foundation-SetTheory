module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteFreeActions
public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Crossing any native number of binders leaves the identity free action unchanged. -/
theorem internalSetSubstFreeAt_identity {m b j : V} (hm : m ∈ (ω : V)) (hj : j ∈ (ω : V)) :
    internalSetSubstFreeAt (ω : V) m b internalSetFreeIdentityMap j = internalSetFreeIdentityMap := by
  apply naturalNumber_induction (P := fun k ↦
    internalSetSubstFreeAt (ω : V) m b internalSetFreeIdentityMap k = internalSetFreeIdentityMap)
    (Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
        (.const (ω : V)) (.const m) (.const b) (.const internalSetFreeIdentityMap) (.projection 0))
      (.const internalSetFreeIdentityMap)) ?_ ?_ j hj
  · exact internalSetSubstFreeAt_zero _ _ _ _
  · intro k hk ih
    rw [internalSetSubstFreeAt_succ _ _ _ _ hk, ih]
    have hc := internalSetSubstContextAt_mem_omega (Y := (ω : V)) (b := b)
      (f := internalSetFreeIdentityMap) hm hk
    have hf := internalSetFreeIdentityMap_mem_function_context hc
    apply nativeFunction_eq_of_values (internalSetShiftMap_mem_function hf)
      (internalSetFreeIdentityMap_mem_function_context (ω_succ_closed hc))
    intro i hi
    rw [internalSetShiftMap_value hf hi,internalSetFreeIdentityMap_value hi,internalSetTermShift_fvar]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_reflect_support {n t b f D l : V}
    (ht : IsInternalSetTerm (ω : V) n t) (hf : f = internalSetFreeIdentityMap)
    (h : IsInternalSetTerm D l (internalSetTermSubst b f t)) : IsInternalSetTerm D n t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact isInternalSetTerm_bvar_iff.mpr ⟨ht.1,hi⟩
  · rw [internalSetTermSubst_fvar,hf,internalSetFreeIdentityMap_value hi] at h
    exact isInternalSetTerm_fvar_iff.mpr ⟨ht.1,(isInternalSetTerm_fvar_iff.mp h).2⟩

/-- A substitution that fixes free names cannot erase any of the source's
free support, regardless of what it substitutes for bound names. -/
theorem IsInternalSetFormula.reflect_freeSupport_boundSubst {n p m b D l : V}
    (hp : IsInternalSetFormula (ω : V) n p) (hm : m ∈ (ω : V))
    (h : IsInternalSetFormula D l (internalSetSubst (ω : V) m b internalSetFreeIdentityMap p)) :
    IsInternalSetFormula D n p := by
  have H := IsInternalSetFormula.induction (X := (ω : V))
    (fun n p ↦ ∀ j ∈ (ω : V), ∀ l,
      IsInternalSetFormula D l (internalSetSubstAt (ω : V) m b internalSetFreeIdentityMap j p) →
      IsInternalSetFormula D n p) (by definability)
    (hRel := ?_) (hNRel := ?_) (hVerum := ?_) (hFalsum := ?_)
    (hAnd := ?_) (hOr := ?_) (hAll := ?_) (hExs := ?_) hp
  · exact H 0 zero_mem_ω l h
  · intro n r t u hn hr ht hu j hj l h
    rw [internalSetSubstAt_rel hj,isInternalSetFormula_rel_iff] at h
    exact isInternalSetFormula_rel_iff.mpr ⟨hn,hr,
      term_reflect_support ht (internalSetSubstFreeAt_identity hm hj) h.2.2.1,
      term_reflect_support hu (internalSetSubstFreeAt_identity hm hj) h.2.2.2⟩
  · intro n r t u hn hr ht hu j hj l h
    rw [internalSetSubstAt_nrel hj,isInternalSetFormula_nrel_iff] at h
    exact isInternalSetFormula_nrel_iff.mpr ⟨hn,hr,
      term_reflect_support ht (internalSetSubstFreeAt_identity hm hj) h.2.2.1,
      term_reflect_support hu (internalSetSubstFreeAt_identity hm hj) h.2.2.2⟩
  · intro n hn _ _ _ _; exact isInternalSetFormula_verum_iff.mpr hn
  · intro n hn _ _ _ _; exact isInternalSetFormula_falsum_iff.mpr hn
  · intro n p q _ _ ihp ihq j hj l h
    rw [internalSetSubstAt_and hj,isInternalSetFormula_and_iff] at h
    exact isInternalSetFormula_and_iff.mpr ⟨ihp j hj l h.1,ihq j hj l h.2⟩
  · intro n p q _ _ ihp ihq j hj l h
    rw [internalSetSubstAt_or hj,isInternalSetFormula_or_iff] at h
    exact isInternalSetFormula_or_iff.mpr ⟨ihp j hj l h.1,ihq j hj l h.2⟩
  · intro n p hn _ ih j hj l h
    rw [internalSetSubstAt_all hj,isInternalSetFormula_all_iff] at h
    exact isInternalSetFormula_all_iff.mpr ⟨hn,ih (succ j) (ω_succ_closed hj) (succ l) h.2⟩
  · intro n p hn _ ih j hj l h
    rw [internalSetSubstAt_exs hj,isInternalSetFormula_exs_iff] at h
    exact isInternalSetFormula_exs_iff.mpr ⟨hn,ih (succ j) (ω_succ_closed hj) (succ l) h.2⟩

namespace InternalSetFormulaTemplate

/-- Does this pattern actually use the supplied predicate? -/
def usesParameter {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m → Bool
  | _, .rel .. => false
  | _, .hole .. => true
  | _, .neg a | _, .all a | _, .exs a => usesParameter a
  | _, .and a b | _, .or a b => usesParameter a || usesParameter b

/-- Any occurrence of a hole, including a negated occurrence or one under
binders, witnesses all the free support of its native parameter. -/
theorem parameter_freeSupport {n m : ℕ} (t : InternalSetFormulaTemplate n m) {p D : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) (occurs : t.usesParameter = true)
    (h : IsInternalSetFormula D (m : V) (t.nativeValue p)) : IsInternalSetFormula D (n : V) p := by
  induction t with
  | rel r i j => cases occurs
  | @hole m σ => exact hp.reflect_freeSupport_boundSubst (ofNat_mem_ω m) h
  | neg a ih =>
    have hneg := h.neg
    change IsInternalSetFormula _ _ (internalSetNeg (internalSetNeg (a.nativeValue p))) at hneg
    rw [internalSetNeg_neg (a.formula hp)] at hneg
    exact ih occurs hneg
  | and a b iha ihb =>
    obtain ha | hb := Bool.or_eq_true_iff.mp occurs
    · exact iha ha (isInternalSetFormula_and_iff.mp h).1
    · exact ihb hb (isInternalSetFormula_and_iff.mp h).2
  | or a b iha ihb =>
    obtain ha | hb := Bool.or_eq_true_iff.mp occurs
    · exact iha ha (isInternalSetFormula_or_iff.mp h).1
    · exact ihb hb (isInternalSetFormula_or_iff.mp h).2
  | all a ih =>
    exact ih occurs (by simpa only [num_succ_def] using (isInternalSetFormula_all_iff.mp h).2)
  | exs a ih =>
    exact ih occurs (by simpa only [num_succ_def] using (isInternalSetFormula_exs_iff.mp h).2)

end InternalSetFormulaTemplate

theorem IsInternalSetLeastFreeBound.separation_parameter {p k : V}
    (hk : IsInternalSetLeastFreeBound 0 (internalSetSeparationMatrix p) k)
    (hp : IsInternalSetFormula (ω : V) 1 p) : IsInternalSetFormula k 1 p :=
  separationTemplate.parameter_freeSupport hp (by decide) hk.2.1

theorem IsInternalSetLeastFreeBound.replacement_parameter {p k : V}
    (hk : IsInternalSetLeastFreeBound 0 (internalSetReplacementMatrix p) k)
    (hp : IsInternalSetFormula (ω : V) 2 p) : IsInternalSetFormula k 2 p :=
  replacementTemplate.parameter_freeSupport hp (by decide) hk.2.1

/-- The source support, not the full ambient ω, is enough for the identity
free-name action, even when the bound tuple is an arbitrary substitution. -/
theorem internalSetSubst_finiteFreeIdentity_eq {K n p m b : V}
    (hp : IsInternalSetFormula K n p) (hK : K ⊆ (ω : V))
    (hm : m ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) m ^ n) :
    internalSetSubst (ω : V) m b (internalSetFiniteFreeIdentityMap K) p =
    internalSetSubst (ω : V) m b internalSetFreeIdentityMap p := by
  apply internalSetSubst_eq_of_agree hp hm hm hb hb
    (internalSetFiniteFreeIdentityMap_mem_function hm hK)
    (internalSetFreeIdentityMap_mem_function_context hm) (subset_refl _) hK (fun _ _ ↦ rfl)
  intro i hi
  rw [internalSetFiniteFreeIdentityMap_value hi,internalSetFreeIdentityMap_value (hK _ hi)]

end LO.FirstOrder.SetTheory
