module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruthRelativized
public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignment

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
namespace RankTaggedBinder
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "PIn" => fun Γ p : V ↦ InternalSetTaitProvable (internalSetZFAxioms : V) (insert p Γ)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "S" => internalSetSyntacticShift
local notation "z" => internalSetFvar (0 : V)

private theorem shiftGuarded {Γ p g : V} (h : PIn Γ p) (hg : IsInternalSetOpenFormula g) :
    PIn (insert g (internalSetShiftSequent Γ)) (S p) := by
  have hΓ := h.sequent.subset (show Γ ⊆ insert p Γ by intro x hx; simp [hx])
  have hh := h.shift
  rw [internalSetShiftSequent_insert] at hh
  exact hh.weaken ((hΓ.shift.insert hg).insert ((h.sequent.2 p (by simp)).syntacticShift)) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · simp [hx])

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_typed : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

theorem graphAt_open (b : Fin 7 → V) (hv : Term (b 2)) : IsInternalSetOpenFormula (graphAt b) := by
  have h : ∀ i : Fin 3, Term ((![z,sf z,sf (sf (b 2))] : Fin 3 → V) i) := by
    simp only [Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
    exact ⟨fresh_typed,fresh_typed.termFreeShift,hv.termFreeShift.termFreeShift⟩
  exact (isInternalSetFormula_quoteSetSemisentence (ω : V) internalSetIntrinsicPrepend.dfn).subst zero_mem_ω
    (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (h i))) internalSetFreeIdentityMap_mem_function

theorem outerContext_sequent {Γ : V} (hΓ : IsInternalSetSequent Γ) : IsInternalSetSequent (outerContext Γ) :=
  hΓ.shift.insert ((isInternalSetFormula_quoteSetSemisentence (ω : V) isConstructibleFormula).syntacticFree.neg)

theorem innerContext_sequent {Γ : V} (b : Fin 7 → V) (hΓ : IsInternalSetSequent Γ) (hv : Term (b 2)) :
    IsInternalSetSequent (innerContext Γ b) :=
  (outerContext_sequent hΓ).shift.insert (graphAt_open b hv).neg

theorem graphAt_proof {Γ : V} (b : Fin 7 → V) (hΓ : IsInternalSetSequent Γ) (hv : Term (b 2)) :
    PIn (innerContext Γ b) (graphAt b) :=
  internalSetTaitProvable_closed (p := graphAt b) ((innerContext_sequent b hΓ hv).insert (graphAt_open b hv)) (by simp)
    (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))

theorem inner_shift {Γ p : V} (b : Fin 7 → V) (hv : Term (b 2)) (h : PIn Γ p) :
    PIn (innerContext Γ b) (S (S p)) :=
  shiftGuarded (shiftGuarded h ((isInternalSetFormula_quoteSetSemisentence (ω : V) isConstructibleFormula).syntacticFree.neg))
    (graphAt_open b hv).neg

theorem childName_shift {Γ p : V} (c : V) (b : Fin 7 → V) (hv : Term (b 2)) (h : PIn Γ p) :
    PIn (innerContext (rowHFGuard c Γ) b) (S (S (S p))) := by
  apply inner_shift b hv
  exact shiftGuarded h (((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst fresh_typed).neg

theorem inner_hfName {Γ x c : V} (b : Fin 7 → V) (hv : Term (b 2)) (hx : Term x) (h : RowHFNameIn Γ x c) :
    RowHFNameIn (innerContext Γ b) (sf (sf x)) c := by
  have hh := inner_shift b hv h
  rwa [internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) hx,
    internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) hx.termFreeShift] at hh

theorem childName_realized {Γ m d v : V} (c : V) (b : Fin 7 → V) (hv : Term (b 2)) (h : InternalSetRealizedAssignment Γ m d v) :
    InternalSetRealizedAssignment (innerContext (rowHFGuard c Γ) b) m (sm (sm (sm d))) (sf (sf (sf v))) := by
  let H := h.shift.weaken (rowHFGuard_sequent c h.1) (by intro x hx; exact mem_insert.mpr (.inr hx))
  let K := H.shift.weaken (outerContext_sequent H.1) (by intro x hx; exact mem_insert.mpr (.inr hx))
  exact K.shift.weaken (innerContext_sequent b H.1 hv) (by intro x hx; exact mem_insert.mpr (.inr hx))

/-- Free assignments need no natural-number domain. Only individual
readbacks in D are transported through the three native name shifts. -/
theorem childName_free_entry {Γ D f ε : V} (c : V) (b : Fin 7 → V) (hv : Term (b 2))
    (hε : Term ε) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) {i : V} (hi : i ∈ D)
    (h : PIn Γ (RealizedAssignment.entry i (f ‘ i) ε)) :
    PIn (innerContext (rowHFGuard c Γ) b) (RealizedAssignment.entry i ((sm (sm (sm f))) ‘ i) (sf (sf (sf ε)))) := by
  have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hh := childName_shift c b hv h
  rw [RealizedAssignment.shift_entry i ht hε,RealizedAssignment.shift_entry i ht.termFreeShift hε.termFreeShift,
    RealizedAssignment.shift_entry i ht.termFreeShift.termFreeShift hε.termFreeShift.termFreeShift] at hh
  rwa [internalSetFreeShiftTuple_value (internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hf)) hi,
    internalSetFreeShiftTuple_value (internalSetFreeShiftTuple_mem_function hf) hi,internalSetFreeShiftTuple_value hf hi]

theorem nativeRuleInstance_tuple_shift {m : ℕ} (φ : Semisentence ℒₛₑₜ m) (b : Fin m → V) (hb : ∀ i, Term (b i)) :
    S (nativeRuleInstance (quoteNativeTuple b) φ) = nativeRuleInstance (quoteNativeTuple (fun i ↦ sf (b i))) φ := by
  unfold nativeRuleInstance
  rw [quoteNativeTuple_eq_quoteInternalAssignment b (fun i ↦ mem_internalSetTerms.mpr (hb i)),
    quoteNativeTuple_eq_quoteInternalAssignment _ (fun i ↦ mem_internalSetTerms.mpr (hb i).termFreeShift)]
  exact internalSetSyntacticShift_subst_quote b (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) hb

theorem childName_unary {Γ v : V} (c : V) (b : Fin 7 → V) (hv : Term (b 2)) (ht : Term v) (φ : Semisentence ℒₛₑₜ 1)
    (h : PIn Γ (nativeRuleInstance (quoteNativeTuple ![v]) φ)) :
    PIn (innerContext (rowHFGuard c Γ) b) (nativeRuleInstance (quoteNativeTuple ![sf (sf (sf v))]) φ) := by
  have same (x : V) (hx : Term x) : S (nativeRuleInstance (quoteNativeTuple ![x]) φ) =
      nativeRuleInstance (quoteNativeTuple ![sf x]) φ := by
    rw [nativeRuleInstance_tuple_shift φ ![x] (fun i ↦ by simpa only [Fin.eq_zero i,Matrix.cons_val_zero] using hx)]
    exact congrArg (fun y ↦ nativeRuleInstance (quoteNativeTuple y) φ) Matrix.fun_eq_vec_one
  have hh := childName_shift c b hv h
  rwa [same v ht,same (sf v) ht.termFreeShift,same (sf (sf v)) ht.termFreeShift.termFreeShift] at hh

end RankTaggedBinder
end LO.FirstOrder.SetTheory
