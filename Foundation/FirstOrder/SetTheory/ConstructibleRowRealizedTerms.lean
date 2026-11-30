module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruthFresh
public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignment

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "s" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem freshTerm : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

/-- Specializing a closed fixed matrix can use an empty free environment:
the identity environment of nativeRuleAt supplies no additional readings. -/
theorem nativeRuleAt_eq_predicateCall {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (b : Fin n → V) (hb : ∀ i, Term (b i)) :
    nativeRuleAt b φ = internalSetPredicateCall ω 0 (quoteSetSemisentence φ) b := by
  have ht i := mem_internalSetTerms.mpr (hb i)
  exact internalSetSubst_eq_of_agree (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    zero_mem_ω zero_mem_ω (quoteInternalAssignment_valid b ht).2 (quoteInternalAssignment_valid b ht).2
    internalSetFreeIdentityMap_mem_function (IsInternalAssignment.empty _).2 (empty_subset _) (subset_refl _)
    (fun _ _ ↦ rfl) (fun _ h ↦ (not_mem_empty h).elim)

theorem nativeRuleAt_shift {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (b : Fin n → V) (hb : ∀ i, Term (b i)) :
    internalSetSyntacticShift (nativeRuleAt b φ) = nativeRuleAt (fun i ↦ s (b i)) φ := by
  rw [nativeRuleAt_eq_predicateCall φ b hb,nativeRuleAt_eq_predicateCall φ _ (fun i ↦ (hb i).termFreeShift)]
  exact internalSetSyntacticShift_predicateCall b (isInternalSetFormula_quoteSetSemisentence ∅ φ) hb

/-- A positive derivation, as well as a signed comparison, can use a
temporary HF name and then discharge it without changing its side context. -/
theorem rowHFGuard_eliminate {Γ P : V} (c : V) (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula P)
    (h : Proves (insert (internalSetSyntacticShift P) (rowHFGuard c Γ))) :
    Proves (insert P Γ) := by
  apply (internalSetZFProvable_hfName_exists c).exists_name_elim_context (internalSetHFName_formula c) (hΓ.insert hp)
  rw [internalSetShiftSequent_insert]
  convert h using 1
  ext u
  simp [rowHFGuard,internalSetFreshGuard,or_left_comm]

theorem RealizedAssignment.entry_shiftGuard {Γ i x v : V} (hx : Term x) (hv : Term v)
    (h : Proves (insert (RealizedAssignment.entry i x v) Γ)) (c : V) :
    Proves (insert (RealizedAssignment.entry i (s x) (s v)) (rowHFGuard c Γ)) := by
  have hΓ := h.sequent.subset (show Γ ⊆ insert _ Γ by intro t ht; simp [ht])
  have hh := h.shift
  rw [internalSetShiftSequent_insert,RealizedAssignment.shift_entry i hx hv] at hh
  apply hh.weaken ((rowHFGuard_sequent c hΓ).insert (hh.sequent.2 _ (mem_insert.mpr (.inl rfl))))
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · simp
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr ht)))

namespace NamedTermKind
def environment (k : NamedTermKind) (ε v : V) : V := match k with
  | .bound => v
  | .free => ε

/-- Read a free or bound variable from a realized slot in the native
proof context. The index can be an arbitrary internal natural, not just
a standard numeral. Its name is introduced and discharged within the proof. -/
theorem read_of_entry (k : NamedTermKind) {Γ i x ε v t ct : V}
    (hi : i ∈ (ω : V)) (hc : internalSetHFDecode ct = k.code i)
    (hx : Term x) (hε : Term ε) (hv : Term v) (ht : Term t)
    (hn : RowHFNameIn Γ t ct)
    (hRead : Proves (insert (RealizedAssignment.entry i x (k.environment ε v)) Γ)) :
    Proves (insert (nativeRuleAt ![x,ε,v,t] internalSetTermValue.dfn) Γ) := by
  obtain ⟨ci,_,hci⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hi)
  have hΓ := hn.sequent.subset (show Γ ⊆ insert _ Γ by intro u hu; simp [hu])
  let b : Fin 4 → V := ![x,ε,v,t]
  have hb : ∀ j, Term (b j) := by
    simpa only [b,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
      using And.intro hx (And.intro hε (And.intro hv ht))
  have hp : IsInternalSetOpenFormula (nativeRuleAt b internalSetTermValue.dfn) := by
    rw [nativeRuleAt_eq_predicateCall _ b hb]
    exact (isInternalSetFormula_quoteSetSemisentence ∅ _).predicateCall zero_mem_ω hb
  apply rowHFGuard_eliminate ci hΓ hp
  rw [nativeRuleAt_shift _ b hb]
  let w : Fin 5 → V := ![s x,s ε,s v,s t,z]
  have hw : ∀ j, Term (w j) := by
    simp only [w,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
    exact ⟨hx.termFreeShift,hε.termFreeShift,hv.termFreeShift,ht.termFreeShift,freshTerm⟩
  have hv' : Term (k.environment ε v) := by cases k <;> assumption
  have he := RealizedAssignment.entry_shiftGuard hx hv' hRead ci
  have hi' := rowHFGuard_name ci hΓ
  have hL := RealizedAssignment.lookup_hf hi hci hx.termFreeShift hv'.termFreeShift freshTerm he hi'
  have L : w ∘ k.lookup = ![s x,s (k.environment ε v),z] := by cases k <;> exact Matrix.fun_eq_vec_three
  have H := k.replay_of_names w hw (rowHFGuard_sequent ci hΓ) (hc.trans (congrArg k.code hci).symm)
    (hn.shiftGuard ht ci) hi' (by rw [L]; exact hL)
  have E : (fun j ↦ s (b j)) = w ∘ termValue := by
    calc
      _ = ![s x,s ε,s v,s t] := Matrix.fun_eq_vec_four
      _ = _ := (show w ∘ termValue = ![s x,s ε,s v,s t] from Matrix.fun_eq_vec_four).symm
  rwa [E]

end NamedTermKind
end LO.FirstOrder.SetTheory
