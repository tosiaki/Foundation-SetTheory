module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaRelativization
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionNegation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIdentity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A well-typed bound-variable map can have a domain larger than the
context read by a closed formula. Only the indicated initial segment of its
domain is required to act as the identity. -/
private def fixesPrefix (Y M B n : V) : Prop :=
  M ∈ (ω : V) ∧ ∃ d ∈ (ω : V), B ∈ internalSetTerms Y M ^ d ∧
    n ⊆ d ∧ ∀ i ∈ n, B ‘ i = internalSetBvar i

private instance fixesPrefix.definable : ℒₛₑₜ-relation₄[V] fixesPrefix := by
  unfold fixesPrefix
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fixesPrefix.empty {Y M B n : V} (h : fixesPrefix Y M B n) :
    fixesPrefix Y M B (0 : V) := by
  obtain ⟨hm,d,hd,hb,_,_⟩ := h
  exact ⟨hm,d,hd,hb,empty_subset _,fun _ hi ↦ (not_mem_empty hi).elim⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fixesPrefix.q {Y M B n : V} (h : fixesPrefix Y M B n)
    (hn : n ∈ (ω : V)) : fixesPrefix Y (succ M) (internalSetBoundLift Y M B) (succ n) := by
  obtain ⟨hm,d,hd,hb,hle,hval⟩ := h
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat hd
  refine ⟨ω_succ_closed hm,succ d,ω_succ_closed hd,internalSetBoundLift_mem_function hd hm hb,?_,?_⟩
  · rcases IsOrdinal.subset_iff.mp hle with rfl | hlt
    · exact subset_refl _
    · exact subset_trans (IsOrdinal.succ_subset_of_mem hlt) (fun _ hi ↦ mem_succ_iff.mpr (Or.inr hi))
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · exact internalSetBoundLift_zero hd hm hb
    · rw [internalSetBoundLift_succ hd hm hb (hle _ hj), hval j hj, internalSetTermShift_bvar]

private def fixesAt (Y m b f k n : V) : Prop :=
  fixesPrefix Y (internalSetSubstContextAt Y m b f k) (internalSetSubstBoundAt Y m b f k) n

private instance fixesAt.definable (Y m b f : V) : ℒₛₑₜ-relation[V] (fixesAt Y m b f) := by
  unfold fixesAt
  apply Language.DefinableRel₄.comp (P := fixesPrefix) (.const Y) _ _ (.projection 1)
  · exact Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
      (.const Y) (.const m) (.const b) (.const f) (.projection 0)
  · exact Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
      (.const Y) (.const m) (.const b) (.const f) (.projection 0)

private theorem fixesAt.q {Y m b f k n : V} (h : fixesAt Y m b f k n)
    (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) : fixesAt Y m b f (succ k) (succ n) := by
  unfold fixesAt
  rw [internalSetSubstContextAt_succ Y m b f hk, internalSetSubstBoundAt_succ Y m b f hk]
  exact fixesPrefix.q h hn

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fixesAt.term {Y m b f k n t : V} (h : fixesAt Y m b f k n)
    (ht : IsInternalSetTerm (∅ : V) n t) :
    internalSetTermSubst (internalSetSubstBoundAt Y m b f k) (internalSetSubstFreeAt Y m b f k) t = t := by
  obtain ⟨_,_,_,_,_,hval⟩ := h
  exact internalSetTermSubst_eq_self ht hval (fun _ hi ↦ (not_mem_empty hi).elim)

private theorem substAt_eq_of_fixesPrefix {Y m b f k n p : V}
    (hp : IsInternalSetFormula (∅ : V) n p) (hk : k ∈ (ω : V)) (h : fixesAt Y m b f k n) :
    internalSetSubstAt Y m b f k p = p := by
  suffices ∀ k ∈ (ω : V), fixesAt Y m b f k n → internalSetSubstAt Y m b f k p = p from this k hk h
  refine hp.induction (fun n p ↦ ∀ k ∈ (ω : V), fixesAt Y m b f k n → internalSetSubstAt Y m b f k p = p)
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ ht hu k hk h
    rw [internalSetSubstAt_rel hk, h.term ht, h.term hu]
  · intro _ _ _ _ _ _ ht hu k hk h
    rw [internalSetSubstAt_nrel hk, h.term ht, h.term hu]
  · intro _ _ _ hk _; exact internalSetSubstAt_verum hk
  · intro _ _ _ hk _; exact internalSetSubstAt_falsum hk
  · intro _ _ _ _ _ ih jh k hk h; rw [internalSetSubstAt_and hk, ih k hk h, jh k hk h]
  · intro _ _ _ _ _ ih jh k hk h; rw [internalSetSubstAt_or hk, ih k hk h, jh k hk h]
  · intro _ _ hn _ ih k hk h; rw [internalSetSubstAt_all hk, ih _ (ω_succ_closed hk) (h.q hk hn)]
  · intro _ _ hn _ ih k hk h; rw [internalSetSubstAt_exs hk, ih _ (ω_succ_closed hk) (h.q hk hn)]

private theorem substAt_relativize {X Y m b f k n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hk : k ∈ (ω : V)) (h : fixesAt Y m b f k 0) :
    internalSetSubstAt Y m b f k (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSubstAt Y m b f k p) := by
  suffices ∀ k ∈ (ω : V), fixesAt Y m b f k 0 →
      internalSetSubstAt Y m b f k (internalSetRelativize G p) =
        internalSetRelativize G (internalSetSubstAt Y m b f k p) from this k hk h
  refine hp.induction (fun _ p ↦ ∀ k ∈ (ω : V), fixesAt Y m b f k 0 →
      internalSetSubstAt Y m b f k (internalSetRelativize G p) =
        internalSetRelativize G (internalSetSubstAt Y m b f k p))
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ hk _; simp only [internalSetSubstAt_rel hk, internalSetRelativize_rel]
  · intro _ _ _ _ _ _ _ _ _ hk _; simp only [internalSetSubstAt_nrel hk, internalSetRelativize_nrel]
  · intro _ _ _ hk _; simp only [internalSetRelativize_verum, internalSetSubstAt_verum hk]
  · intro _ _ _ hk _; simp only [internalSetRelativize_falsum, internalSetSubstAt_falsum hk]
  · intro _ _ _ _ _ ih jh k hk h
    simp only [internalSetRelativize_and, internalSetSubstAt_and hk, ih k hk h, jh k hk h]
  · intro _ _ _ _ _ ih jh k hk h
    simp only [internalSetRelativize_or, internalSetSubstAt_or hk, ih k hk h, jh k hk h]
  · intro _ _ _ _ ih k hk h
    have h' : fixesAt Y m b f (succ k) (1 : V) := h.q hk zero_mem_ω
    simp only [internalSetRelativize_all, internalSetSubstAt_all hk, internalSetSubstAt_or (ω_succ_closed hk),
      substAt_eq_of_fixesPrefix hG.neg (ω_succ_closed hk) h', ih _ (ω_succ_closed hk) (fixesPrefix.empty h')]
  · intro _ _ _ _ ih k hk h
    have h' : fixesAt Y m b f (succ k) (1 : V) := h.q hk zero_mem_ω
    simp only [internalSetRelativize_exs, internalSetSubstAt_exs hk, internalSetSubstAt_and (ω_succ_closed hk),
      substAt_eq_of_fixesPrefix hG (ω_succ_closed hk) h', ih _ (ω_succ_closed hk) (fixesPrefix.empty h')]

/-- Capture-avoiding substitution commutes with quantifier relativization.
The guard must have no free names; that condition is not imposed on the input
formula. The values of the free substitution map are entirely unrestricted. -/
theorem internalSetSubst_relativize {X n G p Y m b f d : V}
    (hp : IsInternalSetFormula X n p) (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hm : m ∈ (ω : V)) (hd : d ∈ (ω : V)) (hb : b ∈ internalSetTerms Y m ^ d) :
    internalSetSubst Y m b f (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSubst Y m b f p) := by
  apply substAt_relativize hp hG zero_mem_ω
  unfold fixesAt
  rw [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero]
  exact ⟨hm,d,hd,hb,empty_subset _,fun _ hi ↦ (not_mem_empty hi).elim⟩

theorem internalSetSyntacticShift_relativize {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetSyntacticShift (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSyntacticShift p) :=
  internalSetSubst_relativize hp hG zero_mem_ω zero_mem_ω
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2

theorem internalSetSyntacticFree_relativize {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetSyntacticFree (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSyntacticFree p) :=
  internalSetSubst_relativize hp hG zero_mem_ω (ofNat_mem_ω 1)
    (internalSetBoundSingletonMap_mem_function (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩))

theorem internalSetSyntacticSubst_relativize {X n G p t : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticSubst t (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSyntacticSubst t p) :=
  internalSetSubst_relativize hp hG zero_mem_ω (ofNat_mem_ω 1) (internalSetBoundSingletonMap_mem_function ht)

end LO.FirstOrder.SetTheory
