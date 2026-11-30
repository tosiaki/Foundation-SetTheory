module

public import Foundation.FirstOrder.SetTheory.InternalSetFreeParameterComprehension
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationContext
public import Foundation.FirstOrder.SetTheory.InternalSetSchemaEvaluation
public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem parameter_at_fresh_name {A ε X k : V} (hε : ε ∈ A ^ (ω : V)) (hX : X ∈ A)
    (hk : k ∈ (ω : V)) :
    ∃ η ∈ A ^ (ω : V), η ‘ k = X ∧ ∀ j ∈ k, η ‘ j = ε ‘ j := by
  classical
  let f := fun i : V ↦ if i = k then X else ε ‘ i
  have hD : ℒₛₑₜ-function₁[V] f := by
    have h : ℒₛₑₜ-relation[V] (fun z i ↦ (i = k ∧ z = X) ∨ (i ≠ k ∧ z = ε ‘ i)) := by definability
    apply h.of_iff
    intro u
    change u 0 = (if u 1 = k then X else ε ‘ (u 1)) ↔ _
    by_cases hc : u 1 = k <;> simp [hc]
  obtain ⟨η,hη,hGraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) A f hD (by
    intro i hi
    by_cases hc : i = k
    · simpa only [f,if_pos hc] using hX
    · simpa only [f,if_neg hc] using range_subset_of_mem_function hε _ (value_mem_range hε hi))
  have hVal (i : V) (hi : i ∈ (ω : V)) : η ‘ i = f i :=
    value_eq_of_kpair_mem hη ((hGraph i hi _).mpr rfl)
  refine ⟨η,hη,by simpa [f] using hVal k hk,?_⟩
  intro i hi
  have hne : i ≠ k := fun he ↦ mem_irrefl k (he ▸ hi)
  simpa only [f,if_neg hne] using hVal i (IsOrdinal.ω.transitive k hk i hi)

/-- Add a test that the newest bound variable belongs to X, retaining every
value of the original parameter assignment used by the native formula. The
other bound slots are unchanged. -/
theorem exists_internalSet_restrict_first_parameter {A X ε n p : V} (hX : X ∈ A)
    (hε : ε ∈ A ^ (ω : V)) (hn : n ∈ (ω : V)) (hp : IsInternalSetFormula (ω : V) (succ n) p) :
    ∃ η ∈ A ^ (ω : V), ∃ q, IsInternalSetFormula (ω : V) (succ n) q ∧
      ∀ v : V, IsInternalAssignment A n v → ∀ x ∈ A,
        (InternalSetEval A (ω : V) η (assignmentPrepend A n x v) q ↔
          x ∈ X ∧ InternalSetEval A (ω : V) ε (assignmentPrepend A n x v) p) := by
  obtain ⟨k,hk,hpK⟩ := hp.exists_finite_free_bound
  obtain ⟨η,hη,hkX,hAgree⟩ := parameter_at_fresh_name hε hX hk
  have hZero : (0 : V) ∈ succ n := by
    letI := IsOrdinal.nat hn
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  have hb : IsInternalSetTerm (ω : V) (succ n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed hn,hZero⟩
  have hf : IsInternalSetTerm (ω : V) (succ n) (internalSetFvar k) :=
    isInternalSetTerm_fvar_iff.mpr ⟨ω_succ_closed hn,hk⟩
  let t := internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetFvar k)
  have ht : IsInternalSetFormula (ω : V) (succ n) t :=
    isInternalSetFormula_rel_iff.mpr ⟨ω_succ_closed hn,by simp,hb,hf⟩
  refine ⟨η,hη,internalSetAnd t p,isInternalSetFormula_and_iff.mpr ⟨ht,hp⟩,?_⟩
  intro v hv x hx
  have hA := hv.prepend hx
  have hEq : InternalSetEval A (ω : V) η (assignmentPrepend A n x v) p ↔
      InternalSetEval A (ω : V) ε (assignmentPrepend A n x v) p :=
    (internalSetEval_mono_free (ε := ε) hpK (IsOrdinal.ω.transitive k hk) hA
        (fun j hj ↦ (hAgree j hj).symm)).symm.trans
      (internalSetEval_mono_free hpK (IsOrdinal.ω.transitive k hk) hA (fun _ _ ↦ rfl))
  rw [internalSetEval_and hA ht hp,hEq]
  change (InternalSetEval A (ω : V) η _ (internalSetRel (1 : V) _ _) ∧ _) ↔ _
  rw [internalSetEval_rel hA (by simp : (1 : V) ∈ (2 : V)) hb hf,internalSetAtomicTruth_mem,
    internalSetTermValue_bvar,internalSetTermValue_fvar,assignmentPrepend_zero hv hx,hkX]

section Stage
variable {α : V} (hOrd : IsOrdinal α)
local notation "A" => constructibleHierarchy α
include hOrd

/-- The actual separated subset of X cut out by any native formula over
L_α belongs to L_(α+1). There is no standardness requirement on p or ε. -/
theorem exists_constructibleHierarchy_succ_native_separation {X ε p : V}
    (hX : X ∈ A) (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    ∃ Y ∈ constructibleHierarchy (succ α), ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![z]) p := by
  obtain ⟨η,hη,q,hq,hEval⟩ := exists_internalSet_restrict_first_parameter hX hε zero_mem_ω hp
  refine ⟨internalSetDefinedSubset A (ω : V) η q,?_,?_⟩
  · rw [constructibleHierarchy_succ hOrd]
    exact internalSetDefinedSubset_mem_definablePowerSet hq hη
  · intro z
    rw [mem_internalSetDefinedSubset]
    by_cases hz : z ∈ A
    · rw [and_iff_right hz,hEval _ (IsInternalAssignment.empty A) z hz]
      rfl
    · have hzX : z ∉ X := fun hx ↦ hz ((constructibleHierarchy_isTransitive hOrd).transitive X hX z hx)
      simp [hz,hzX]

/-- The image of X under a native binary relation evaluated in L_α,
restricted to witnesses in that stage, is already in L_(α+1). This does
not require functionality and does not assert that unbounded L-witnesses
are in this stage. -/
theorem exists_constructibleHierarchy_succ_native_range {X ε p : V}
    (hX : X ∈ A) (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    ∃ Y ∈ constructibleHierarchy (succ α), ∀ y : V,
      y ∈ Y ↔ y ∈ A ∧ ∃ x ∈ X, InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p := by
  obtain ⟨η,hη,q,hq,hEval⟩ := exists_internalSet_restrict_first_parameter hX hε (ofNat_mem_ω 1) hp
  have hCode : IsInternalSetFormula (ω : V) (1 : V) (internalSetExs q) :=
    isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 1,hq⟩
  refine ⟨internalSetDefinedSubset A (ω : V) η (internalSetExs q),?_,?_⟩
  · rw [constructibleHierarchy_succ hOrd]
    exact internalSetDefinedSubset_mem_definablePowerSet hCode hη
  · intro y
    rw [mem_internalSetDefinedSubset]
    apply and_congr_right
    intro hy
    have hv := (IsInternalAssignment.empty A).prepend hy
    rw [internalSetEval_exs hv hq]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,(hEval _ hv x hx).mp h⟩
    · rintro ⟨x,hx,h⟩
      have hTrans : IsTransitive A := constructibleHierarchy_isTransitive hOrd
      have hxA := hTrans.transitive X hX x hx
      exact ⟨x,hxA,(hEval _ hv x hxA).mpr ⟨hx,h⟩⟩

end Stage
end LO.FirstOrder.SetTheory
