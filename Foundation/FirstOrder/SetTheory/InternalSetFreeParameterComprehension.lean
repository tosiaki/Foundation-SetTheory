module

public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosureSemantics
public import Foundation.FirstOrder.SetTheory.DefinablePowerSet

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Close the free names of a unary formula behind its distinguished
argument. Slot zero remains the variable being tested; free name i becomes
bound slot i+1. No assumption of external finiteness enters the operation. -/
noncomputable def internalSetPackUnaryParameters (k p : V) : V :=
  internalSetSubst ∅ (succ k) (internalSetBoundLift ∅ k ∅)
    (internalSetShiftMap ∅ k (internalSetFreeClosureMap k)) p

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem unaryBoundMap_typed {k : V} (hk : k ∈ (ω : V)) :
    internalSetBoundLift (∅ : V) k ∅ ∈ internalSetTerms ∅ (succ k) ^ (1 : V) :=
  internalSetBoundLift_mem_function zero_mem_ω hk (IsInternalAssignment.empty _).2

theorem IsInternalSetFormula.packUnaryParameters {k p : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k (1 : V) p) :
    IsInternalSetFormula (∅ : V) (succ k) (internalSetPackUnaryParameters k p) :=
  hp.subst (ω_succ_closed hk) (unaryBoundMap_typed hk)
    (internalSetShiftMap_mem_function (internalSetFreeClosureMap_mem_function hk))

theorem internalSetEval_packUnaryParameters {A k p v x : V}
    (hp : IsInternalSetFormula k (1 : V) p)
    (hv : IsInternalAssignment A k v) (hx : x ∈ A) :
    InternalSetEval A ∅ ∅ (assignmentPrepend A k x v) (internalSetPackUnaryParameters k p) ↔
      InternalSetUnaryTruth A k v p x := by
  have he := (IsInternalAssignment.empty A).2
  have hb := (IsInternalAssignment.empty (internalSetTerms (∅ : V) k)).2
  have hf := internalSetFreeClosureMap_mem_function hv.1
  unfold internalSetPackUnaryParameters InternalSetUnaryTruth
  rw [internalSetEval_subst hp (ω_succ_closed hv.1) (unaryBoundMap_typed hv.1)
    (internalSetShiftMap_mem_function hf) he (hv.prepend hx),
    internalSetSubstitutionValues_shiftMap hf he hv hx,
    internalSetSubstitutionValues_freeClosureMap hv,
    internalSetSubstitutionValues_boundLift zero_mem_ω hb he hv hx,
    internalSetSubstitutionValues_empty]

/-- A truth subset over a set carrier has an actual native Def witness
when the free assignment is given on a native finite context. -/
theorem internalSetDefinedSubset_mem_definablePowerSet_of_finite {A k v p : V}
    (hp : IsInternalSetFormula k (1 : V) p) (hv : IsInternalAssignment A k v) :
    internalSetDefinedSubset A k v p ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (internalSetDefinedSubset_subset _ _ _ _)
    (hp.packUnaryParameters hv.1) hv
  intro x hx
  exact (mem_internalSetDefinedSubset.trans (and_iff_right hx)).trans
    (internalSetEval_packUnaryParameters hp hv hx).symm

/-- An omega-assignment need not belong to the structure. Only a finite
restriction sufficient for the particular internally coded formula is used as
the parameter tuple over A. -/
theorem internalSetDefinedSubset_mem_definablePowerSet {A ε p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    internalSetDefinedSubset A (ω : V) ε p ∈ definablePowerSet A := by
  obtain ⟨k,hk,hpK⟩ := hp.exists_finite_free_bound
  have hSub : k ⊆ (ω : V) := IsOrdinal.ω.transitive k hk
  obtain ⟨v,hv,hVal⟩ := graph_exists_mem_function_of_definableFunction k A
    (fun i ↦ ε ‘ i) (by definability)
    (fun i hi ↦ range_subset_of_mem_function hε _ (value_mem_range hε (hSub i hi)))
  have heq : internalSetDefinedSubset A (ω : V) ε p = internalSetDefinedSubset A k v p := by
    ext x
    simp only [mem_internalSetDefinedSubset]
    apply and_congr_right
    intro hx
    exact (internalSetEval_mono_free hpK hSub ((IsInternalAssignment.empty A).prepend hx)
      (fun i hi ↦ value_eq_of_kpair_mem hv ((hVal i hi _).mpr rfl))).symm
  rw [heq]
  exact internalSetDefinedSubset_mem_definablePowerSet_of_finite hpK ⟨hk,hv⟩

end LO.FirstOrder.SetTheory
