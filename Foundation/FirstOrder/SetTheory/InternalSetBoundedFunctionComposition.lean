module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFunctionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedPrefixSubstitution
public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleGraphs

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Eliminate a fixed finite family of certified function values. The
input arity, body, and remaining bound context are entirely native. -/
theorem exists_internalSetBoundedPrefixElimination {k : ℕ} {l X n t p : V}
    (G : Fin k → V → V) (hG : ∀ i, IsInternalSetBoundedFunctionCertificate l (G i))
    (_hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ l)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext k n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M →
        IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          InternalSetEval M X ε
            (internalAssignmentPrefix M n
              (fun i ↦ G i (internalSetSubstitutionValues M ε v t)) v) p) := by
  induction k generalizing p with
  | zero =>
    exact ⟨p,hp,fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩
  | succ k ih =>
    have htl := internalSetNativeMapLift_mem_function ht k
    obtain ⟨a,ha⟩ := (hG 0).2 X (internalSetNativeContext k n)
      (internalSetNativeMapLift X n k t) p htl hp
    obtain ⟨q,hq,hEval⟩ := ih (p := a) (fun i ↦ G i.succ) (fun i ↦ hG i.succ) ha.1
    refine ⟨q,hq,?_⟩
    intro M ε v hM hC hε hv
    rw [hEval M ε v hM hC hε hv]
    have hw (i : Fin k) : G i.succ (internalSetSubstitutionValues M ε v t) ∈ M :=
      (hG i.succ).1 M _ hM hC (internalSetSubstitutionValues_mem_function ht hε hv)
    rw [ha.2 M ε _ hM hC hε (internalAssignmentPrefix_valid hv hw),
      internalSetSubstitutionValues_nativeMapLift ht hε hv hw]
    rfl

namespace IsInternalSetBoundedFunctionCertificate

/-- Finite simultaneous composition of native bounded certificates.
Every intermediate is removed by a genuine body transformer, not by an
unbounded existential assertion of its graph. The inner arity is native. -/
theorem comp {k : ℕ} {l : V} {F : V → V} {G : Fin k → V → V}
    (hF : IsInternalSetBoundedFunctionCertificate (k : V) F)
    (hG : ∀ i, IsInternalSetBoundedFunctionCertificate l (G i)) :
    IsInternalSetBoundedFunctionCertificate l
      (fun w ↦ F (quoteNativeTuple (fun i ↦ G i w))) := by
  refine ⟨?_,?_⟩
  · intro M w hM hC hw
    exact hF.1 M _ hM hC
      (quoteNativeTuple_mem_function (fun i ↦ G i w) (fun i ↦ (hG i).1 M w hM hC hw))
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
    let u : V := quoteNativeTuple (fun i : Fin k ↦ internalSetBvar (i.val : V))
    have hu : u ∈ internalSetTerms X (internalSetNativeContext k n) ^ (k : V) :=
      quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr
        (isInternalSetTerm_bvar_iff.mpr
          ⟨internalSetNativeContext_mem_omega hn k,internalSetNativeContext_prefixIndex hn i⟩))
    have hBody := internalSetBoundedBodyLift_bounded hn hp k
    obtain ⟨a,ha⟩ := hF.2 X (internalSetNativeContext k n) u
      (internalSetBoundedBodyLift k X n p) hu hBody
    obtain ⟨q,hq,hEval⟩ := exists_internalSetBoundedPrefixElimination G hG hn ht ha.1
    refine ⟨q,hq,?_⟩
    intro M ε v hM hC hε hv
    let w := internalSetSubstitutionValues M ε v t
    have hw : w ∈ M ^ l := internalSetSubstitutionValues_mem_function ht hε hv
    have hGm (i : Fin k) : G i w ∈ M := (hG i).1 M w hM hC hw
    have hvp := internalAssignmentPrefix_valid hv hGm
    rw [hEval M ε v hM hC hε hv,ha.2 M ε _ hM hC hε hvp]
    have hValues : internalSetSubstitutionValues M ε
        (internalAssignmentPrefix M n (fun i ↦ G i w) v) u =
        quoteNativeTuple (fun i ↦ G i w) := by
      apply eq_quoteNativeTuple_of_values (fun i ↦ G i w) hGm
        (internalSetSubstitutionValues_mem_function hu hε hvp)
      intro i
      rw [internalSetSubstitutionValues_value hu hε hvp
        ((mem_natCast_iff_exists_fin k _).mpr ⟨i,rfl⟩)]
      change internalSetTermValue ε (internalAssignmentPrefix M n (fun i ↦ G i w) v)
        ((quoteNativeTuple (fun i : Fin k ↦ internalSetBvar (i.val : V))) ‘ (i.val : V)) = _
      rw [quoteNativeTuple_value,internalSetTermValue_bvar,internalAssignmentPrefix_value hv hGm]
    rw [hValues]
    have hz : F (quoteNativeTuple (fun i ↦ G i w)) ∈ M :=
      hF.1 M _ hM hC (quoteNativeTuple_mem_function _ hGm)
    exact internalSetEval_boundedBodyLift hp.formula hε hv hz hGm

end IsInternalSetBoundedFunctionCertificate
end LO.FirstOrder.SetTheory
