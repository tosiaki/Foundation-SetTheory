module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedNativeLifts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Add a fixed external finite prefix to an arbitrary native context. -/
noncomputable def internalSetNativeContext : ℕ → V → V
  | 0,n => n
  | k+1,n => succ (internalSetNativeContext k n)

theorem internalSetNativeContext_mem_omega {n : V} (hn : n ∈ (ω : V)) (k : ℕ) :
    internalSetNativeContext k n ∈ (ω : V) := by
  induction k with
  | zero => exact hn
  | succ k ih => exact ω_succ_closed ih

noncomputable def internalSetNativeTermLift : ℕ → V → V
  | 0,t => t
  | k+1,t => internalSetTermShift (internalSetNativeTermLift k t)

theorem IsInternalSetTerm.nativeLift {X n t : V} (ht : IsInternalSetTerm X n t) (k : ℕ) :
    IsInternalSetTerm X (internalSetNativeContext k n) (internalSetNativeTermLift k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ih.shift

/-- An actual native assignment with a fixed finite prefix and native tail. -/
noncomputable def internalAssignmentPrefix (A n : V) : {k : ℕ} → (Fin k → V) → V → V
  | 0,_,v => v
  | k+1,w,v => assignmentPrepend A (internalSetNativeContext k n) (w 0)
      (internalAssignmentPrefix A n (fun i ↦ w i.succ) v)

theorem internalAssignmentPrefix_valid {A n v : V} (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    IsInternalAssignment A (internalSetNativeContext k n) (internalAssignmentPrefix A n w v) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact (ih (hw := fun i ↦ hw i.succ)).prepend (hw 0)

theorem internalSetTermValue_nativeLift {A X n ε v t : V}
    (ht : IsInternalSetTerm X n t) (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    internalSetTermValue ε (internalAssignmentPrefix A n w v) (internalSetNativeTermLift k t) =
      internalSetTermValue ε v t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [internalAssignmentPrefix,internalSetNativeTermLift,
      internalSetTermValue_shift (ht.nativeLift k)
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)]
    exact ih (hw := fun i ↦ hw i.succ)

private theorem prefix_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem prefix_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

theorem internalSetNativeContext_prefixIndex {n : V} (hn : n ∈ (ω : V))
    {k : ℕ} (i : Fin k) : ((i.val : ℕ) : V) ∈ internalSetNativeContext k n := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact prefix_zero_mem_succ (internalSetNativeContext_mem_omega hn k)
    | succ i =>
      change ((i.val+1 : ℕ) : V) ∈ succ (internalSetNativeContext k n)
      rw [num_succ_def]
      exact prefix_succ_mem_succ (internalSetNativeContext_mem_omega hn k) (ih i)

theorem internalAssignmentPrefix_value {A n v : V} (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) (i : Fin k) :
    (internalAssignmentPrefix A n w v) ‘ ((i.val : ℕ) : V) = w i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      exact assignmentPrepend_zero
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)
    | succ i =>
      change (assignmentPrepend A (internalSetNativeContext k n) (w 0)
        (internalAssignmentPrefix A n (fun i ↦ w i.succ) v)) ‘ ((i.val+1 : ℕ) : V) = _
      rw [num_succ_def,assignmentPrepend_succ
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)
        (internalSetNativeContext_prefixIndex hv.1 i)]
      exact ih (hw := fun i ↦ hw i.succ) i

noncomputable def internalSetNativeMapLift (X n : V) : ℕ → V → V
  | 0,b => b
  | k+1,b => internalSetShiftMap X (internalSetNativeContext k n) (internalSetNativeMapLift X n k b)

theorem internalSetNativeMapLift_mem_function {X n D b : V}
    (hb : b ∈ internalSetTerms X n ^ D) (k : ℕ) :
    internalSetNativeMapLift X n k b ∈ internalSetTerms X (internalSetNativeContext k n) ^ D := by
  induction k with
  | zero => exact hb
  | succ k ih => exact internalSetShiftMap_mem_function ih

theorem internalSetSubstitutionValues_nativeMapLift {A X n D ε v b : V}
    (hb : b ∈ internalSetTerms X n ^ D) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A n v) {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    internalSetSubstitutionValues A ε (internalAssignmentPrefix A n w v)
      (internalSetNativeMapLift X n k b) = internalSetSubstitutionValues A ε v b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [internalAssignmentPrefix,internalSetNativeMapLift,
      internalSetSubstitutionValues_shiftMap (internalSetNativeMapLift_mem_function hb k) hε
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)]
    exact ih (hw := fun i ↦ hw i.succ)

noncomputable def internalSetTermMapPrefix (X m n : V) : {k : ℕ} → (Fin k → V) → V → V
  | 0,_,b => b
  | k+1,t,b => internalSetTermCons X m (internalSetNativeContext k n) (t 0)
      (internalSetTermMapPrefix X m n (fun i ↦ t i.succ) b)

theorem internalSetTermMapPrefix_mem_function {X m n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    {k : ℕ} {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X m (t i)) :
    internalSetTermMapPrefix X m n t b ∈ internalSetTerms X m ^ internalSetNativeContext k n := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    exact internalSetTermCons_mem_function
      (internalSetNativeContext_mem_omega hn k) (ih (ht := fun i ↦ ht i.succ)) (ht 0)

theorem internalSetSubstitutionValues_termMapPrefix {A X m n ε v b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    {k : ℕ} {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X m (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A m v) :
    internalSetSubstitutionValues A ε v (internalSetTermMapPrefix X m n t b) =
      internalAssignmentPrefix A n (fun i ↦ internalSetTermValue ε v (t i))
        (internalSetSubstitutionValues A ε v b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [internalSetTermMapPrefix,internalAssignmentPrefix,
      internalSetSubstitutionValues_termCons (internalSetNativeContext_mem_omega hn k)
        (internalSetTermMapPrefix_mem_function hn hb (fun i ↦ ht i.succ)) (ht 0) hε hv,
      ih (ht := fun i ↦ ht i.succ)]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Replace a fixed finite prefix by selected variables of another prefix;
the native tail is unchanged. This is not a restriction on native code depth. -/
noncomputable def internalSetBoundedPrefixSubst {k l : ℕ} (X n : V)
    (σ : Fin k → Fin l) (p : V) : V :=
  internalSetSubst X (internalSetNativeContext l n)
    (internalSetTermMapPrefix X (internalSetNativeContext l n) n
      (fun i ↦ internalSetBvar ((σ i).val : V))
      (internalSetNativeMapLift X n l (internalSetBoundIdentity n)))
    (internalSetFreeIdentity X) p

theorem internalSetBoundedPrefixSubst_bounded {k l : ℕ} {X n p : V}
    (σ : Fin k → Fin l) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext k n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext l n)
      (internalSetBoundedPrefixSubst X n σ p) := by
  exact hp.subst (internalSetNativeContext_mem_omega hn l)
    (internalSetTermMapPrefix_mem_function hn
      (internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l)
      (fun i ↦ isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega hn l,internalSetNativeContext_prefixIndex hn (σ i)⟩))
    (internalSetFreeIdentity_mem_function (internalSetNativeContext_mem_omega hn l))

theorem internalSetEval_boundedPrefixSubst {k l : ℕ} {A X n ε v p : V}
    (σ : Fin k → Fin l) (hp : IsInternalSetFormula X (internalSetNativeContext k n) p)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v)
    {w : Fin l → V} (hw : ∀ i, w i ∈ A) :
    InternalSetEval A X ε (internalAssignmentPrefix A n w v)
      (internalSetBoundedPrefixSubst X n σ p) ↔
    InternalSetEval A X ε (internalAssignmentPrefix A n (fun i ↦ w (σ i)) v) p := by
  have hctx := internalSetNativeContext_mem_omega hv.1 l
  have hbase := internalSetBoundIdentity_mem_function (X := X) hv.1
  have htail := internalSetNativeMapLift_mem_function hbase l
  have ht (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext l n)
      (internalSetBvar ((σ i).val : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hctx,internalSetNativeContext_prefixIndex hv.1 (σ i)⟩
  have hb := internalSetTermMapPrefix_mem_function hv.1 htail ht
  have hf := internalSetFreeIdentity_mem_function (X := X) hctx
  have hv' := internalAssignmentPrefix_valid hv hw
  rw [internalSetBoundedPrefixSubst,internalSetEval_subst hp hctx hb hf hε hv',
    internalSetSubstitutionValues_freeIdentityOn hε hv',
    internalSetSubstitutionValues_termMapPrefix hv.1 htail ht hε hv',
    internalSetSubstitutionValues_nativeMapLift hbase hε hv hw,
    internalSetSubstitutionValues_boundIdentity hε hv]
  have he : (fun i : Fin k ↦ internalSetTermValue ε (internalAssignmentPrefix A n w v)
      (internalSetBvar ((σ i).val : V))) = (fun i ↦ w (σ i)) := by
    funext i
    rw [internalSetTermValue_bvar,internalAssignmentPrefix_value hv hw]
  rw [he]

/-- Insert a fixed number of new variables after the distinguished bound0. -/
noncomputable def internalSetBoundedBodyLift (k : ℕ) (X n p : V) : V :=
  internalSetBoundedPrefixSubst X n (fun _ : Fin 1 ↦ (0 : Fin (k+1))) p

theorem internalSetBoundedBodyLift_bounded {X n p : V}
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p) (k : ℕ) :
    IsInternalBoundedFormula X (succ (internalSetNativeContext k n))
      (internalSetBoundedBodyLift k X n p) :=
  internalSetBoundedPrefixSubst_bounded (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hn hp

theorem internalSetEval_boundedBodyLift {A X n ε v p z : V}
    (hp : IsInternalSetFormula X (succ n) p) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A n v) (hz : z ∈ A)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    InternalSetEval A X ε
      (assignmentPrepend A (internalSetNativeContext k n) z (internalAssignmentPrefix A n w v))
      (internalSetBoundedBodyLift k X n p) ↔
    InternalSetEval A X ε (assignmentPrepend A n z v) p := by
  have hzw : ∀ i : Fin (k+1), (z :> w) i ∈ A := by
    intro i
    exact Fin.cases hz (fun j ↦ hw j) i
  exact internalSetEval_boundedPrefixSubst (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hp hε hv hzw

end LO.FirstOrder.SetTheory
