module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenaming
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics
public import Foundation.FirstOrder.SetTheory.InternalEvaluationQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native assignments at one fixed external finite arity are determined
by their values at its finite ordinal indices. -/
theorem IsInternalAssignment.ext_fin {A v w : V} {n : ℕ}
    (hv : IsInternalAssignment A (n : V) v) (hw : IsInternalAssignment A (n : V) w)
    (h : ∀ i : Fin n, v ‘ ((i : ℕ) : V) = w ‘ ((i : ℕ) : V)) : v = w := by
  letI := hw.isFunction
  apply function_ext hv.2 hw.2
  intro x hx y _hy hxy
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin n x).mp hx
  apply (IsFunction.value_eq_iff_kpair_mem (hw.domain_eq.symm ▸ hx)).mp
  exact (h i).symm.trans (value_eq_of_kpair_mem hv.2 hxy)

theorem IsInternalAssignment.value_mem_fin {A v : V} {n : ℕ}
    (hv : IsInternalAssignment A (n : V) v) (i : Fin n) : v ‘ ((i : ℕ) : V) ∈ A :=
  range_subset_of_mem_function hv.2 _
    (value_mem_range hv.2 ((mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩))

theorem quoteInternalAssignment_value_fin {A : V} {n : ℕ} (e : Fin n → V)
    (he : ∀ i, e i ∈ A) (i : Fin n) :
    (quoteInternalAssignment A e) ‘ ((i : ℕ) : V) = e i :=
  quoteInternalAssignment_value e he i

/-- This eta law names only a finite tuple, never an external infinite map. -/
theorem quoteInternalAssignment_eta {A v : V} {n : ℕ}
    (hv : IsInternalAssignment A (n : V) v) :
    quoteInternalAssignment A (fun i : Fin n ↦ v ‘ ((i : ℕ) : V)) = v := by
  apply (quoteInternalAssignment_valid _ hv.value_mem_fin).ext_fin hv
  intro i
  exact quoteInternalAssignment_value _ hv.value_mem_fin i

@[simp] theorem internalSetSubstitutionValues_empty (A ε v : V) :
    internalSetSubstitutionValues A ε v (∅ : V) = ∅ := by
  ext x
  simp [internalSetSubstitutionValues]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Closed fixed-formula quotation, with its native finite assignment
explicit. The carrier may be empty. -/
theorem internalSetEval_quoteSetSemisentence_iff (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence φ) ↔ evalInSet A e Empty.elim φ :=
  internalSetEval_quoteFormula_iff Empty.elim (fun x ↦ nomatch x)
    A ∅ Empty.elim (fun x ↦ nomatch x) φ e he

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetSubstitutionValues_closedBoundRenamingMap {A v : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hv : IsInternalAssignment A (m : V) v) :
    internalSetSubstitutionValues A (∅ : V) v (internalSetClosedBoundRenamingMap σ) =
      quoteInternalAssignment A (fun i ↦ v ‘ ((σ i).val : V)) := by
  have hs := internalSetClosedBoundRenamingMap_mem_function (V := V) σ
  have he := (IsInternalAssignment.empty A).2
  apply (internalSetSubstitutionValues_assignment (ofNat_mem_ω n) hs he hv).ext_fin
    (quoteInternalAssignment_valid _ (fun i ↦ hv.value_mem_fin (σ i)))
  intro i
  rw [internalSetSubstitutionValues_value hs he hv
    ((mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩),
    internalSetClosedBoundRenamingMap_value σ i, internalSetTermValue_bvar]
  exact (quoteInternalAssignment_value _ (fun i ↦ hv.value_mem_fin (σ i)) i).symm

/-- Closed renaming semantics applies to arbitrary native formula codes. -/
theorem internalSetEval_closedBoundRename {A p v : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hv : IsInternalAssignment A (m : V) v) :
    InternalSetEval A (∅ : V) (∅ : V) v (internalSetClosedBoundRename σ p) ↔
      InternalSetEval A (∅ : V) (∅ : V)
        (quoteInternalAssignment A (fun i ↦ v ‘ ((σ i).val : V))) p := by
  unfold internalSetClosedBoundRename
  rw [internalSetEval_subst hp (ofNat_mem_ω m)
    (internalSetClosedBoundRenamingMap_mem_function σ)
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2
    (IsInternalAssignment.empty A).2 hv,
    internalSetSubstitutionValues_empty, internalSetSubstitutionValues_closedBoundRenamingMap σ hv]

/-- Semantics of a fixed finite number of native universal quantifiers.
The quantified formula itself remains an arbitrary native code. -/
theorem internalSetEval_allClosure_partial {A X ε p : V} {m n : ℕ}
    (hp : IsInternalSetFormula X ((m + n : ℕ) : V) p)
    (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A X ε (quoteInternalAssignment A e) (internalSetAllClosure p (n : V)) ↔
      ∀ w : Fin (m + n) → V, (∀ i, w i ∈ A) →
        (∀ i : Fin m, w (i.addNat n) = e i) →
        InternalSetEval A X ε (quoteInternalAssignment A w) p := by
  induction n generalizing p with
  | zero =>
    rw [cast_zero_def, internalSetAllClosure_zero]
    constructor
    · intro h w _hw hTail
      have hEq : w = e := funext (fun i ↦ hTail i)
      simpa only [hEq] using h
    · intro h
      exact h e he (fun _ ↦ rfl)
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    have hpAll : IsInternalSetFormula X ((m + n : ℕ) : V) (internalSetAll p) :=
      isInternalSetFormula_all_iff.mpr
        ⟨ofNat_mem_ω (m + n), by simpa only [Nat.add_succ, num_succ_def] using hp⟩
    rw [ih hpAll]
    constructor
    · intro h w hw hTail
      let u : Fin (m + n) → V := fun i ↦ w i.succ
      have hu : ∀ i, u i ∈ A := fun i ↦ hw i.succ
      have hTailU : ∀ i : Fin m, u (i.addNat n) = e i := fun i ↦ hTail i
      have hEvery := (internalSetEval_all (quoteInternalAssignment_valid u hu)
        (by simpa only [Nat.add_succ, num_succ_def] using hp)).mp (h u hu hTailU)
      have hCons : (w 0 :> u) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      simpa only [← quoteInternalAssignment_cons, hCons] using hEvery (w 0) (hw 0)
    · intro h u hu hTail
      apply (internalSetEval_all (quoteInternalAssignment_valid u hu)
        (by simpa only [Nat.add_succ, num_succ_def] using hp)).mpr
      intro a ha
      have hAU : ∀ i, (a :> u) i ∈ A := by
        intro i
        exact Fin.cases ha (fun j ↦ hu j) i
      simpa only [quoteInternalAssignment_cons] using
        h (a :> u) hAU (fun i ↦ hTail i)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_conj {A : V} {k n : ℕ} (e : Fin k → V)
    (φ : Fin n → Semisentence ℒₛₑₜ k) :
    evalInSet A e Empty.elim (Matrix.conj φ) ↔ ∀ i, evalInSet A e Empty.elim (φ i) := by
  induction n with
  | zero => simp [Matrix.conj, evalInSet_verum_iff]
  | succ n ih => simp [Matrix.conj, evalInSet_and_iff, ih, Fin.forall_fin_succ, Matrix.vecTail]

theorem internalSetEval_closedGraphGuard {A : V} {n m : ℕ}
    (σ : Fin n → Fin m) (w : Fin (m + n) → V) (hw : ∀ i, w i ∈ A) :
    InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A w)
      (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ)) ↔
      ∀ i : Fin n, w (i.addCast m) = w ((σ i).addNat n) := by
  rw [internalSetEval_quoteSetSemisentence_iff A _ w hw]
  have hGuard : internalSetClosedGraphGuard σ = Matrix.conj (fun i : Fin n ↦
      (Semiformula.rel Language.Eq.eq ![#(i.addCast m), #((σ i).addNat n)] :
        Semisentence ℒₛₑₜ (m + n))) := by
    unfold internalSetClosedGraphGuard
    congr 1
    funext i
    simp [Rewriting.subst, Semiformula.Operator.eq_def]
  rw [hGuard, evalInSet_conj]
  simp only [evalInSet_rel_iff]
  rfl

/-- Exact graph-call semantics for arbitrary native formulas and native
assignments at the fixed external arities, including source arity zero. -/
theorem internalSetEval_closedGraphCall {A p v : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hv : IsInternalAssignment A (m : V) v) :
    InternalSetEval A (∅ : V) (∅ : V) v (internalSetClosedGraphCall σ p) ↔
      InternalSetEval A (∅ : V) (∅ : V)
        (quoteInternalAssignment A (fun i ↦ v ‘ ((σ i).val : V))) p := by
  let e : Fin m → V := fun i ↦ v ‘ ((i : ℕ) : V)
  have he : ∀ i, e i ∈ A := hv.value_mem_fin
  have hη : quoteInternalAssignment A e = v := quoteInternalAssignment_eta hv
  rw [← hη]
  simp only [quoteInternalAssignment_value_fin e he]
  have hGuard := isInternalSetFormula_quoteSetSemisentence (∅ : V) (internalSetClosedGraphGuard σ)
  have hRename := hp.closedBoundRename (fun i : Fin n ↦ i.addCast m)
  unfold internalSetClosedGraphCall
  rw [internalSetEval_allClosure_partial (hGuard.imp hRename) e he]
  have hReduce (w : Fin (m + n) → V) (hw : ∀ i, w i ∈ A) :
      InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A w)
        (internalSetImp (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ))
          (internalSetClosedBoundRename (fun i : Fin n ↦ i.addCast m) p)) ↔
      ((∀ i : Fin n, w (i.addCast m) = w ((σ i).addNat n)) →
        InternalSetEval A (∅ : V) (∅ : V)
          (quoteInternalAssignment A (fun i : Fin n ↦ w (i.addCast m))) p) := by
    rw [internalSetEval_imp (quoteInternalAssignment_valid w hw) hGuard hRename,
      internalSetEval_closedGraphGuard σ w hw,
      internalSetEval_closedBoundRename _ hp (quoteInternalAssignment_valid w hw)]
    simp only [quoteInternalAssignment_value_fin w hw]
  constructor
  · intro h
    let w : Fin (m + n) → V := Matrix.vecAppend (Nat.add_comm m n) (fun i ↦ e (σ i)) e
    have hFront : ∀ i : Fin n, w (i.addCast m) = e (σ i) := by
      intro i
      simp [w, Matrix.vecAppend_eq_ite, i.isLt]
    have hTail : ∀ i : Fin m, w (i.addNat n) = e i := by
      intro i
      simp [w, Matrix.vecAppend_eq_ite]
    have hw : ∀ i, w i ∈ A := by
      intro i
      simp only [w, Matrix.vecAppend_eq_ite]
      split_ifs <;> exact he _
    have ht := (hReduce w hw).mp (h w hw hTail)
      (fun i ↦ (hFront i).trans (hTail (σ i)).symm)
    have hVals : (fun i : Fin n ↦ w (i.addCast m)) = (fun i ↦ e (σ i)) := funext hFront
    simpa only [hVals] using ht
  · intro h w hw hTail
    apply (hReduce w hw).mpr
    intro hGuardW
    have hVals : (fun i : Fin n ↦ w (i.addCast m)) = (fun i ↦ e (σ i)) :=
      funext (fun i ↦ (hGuardW i).trans (hTail (σ i)))
    simpa only [hVals] using h

/-- The exact call law in finite-tuple notation. Only the fixed finite
tuple is quoted; the formula code p need not be an external quotation. -/
theorem internalSetEval_closedGraphCall_quoteAssignment {A p : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A e)
      (internalSetClosedGraphCall σ p) ↔
      InternalSetEval A (∅ : V) (∅ : V)
        (quoteInternalAssignment A (fun i ↦ e (σ i))) p := by
  rw [internalSetEval_closedGraphCall σ hp (quoteInternalAssignment_valid e he)]
  simp only [quoteInternalAssignment_value_fin e he]

end LO.FirstOrder.SetTheory
