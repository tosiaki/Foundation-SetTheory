module

public import Foundation.FirstOrder.SetTheory.InternalAssignmentDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetBoundSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetAllClosure
public import Foundation.FirstOrder.SetTheory.InternalSetNegationDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetPropositionalRules
public import Foundation.FirstOrder.SetTheory.SetSentenceNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The closed finite bound-index map is formula-named, not added as a constant. -/
def internalSetClosedBoundRenamingMap.dfn {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 1 :=
  quoteInternalAssignment.dfn
    (f“T. ∃ e, !isEmpty e ∧ !internalSetTerms.dfn T e (!((SetCodeExpr.nat m).name))”)
    (fun i ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))

def internalSetClosedBoundRename.dfn {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ e, !isEmpty e ∧ !internalSetSubstPackedAt.dfn q
    (!kpair.dfn e (!kpair.dfn (!((SetCodeExpr.nat m).name))
      (!kpair.dfn (!(internalSetClosedBoundRenamingMap.dfn σ)) e))) e p”

/-- The exact graph-argument guard used by plain-variable formula calls.
It retains the trailing verum in Matrix.conj, even for arity zero. -/
def internalSetClosedGraphGuard {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ (m + n) :=
  Matrix.conj fun i : Fin n ↦
    Rewriting.subst (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ (m + 1))
      (#(i.addCast m) :> fun j ↦ #(j.addNat n))

/-- Fixed graph for an exact closed formula call, on every native input. -/
def internalSetClosedGraphCall.dfn {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 := f“q p.
  !IsInternalSetAllClosure.dfn q
    (!internalSetOr.dfn
      (!internalSetNeg.dfn (!((setFormulaCodeExpr (internalSetClosedGraphGuard σ)).name)))
      (!(internalSetClosedBoundRename.dfn (fun i : Fin n ↦ i.addCast m)) p))
    (!((SetCodeExpr.nat n).name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def internalSetClosedBoundRenamingMap {n m : ℕ} (σ : Fin n → Fin m) : V :=
  quoteInternalBoundSubstitution (Empty.elim : Empty → V) (∅ : V)
    (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m))

instance internalSetClosedBoundRenamingMap.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₀[V] (internalSetClosedBoundRenamingMap σ : V)
      via internalSetClosedBoundRenamingMap.dfn σ := by
  letI : ℒₛₑₜ-function₀[V] (internalSetTerms (∅ : V) (m : V))
      via (f“T. ∃ e, !isEmpty e ∧ !internalSetTerms.dfn T e (!((SetCodeExpr.nat m).name))”) :=
    ⟨fun v ↦ by simp [isEmpty_iff_eq_empty]⟩
  have h := quoteInternalAssignment.defined (internalSetTerms (∅ : V) (m : V))
    (f“T. ∃ e, !isEmpty e ∧ !internalSetTerms.dfn T e (!((SetCodeExpr.nat m).name))”)
    (fun i : Fin n ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))
  simpa [internalSetClosedBoundRenamingMap.dfn, internalSetClosedBoundRenamingMap,
    quoteInternalBoundSubstitution, SetCodeExpr.value, internalSetBvar] using h

theorem internalSetClosedBoundRenamingMap_mem_function {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedBoundRenamingMap σ : V) ∈ internalSetTerms (∅ : V) (m : V) ^ (n : V) :=
  quoteInternalBoundSubstitution_mem_function Empty.elim (fun x ↦ Empty.elim x) _

theorem internalSetClosedBoundRenamingMap_value {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    (internalSetClosedBoundRenamingMap σ : V) ‘ ((i : ℕ) : V) = internalSetBvar ((σ i).val : V) := by
  simpa only [quoteSetTerm_bvar] using
    quoteInternalBoundSubstitution_value Empty.elim (fun x ↦ Empty.elim x)
      (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) i

variable [V ⊧ₘ* 𝗭𝗙]

/-- Closed renaming is a total native substitution, also on malformed p. -/
noncomputable def internalSetClosedBoundRename {n m : ℕ} (σ : Fin n → Fin m) (p : V) : V :=
  internalSetSubst (∅ : V) (m : V) (internalSetClosedBoundRenamingMap σ) (∅ : V) p

instance internalSetClosedBoundRename.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedBoundRename σ : V → V)
      via internalSetClosedBoundRename.dfn σ :=
  ⟨fun v ↦ by
    simp [internalSetClosedBoundRename.dfn, internalSetClosedBoundRename,
      internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetClosedBoundRename.definable {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedBoundRename σ : V → V) :=
  (internalSetClosedBoundRename.defined σ).to_definable

theorem IsInternalSetFormula.closedBoundRename {n m : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) (σ : Fin n → Fin m) :
    IsInternalSetFormula (∅ : V) (m : V) (internalSetClosedBoundRename σ p) :=
  hp.subst (ofNat_mem_ω m) (internalSetClosedBoundRenamingMap_mem_function σ)
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2

theorem internalSetClosedBoundRename_quote {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetClosedBoundRename σ (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSemisentence
        (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) ▹ φ) := by
  apply internalSetSubst_quoteFormula Empty.elim Empty.elim _ (ofNat_mem_ω m)
  refine ⟨(fun x ↦ Empty.elim x), internalSetClosedBoundRenamingMap_mem_function σ,
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2, ?_, (fun x ↦ Empty.elim x)⟩
  intro i
  simpa only [Rew.subst_bvar, quoteSetTerm_bvar] using
    internalSetClosedBoundRenamingMap_value σ i

private theorem formula_allClosure_partial {X : V} {m n : ℕ} {p : V}
    (hp : IsInternalSetFormula X ((m + n : ℕ) : V) p) :
    IsInternalSetFormula X (m : V) (internalSetAllClosure p (n : V)) := by
  induction n generalizing p with
  | zero =>
    change IsInternalSetFormula X (m : V) (internalSetAllClosure p 0)
    rw [internalSetAllClosure_zero]
    simpa only [Nat.add_zero] using hp
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    apply ih
    exact isInternalSetFormula_all_iff.mpr
      ⟨ofNat_mem_ω (m + n), by simpa only [Nat.add_succ, num_succ_def] using hp⟩

private theorem allClosure_quote_partial {m n : ℕ} (φ : Semisentence ℒₛₑₜ (m + n)) :
    internalSetAllClosure (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) (n : V) =
      SetSyntaxQuotation.quoteSetSemisentence (∀⁰^[n] φ) := by
  induction n with
  | zero =>
    simpa only [allItr_zero] using (internalSetAllClosure_zero
      (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ))
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    exact ih (∀⁰ φ)

/-- Exact plain-bound-argument formula application. This is not replaced
by the merely semantically equivalent direct bound substitution. -/
noncomputable def internalSetClosedGraphCall {n m : ℕ} (σ : Fin n → Fin m) (p : V) : V :=
  internalSetAllClosure
    (internalSetImp (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ))
      (internalSetClosedBoundRename (fun i : Fin n ↦ i.addCast m) p)) (n : V)

instance internalSetClosedGraphCall.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedGraphCall σ : V → V)
      via internalSetClosedGraphCall.dfn σ :=
  ⟨fun v ↦ by
    simp [internalSetClosedGraphCall.dfn, IsInternalSetAllClosure,
      internalSetClosedGraphCall, internalSetImp]⟩

instance internalSetClosedGraphCall.definable {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedGraphCall σ : V → V) :=
  (internalSetClosedGraphCall.defined σ).to_definable

theorem IsInternalSetFormula.closedGraphCall {n m : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) (σ : Fin n → Fin m) :
    IsInternalSetFormula (∅ : V) (m : V) (internalSetClosedGraphCall σ p) :=
  formula_allClosure_partial
    ((isInternalSetFormula_quoteSetSemisentence (∅ : V) (internalSetClosedGraphGuard σ)).imp
      (hp.closedBoundRename (fun i : Fin n ↦ i.addCast m)))

/-- Literal equality with the existing formula-call AST, at any fixed
external source and target arities, including source arity zero. -/
theorem internalSetClosedGraphCall_quote {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetClosedGraphCall σ (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSemisentence
        (φ.nestFormulae (fun i ↦ (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ (m + 1)))) := by
  unfold internalSetClosedGraphCall
  rw [internalSetClosedBoundRename_quote]
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetImp_quoteFormula]
  exact allClosure_quote_partial _

end LO.FirstOrder.SetTheory

