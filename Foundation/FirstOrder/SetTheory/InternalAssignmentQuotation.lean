module

public import Foundation.FirstOrder.SetTheory.InternalAssignment
public import Foundation.FirstOrder.SetTheory.SetSyntaxQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Only the quotation of a specified external natural has these standard
indices. This does not identify arbitrary internal naturals with external
finite ordinals. -/
theorem mem_natCast_iff_exists_fin (n : ℕ) (x : V) :
    x ∈ (n : V) ↔ ∃ i : Fin n, x = ((i : ℕ) : V) := by
  induction n with
  | zero => simp [zero_def]
  | succ n ih =>
    change x ∈ succ (n : V) ↔ ∃ i : Fin (n + 1), x = ((i : ℕ) : V)
    rw [mem_succ_iff]
    constructor
    · rintro (rfl | hx)
      · exact ⟨Fin.last n, rfl⟩
      · obtain ⟨i, rfl⟩ := ih.mp hx
        exact ⟨i.castSucc, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
      · exact Or.inr (ih.mpr ⟨⟨i, hi⟩, rfl⟩)
      · exact Or.inl (congrArg (fun k : ℕ ↦ (k : V)) hi)

/-- Native finite-ordinal index comparison for external natural numbers.
This concerns their standard finite quotations, not arbitrary internal naturals. -/
theorem SetSyntaxQuotation.natCode_mem_iff (i n : ℕ) :
    natCode (V := V) i ∈ natCode (V := V) n ↔ i < n := by
  induction n with
  | zero => simp [natCode, zero_def]
  | succ n ih =>
    change natCode (V := V) i ∈ succ (natCode (V := V) n) ↔ i < n + 1
    rw [mem_succ_iff, natCode_eq_iff, ih]
    omega

/-- Quote an external finite tuple as a native assignment graph. The
recursion is on external finite syntax; each step is bounded Separation
through assignmentPrepend, including the initial empty context. -/
noncomputable def quoteInternalAssignment (A : V) : {n : ℕ} → (Fin n → V) → V
  | 0, _ => ∅
  | n + 1, e => assignmentPrepend A (n : V) (e 0)
      (quoteInternalAssignment A (fun i : Fin n ↦ e i.succ))

@[simp] theorem quoteInternalAssignment_empty (A : V) (e : Fin 0 → V) :
    quoteInternalAssignment A e = ∅ := rfl

/-- Quotation commutes literally with the de Bruijn tuple prepend. -/
@[simp] theorem quoteInternalAssignment_cons (A a : V) {n : ℕ} (e : Fin n → V) :
    quoteInternalAssignment A (a :> e) =
      assignmentPrepend A (n : V) a (quoteInternalAssignment A e) := rfl

theorem quoteInternalAssignment_valid {A : V} {n : ℕ} (e : Fin n → V)
    (hA : ∀ i, e i ∈ A) : IsInternalAssignment A (n : V) (quoteInternalAssignment A e) := by
  induction n with
  | zero => exact IsInternalAssignment.empty A
  | succ n ih =>
    change IsInternalAssignment A (succ (n : V))
      (assignmentPrepend A (n : V) (e 0) (quoteInternalAssignment A (fun i : Fin n ↦ e i.succ)))
    exact (ih (fun i : Fin n ↦ e i.succ) (fun i ↦ hA i.succ)).prepend (hA 0)

/-- Each quoted finite index retrieves exactly the corresponding external
tuple entry. No conversion of arbitrary internal naturals is asserted. -/
theorem quoteInternalAssignment_value {A : V} : ∀ {n : ℕ} (e : Fin n → V),
    (∀ i, e i ∈ A) → ∀ i : Fin n,
      (quoteInternalAssignment A e) ‘ (SetSyntaxQuotation.natCode (i : ℕ)) = e i := by
  intro n
  induction n with
  | zero => intro e _hA i; exact Fin.elim0 i
  | succ n ih =>
    intro e hA i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact assignmentPrepend_zero
        (quoteInternalAssignment_valid (fun j : Fin n ↦ e j.succ) (fun j ↦ hA j.succ)) (hA 0)
    · have hTail := quoteInternalAssignment_valid (fun j : Fin n ↦ e j.succ) (fun j ↦ hA j.succ)
      change (assignmentPrepend A (n : V) (e 0)
        (quoteInternalAssignment A (fun j : Fin n ↦ e j.succ))) ‘
          (succ (SetSyntaxQuotation.natCode (j : ℕ))) = e j.succ
      rw [assignmentPrepend_succ hTail (hA 0)
        ((SetSyntaxQuotation.natCode_mem_iff (j : ℕ) n).mpr j.isLt)]
      exact ih (fun j : Fin n ↦ e j.succ) (fun j ↦ hA j.succ) j

theorem quoteInternalAssignment_domain {A : V} {n : ℕ} (e : Fin n → V)
    (hA : ∀ i, e i ∈ A) : domain (quoteInternalAssignment A e) = (n : V) :=
  (quoteInternalAssignment_valid e hA).domain_eq

/-- Graph membership at a quoted index is the corresponding literal
tuple value, not merely equality of a totalized function value. -/
theorem pair_mem_quoteInternalAssignment_iff {A : V} {n : ℕ} (e : Fin n → V)
    (hA : ∀ i, e i ∈ A) (i : Fin n) (y : V) :
    ⟨SetSyntaxQuotation.natCode (i : ℕ), y⟩ₖ ∈ quoteInternalAssignment A e ↔ y = e i := by
  have hv := (quoteInternalAssignment_valid e hA).2
  have hValue := quoteInternalAssignment_value e hA i
  constructor
  · intro hy
    exact (value_eq_of_kpair_mem hv hy).symm.trans hValue
  · intro hy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hv (SetSyntaxQuotation.natCode (i : ℕ))
      ((SetSyntaxQuotation.natCode_mem_iff (i : ℕ) n).mpr i.isLt)
    have hzy : z = y := ((value_eq_of_kpair_mem hv hiz).symm.trans hValue).trans hy.symm
    exact hzy ▸ hiz

/-- Valid finite tuple quotation is faithful for each fixed context. -/
theorem quoteInternalAssignment_injective {A : V} {n : ℕ} {e d : Fin n → V}
    (he : ∀ i, e i ∈ A) (hd : ∀ i, d i ∈ A)
    (hEq : quoteInternalAssignment A e = quoteInternalAssignment A d) : e = d := by
  funext i
  exact (quoteInternalAssignment_value e he i).symm.trans
    ((congrArg (fun v : V ↦ v ‘ (SetSyntaxQuotation.natCode (i : ℕ))) hEq).trans
      (quoteInternalAssignment_value d hd i))

end LO.FirstOrder.SetTheory
