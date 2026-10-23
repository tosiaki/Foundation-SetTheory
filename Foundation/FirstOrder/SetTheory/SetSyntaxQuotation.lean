module

public import Foundation.FirstOrder.SetTheory.Ordinal
public import Mathlib.Data.List.OfFn

@[expose] public section
/-! Native set-tree quotation of external Lean syntax. Only constructor tags,
arities and bound-variable indices are finite ordinals. The tree itself is
built from Kuratowski pairs and finite native lists, not arithmetic codes.

These operations recurse on external Lean syntax. They do not by themselves
define an internal grammar or satisfaction relation for all model codes. -/
namespace LO.FirstOrder.SetTheory.SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native finite lists: empty set for nil and a Kuratowski pair for cons. -/
noncomputable def quoteList : List V → V
  | [] => ∅
  | x :: xs => ⟨x, quoteList xs⟩ₖ

@[simp] theorem quoteList_nil : quoteList ([] : List V) = ∅ := rfl
@[simp] theorem quoteList_cons (x : V) (xs : List V) :
    quoteList (x :: xs) = ⟨x, quoteList xs⟩ₖ := rfl

private theorem pair_ne_empty (x y : V) : ⟨x, y⟩ₖ ≠ (∅ : V) := by
  intro h
  have hx : ({x} : V) ∈ ⟨x, y⟩ₖ := by simp [kpair]
  rw [h] at hx
  exact not_mem_empty hx

theorem quoteList_injective : Function.Injective (quoteList (V := V)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => exact (pair_ne_empty y (quoteList ys) h.symm).elim
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => exact (pair_ne_empty x (quoteList xs) h).elim
    | cons y ys =>
      obtain ⟨hxy, hTail⟩ := kpair_inj h
      exact congrArg₂ List.cons hxy (ih hTail)

/-- An external finite vector becomes a native set-list in index order. -/
noncomputable def quoteVector {k : ℕ} (v : Fin k → V) : V := quoteList (List.ofFn v)

@[simp] theorem quoteVector_zero (v : Fin 0 → V) : quoteVector v = ∅ := by
  simp [quoteVector]

@[simp] theorem quoteVector_succ {k : ℕ} (v : Fin (k + 1) → V) :
    quoteVector v = ⟨v 0, quoteVector (fun i : Fin k ↦ v i.succ)⟩ₖ := by
  simp only [quoteVector, List.ofFn_succ, quoteList_cons]

theorem quoteVector_injective (k : ℕ) :
    Function.Injective (quoteVector : (Fin k → V) → V) := by
  intro v w h
  exact List.ofFn_injective (quoteList_injective h)

/-- The finite-ordinal leaves used for tags, arities, and bound indices. -/
noncomputable def natCode (n : ℕ) : V := (n : V)

private theorem natCode_injective : Function.Injective (natCode (V := V)) := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m =>
      have he : (∅ : V) = succ (m : V) := h
      exact (not_mem_empty (he.symm ▸ mem_succ_self (m : V))).elim
  | succ n ih =>
    intro m h
    cases m with
    | zero =>
      have he : succ (n : V) = (∅ : V) := h
      exact (not_mem_empty (he ▸ mem_succ_self (n : V))).elim
    | succ m => exact congrArg Nat.succ (ih (succ_inj h))

@[simp] theorem natCode_eq_iff (n m : ℕ) : natCode (V := V) n = natCode m ↔ n = m :=
  natCode_injective.eq_iff

variable {L : Language} {ξ : Type*}

/-- Symbol and free-variable codes are supplied explicitly. No encoding,
countability, or definability assumption is made about those external maps. -/
noncomputable def quoteTerm (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} : Semiterm L ξ n → V
  | .bvar i => ⟨natCode 0, natCode (i : ℕ)⟩ₖ
  | .fvar x => ⟨natCode 1, freeCode x⟩ₖ
  | .func (arity := k) f v =>
      ⟨natCode 2, ⟨natCode k, ⟨funcCode k f, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ

@[simp] theorem quoteTerm_bvar (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} (i : Fin n) :
    quoteTerm funcCode freeCode (.bvar i) = ⟨(0 : V), ((i : ℕ) : V)⟩ₖ := rfl

@[simp] theorem quoteTerm_fvar (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} (x : ξ) :
    quoteTerm funcCode freeCode (.fvar x : Semiterm L ξ n) = ⟨(1 : V), freeCode x⟩ₖ := rfl

@[simp] theorem quoteTerm_func (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    quoteTerm funcCode freeCode (.func f v) =
      ⟨(2 : V), ⟨(k : V), ⟨funcCode k f, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ := rfl

/-- Injective symbol and free-variable maps preserve the complete external
term structure, including the arity and ordered argument vector. -/
theorem quoteTerm_injective (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    (hFunc : ∀ k, Function.Injective (funcCode k)) (hFree : Function.Injective freeCode)
    (n : ℕ) : Function.Injective (quoteTerm funcCode freeCode : Semiterm L ξ n → V) := by
  intro t
  induction t with
  | bvar i =>
    intro u h
    cases u <;> simp [quoteTerm, kpair_iff] at h
    exact congrArg Semiterm.bvar (Fin.ext h)
  | fvar x =>
    intro u h
    cases u <;> simp [quoteTerm, kpair_iff] at h
    exact congrArg Semiterm.fvar (hFree h)
  | @func k f v ih =>
    intro u h
    cases u <;> simp [quoteTerm, kpair_iff] at h
    rename_i l g w
    obtain ⟨hArity, hSymbol, hArgs⟩ := h
    subst l
    have hFG := hFunc k hSymbol
    subst g
    apply congrArg (Semiterm.func f)
    funext i
    exact ih i (congrFun (quoteVector_injective k hArgs) i)

/-- Formula tags follow the eight constructors of the existing NNF syntax.
Negation is already represented by the external rel/nrel and dual connectives. -/
noncomputable def quoteFormula (funcCode : ∀ k, L.Func k → V)
    (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V) : {n : ℕ} → Semiformula L ξ n → V
  | _, .rel (arity := k) r v =>
      ⟨natCode 0, ⟨natCode k, ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ
  | _, .nrel (arity := k) r v =>
      ⟨natCode 1, ⟨natCode k, ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ
  | _, .verum => ⟨natCode 2, (∅ : V)⟩ₖ
  | _, .falsum => ⟨natCode 3, (∅ : V)⟩ₖ
  | _, .and φ ψ => ⟨natCode 4, ⟨quoteFormula funcCode relCode freeCode φ, quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ
  | _, .or φ ψ => ⟨natCode 5, ⟨quoteFormula funcCode relCode freeCode φ, quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ
  | _, .all φ => ⟨natCode 6, quoteFormula funcCode relCode freeCode φ⟩ₖ
  | _, .exs φ => ⟨natCode 7, quoteFormula funcCode relCode freeCode φ⟩ₖ

section FormulaEquations
variable (funcCode : ∀ k, L.Func k → V) (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V)
variable {n k : ℕ}

@[simp] theorem quoteFormula_rel (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    quoteFormula funcCode relCode freeCode (.rel r v) =
      ⟨(0 : V), ⟨(k : V), ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_nrel (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    quoteFormula funcCode relCode freeCode (.nrel r v) =
      ⟨(1 : V), ⟨(k : V), ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_verum :
    quoteFormula funcCode relCode freeCode (.verum : Semiformula L ξ n) = ⟨(2 : V), (∅ : V)⟩ₖ := rfl
@[simp] theorem quoteFormula_falsum :
    quoteFormula funcCode relCode freeCode (.falsum : Semiformula L ξ n) = ⟨(3 : V), (∅ : V)⟩ₖ := rfl
@[simp] theorem quoteFormula_and (φ ψ : Semiformula L ξ n) :
    quoteFormula funcCode relCode freeCode (.and φ ψ) =
      ⟨(4 : V), ⟨quoteFormula funcCode relCode freeCode φ, quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_or (φ ψ : Semiformula L ξ n) :
    quoteFormula funcCode relCode freeCode (.or φ ψ) =
      ⟨(5 : V), ⟨quoteFormula funcCode relCode freeCode φ, quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_all (φ : Semiformula L ξ (n + 1)) :
    quoteFormula funcCode relCode freeCode (.all φ) = ⟨(6 : V), quoteFormula funcCode relCode freeCode φ⟩ₖ := rfl
@[simp] theorem quoteFormula_exs (φ : Semiformula L ξ (n + 1)) :
    quoteFormula funcCode relCode freeCode (.exs φ) = ⟨(7 : V), quoteFormula funcCode relCode freeCode φ⟩ₖ := rfl
end FormulaEquations

/-- Quotation is structurally faithful for a fixed variable context whenever
the supplied symbol and free-variable code maps are injective. This is an
external syntax theorem, not a decoding assertion for arbitrary model sets. -/
theorem quoteFormula_injective (funcCode : ∀ k, L.Func k → V)
    (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V)
    (hFunc : ∀ k, Function.Injective (funcCode k))
    (hRel : ∀ k, Function.Injective (relCode k)) (hFree : Function.Injective freeCode)
    (n : ℕ) : Function.Injective (quoteFormula funcCode relCode freeCode : Semiformula L ξ n → V) := by
  intro φ
  induction φ using Semiformula.rec' with
  | @hverum n =>
    intro ψ h
    cases ψ <;> simp [quoteFormula, kpair_iff] at h
    rfl
  | @hfalsum n =>
    intro ψ h
    cases ψ <;> simp [quoteFormula, kpair_iff] at h
    rfl
  | @hrel n k r v =>
    intro ψ h
    cases ψ <;> simp [quoteFormula, kpair_iff] at h
    rename_i l s w
    obtain ⟨hArity, hSymbol, hArgs⟩ := h
    subst l
    have hRS := hRel k hSymbol
    subst s
    apply congrArg (Semiformula.rel r)
    funext i
    exact quoteTerm_injective funcCode freeCode hFunc hFree n
      (congrFun (quoteVector_injective k hArgs) i)
  | @hnrel n k r v =>
    intro ψ h
    cases ψ <;> simp [quoteFormula, kpair_iff] at h
    rename_i l s w
    obtain ⟨hArity, hSymbol, hArgs⟩ := h
    subst l
    have hRS := hRel k hSymbol
    subst s
    apply congrArg (Semiformula.nrel r)
    funext i
    exact quoteTerm_injective funcCode freeCode hFunc hFree n
      (congrFun (quoteVector_injective k hArgs) i)
  | @hand n φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> simp [quoteFormula, kpair_iff] at h
    exact congrArg₂ Semiformula.and (ihφ h.1) (ihψ h.2)
  | @hor n φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> simp [quoteFormula, kpair_iff] at h
    exact congrArg₂ Semiformula.or (ihφ h.1) (ihψ h.2)
  | @hall n φ ih =>
    intro ψ h
    cases ψ <;> simp [quoteFormula, kpair_iff] at h
    exact congrArg Semiformula.all (ih h)
  | @hexs n φ ih =>
    intro ψ h
    cases ψ <;> simp [quoteFormula, kpair_iff] at h
    exact congrArg Semiformula.exs (ih h)

/-- Every native pair is nonordinal, so these trees cannot be mistaken for
von Neumann natural-number codes. -/
theorem pair_not_isOrdinal (x y : V) : ¬ IsOrdinal ⟨x, y⟩ₖ := by
  intro hOrd
  letI := hOrd
  have hNe : IsNonempty ⟨x, y⟩ₖ := ⟨{x}, by simp [kpair]⟩
  have hEmpty : (∅ : V) ∈ ⟨x, y⟩ₖ := IsOrdinal.empty_mem_iff_nonempty.mpr hNe
  have hCases : (∅ : V) = {x} ∨ (∅ : V) = {x, y} := by simpa [kpair] using hEmpty
  rcases hCases with h | h
  · exact not_mem_empty (h.symm ▸ (show x ∈ ({x} : V) by simp))
  · exact not_mem_empty (h.symm ▸ (show x ∈ ({x, y} : V) by simp))

theorem quoteTerm_not_isOrdinal (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} (t : Semiterm L ξ n) : ¬ IsOrdinal (quoteTerm funcCode freeCode t) := by
  cases t <;> exact pair_not_isOrdinal _ _

theorem quoteFormula_not_isOrdinal (funcCode : ∀ k, L.Func k → V)
    (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V)
    {n : ℕ} (φ : Semiformula L ξ n) : ¬ IsOrdinal (quoteFormula funcCode relCode freeCode φ) := by
  cases φ <;> exact pair_not_isOrdinal _ _

/-- The set language has no function symbols. -/
noncomputable def setFuncCode : ∀ k, (ℒₛₑₜ).Func k → V := fun _ f ↦ Empty.elim f

/-- Equality and membership get distinct native symbol tags. -/
noncomputable def setRelCode : ∀ k, (ℒₛₑₜ).Rel k → V
  | _, .eq => 0
  | _, .mem => 1

noncomputable def quoteSetSemisentence {n : ℕ} (φ : Semisentence ℒₛₑₜ n) : V :=
  quoteFormula setFuncCode setRelCode Empty.elim φ

noncomputable def quoteSetSentence (σ : Sentence ℒₛₑₜ) : V := quoteSetSemisentence σ

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem setFuncCode_injective (k : ℕ) : Function.Injective (setFuncCode (V := V) k) := by
  intro f
  exact Empty.elim f

theorem setRelCode_injective (k : ℕ) : Function.Injective (setRelCode (V := V) k) := by
  intro r s h
  cases r <;> cases s <;> simp [setRelCode] at h ⊢

theorem quoteSetSemisentence_injective (n : ℕ) :
    Function.Injective (quoteSetSemisentence (V := V) : Semisentence ℒₛₑₜ n → V) :=
  quoteFormula_injective setFuncCode setRelCode Empty.elim setFuncCode_injective
    setRelCode_injective (by intro x; exact Empty.elim x) n

theorem quoteSetSentence_injective : Function.Injective (quoteSetSentence (V := V)) :=
  quoteSetSemisentence_injective 0

@[simp] theorem quoteSetSemisentence_verum (n : ℕ) :
    quoteSetSemisentence (⊤ : Semisentence ℒₛₑₜ n) = ⟨(2 : V), (∅ : V)⟩ₖ := rfl

@[simp] theorem quoteSetSemisentence_eq {n : ℕ} (i j : Fin n) :
    quoteSetSemisentence (Semiformula.rel Language.Set.Rel.eq ![.bvar i, .bvar j]) =
      ⟨(0 : V), ⟨(2 : V), ⟨(0 : V), quoteList
        [⟨(0 : V), ((i : ℕ) : V)⟩ₖ, ⟨(0 : V), ((j : ℕ) : V)⟩ₖ]⟩ₖ⟩ₖ⟩ₖ := by
  simp [quoteSetSemisentence, quoteFormula, setRelCode,
    quoteVector, List.ofFn_succ, quoteList, natCode]

@[simp] theorem quoteSetSemisentence_mem {n : ℕ} (i j : Fin n) :
    quoteSetSemisentence (Semiformula.rel Language.Set.Rel.mem ![.bvar i, .bvar j]) =
      ⟨(0 : V), ⟨(2 : V), ⟨(1 : V), quoteList
        [⟨(0 : V), ((i : ℕ) : V)⟩ₖ, ⟨(0 : V), ((j : ℕ) : V)⟩ₖ]⟩ₖ⟩ₖ⟩ₖ := by
  simp [quoteSetSemisentence, quoteFormula, setRelCode,
    quoteVector, List.ofFn_succ, quoteList, natCode]

theorem quoteSetSentence_not_isOrdinal (σ : Sentence ℒₛₑₜ) :
    ¬ IsOrdinal (quoteSetSentence (V := V) σ) := quoteFormula_not_isOrdinal _ _ _ σ

end LO.FirstOrder.SetTheory.SetSyntaxQuotation
