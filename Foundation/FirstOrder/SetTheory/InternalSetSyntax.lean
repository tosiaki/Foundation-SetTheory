module

public import Foundation.FirstOrder.SetTheory.SetSyntaxQuotation
public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native set-language variables. Their indices and free-variable names
are internal sets, not external Lean syntax objects. -/
noncomputable def internalSetBvar (i : V) : V := ⟨(0 : V), i⟩ₖ
noncomputable def internalSetFvar (x : V) : V := ⟨(1 : V), x⟩ₖ

instance internalSetBvar.definable : ℒₛₑₜ-function₁[V] internalSetBvar := by
  unfold internalSetBvar
  definability
instance internalSetFvar.definable : ℒₛₑₜ-function₁[V] internalSetFvar := by
  unfold internalSetFvar
  definability

@[simp] theorem internalSetBvar_inj {i j : V} : internalSetBvar i = internalSetBvar j ↔ i = j := by
  simp only [internalSetBvar, kpair_iff, true_and]
@[simp] theorem internalSetFvar_inj {x y : V} : internalSetFvar x = internalSetFvar y ↔ x = y := by
  simp only [internalSetFvar, kpair_iff, true_and]
@[simp] theorem internalSetBvar_ne_fvar (i x : V) : internalSetBvar i ≠ internalSetFvar x := by
  simp [internalSetBvar, internalSetFvar, kpair_iff]
@[simp] theorem internalSetFvar_ne_bvar (x i : V) : internalSetFvar x ≠ internalSetBvar i := by
  exact (internalSetBvar_ne_fvar i x).symm

/-- Uniform native term grammar, including nonstandard finite contexts.
The pure set language has no function-symbol terms. -/
def IsInternalSetTerm (X n t : V) : Prop :=
  n ∈ (ω : V) ∧ ((∃ i ∈ n, t = internalSetBvar i) ∨ ∃ x ∈ X, t = internalSetFvar x)

instance IsInternalSetTerm.definable : ℒₛₑₜ-relation₃[V] IsInternalSetTerm := by
  unfold IsInternalSetTerm
  definability

@[simp] theorem isInternalSetTerm_bvar_iff {X n i : V} :
    IsInternalSetTerm X n (internalSetBvar i) ↔ n ∈ (ω : V) ∧ i ∈ n := by
  simp [IsInternalSetTerm]
@[simp] theorem isInternalSetTerm_fvar_iff {X n x : V} :
    IsInternalSetTerm X n (internalSetFvar x) ↔ n ∈ (ω : V) ∧ x ∈ X := by
  simp [IsInternalSetTerm]

/-- Atomic codes match the quotation's arity-two, two-term native list.
Relation tag 0 is equality and tag 1 is membership; polarity has its own tag. -/
noncomputable def internalSetRel (r t u : V) : V :=
  ⟨(0 : V), ⟨(2 : V), ⟨r, ⟨t, ⟨u, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ
noncomputable def internalSetNRel (r t u : V) : V :=
  ⟨(1 : V), ⟨(2 : V), ⟨r, ⟨t, ⟨u, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ

instance internalSetRel.definable : ℒₛₑₜ-function₃[V] internalSetRel := by
  unfold internalSetRel
  definability
instance internalSetNRel.definable : ℒₛₑₜ-function₃[V] internalSetNRel := by
  unfold internalSetNRel
  definability

noncomputable def internalSetEq (t u : V) : V := internalSetRel 0 t u
noncomputable def internalSetMem (t u : V) : V := internalSetRel 1 t u
noncomputable def internalSetNe (t u : V) : V := internalSetNRel 0 t u
noncomputable def internalSetNotMem (t u : V) : V := internalSetNRel 1 t u

instance internalSetEq.definable : ℒₛₑₜ-function₂[V] internalSetEq := by unfold internalSetEq; definability
instance internalSetMem.definable : ℒₛₑₜ-function₂[V] internalSetMem := by unfold internalSetMem; definability
instance internalSetNe.definable : ℒₛₑₜ-function₂[V] internalSetNe := by unfold internalSetNe; definability
instance internalSetNotMem.definable : ℒₛₑₜ-function₂[V] internalSetNotMem := by unfold internalSetNotMem; definability

noncomputable def internalSetVerum : V := ⟨(2 : V), (∅ : V)⟩ₖ
noncomputable def internalSetFalsum : V := ⟨(3 : V), (∅ : V)⟩ₖ
noncomputable def internalSetAnd (p q : V) : V := ⟨(4 : V), ⟨p, q⟩ₖ⟩ₖ
noncomputable def internalSetOr (p q : V) : V := ⟨(5 : V), ⟨p, q⟩ₖ⟩ₖ
noncomputable def internalSetAll (p : V) : V := ⟨(6 : V), p⟩ₖ
noncomputable def internalSetExs (p : V) : V := ⟨(7 : V), p⟩ₖ

instance internalSetVerum.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetVerum : V) := by unfold internalSetVerum; definability
instance internalSetFalsum.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFalsum : V) := by unfold internalSetFalsum; definability
instance internalSetAnd.definable : ℒₛₑₜ-function₂[V] internalSetAnd := by unfold internalSetAnd; definability
instance internalSetOr.definable : ℒₛₑₜ-function₂[V] internalSetOr := by unfold internalSetOr; definability
instance internalSetAll.definable : ℒₛₑₜ-function₁[V] internalSetAll := by unfold internalSetAll; definability
instance internalSetExs.definable : ℒₛₑₜ-function₁[V] internalSetExs := by unfold internalSetExs; definability

section Quotation
variable {ξ : Type*} (freeCode : ξ → V)

@[simp] theorem quoteSetTerm_bvar {n : ℕ} (i : Fin n) :
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (.bvar i) =
      internalSetBvar ((i : ℕ) : V) := rfl
@[simp] theorem quoteSetTerm_fvar {n : ℕ} (x : ξ) :
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (.fvar x : Semiterm ℒₛₑₜ ξ n) =
      internalSetFvar (freeCode x) := rfl

private theorem natCast_mem_of_lt {i n : ℕ} (hi : i < n) : (i : V) ∈ (n : V) := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    change (i : V) ∈ succ (n : V)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
    · exact mem_succ_iff.mpr (Or.inr (ih hi))
    · exact mem_succ_self _

theorem IsInternalSetTerm.quoteTerm {X : V} (hFree : ∀ x, freeCode x ∈ X)
    {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    IsInternalSetTerm X (n : V)
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) := by
  cases t with
  | bvar i => exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n, natCast_mem_of_lt i.isLt⟩
  | fvar x => exact isInternalSetTerm_fvar_iff.mpr ⟨ofNat_mem_ω n, hFree x⟩
  | func f _ => exact Empty.elim f

@[simp] theorem quoteSetFormula_rel {n : ℕ} (r : (ℒₛₑₜ).Rel 2)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode
      (.rel r v) = internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 0))
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 1)) := by
  simp [SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.quoteVector, List.ofFn_succ,
    SetSyntaxQuotation.quoteList, SetSyntaxQuotation.natCode, internalSetRel]

@[simp] theorem quoteSetFormula_nrel {n : ℕ} (r : (ℒₛₑₜ).Rel 2)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode
      (.nrel r v) = internalSetNRel (SetSyntaxQuotation.setRelCode 2 r)
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 0))
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 1)) := by
  simp [SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.quoteVector, List.ofFn_succ,
    SetSyntaxQuotation.quoteList, SetSyntaxQuotation.natCode, internalSetNRel]

@[simp] theorem quoteSetFormula_verum (n : ℕ) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode
      (⊤ : Semiformula ℒₛₑₜ ξ n) = (internalSetVerum : V) := rfl
@[simp] theorem quoteSetFormula_falsum (n : ℕ) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode
      (⊥ : Semiformula ℒₛₑₜ ξ n) = (internalSetFalsum : V) := rfl
@[simp] theorem quoteSetFormula_and {n : ℕ} (p q : Semiformula ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode (p ⋏ q) =
      internalSetAnd
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode p)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode q) := rfl
@[simp] theorem quoteSetFormula_or {n : ℕ} (p q : Semiformula ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode (p ⋎ q) =
      internalSetOr
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode p)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode q) := rfl
@[simp] theorem quoteSetFormula_all {n : ℕ} (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode (∀⁰ p) =
      internalSetAll
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode p) := rfl
@[simp] theorem quoteSetFormula_exs {n : ℕ} (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode (∃⁰ p) =
      internalSetExs
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode freeCode p) := rfl
end Quotation

section RankBounds
variable [V ⊧ₘ* 𝗭𝗙]

/-- Generic native-pair rank bounds, reusable beyond syntax. -/
theorem rank_lt_kpair_left (x y : V) : rank x ∈ rank ⟨x, y⟩ₖ := by
  have hInner : rank x ∈ rank ({x} : V) := rank_lt_of_mem (by simp)
  have hOuter : rank ({x} : V) ∈ rank ⟨x, y⟩ₖ := rank_lt_of_mem (by simp [kpair])
  exact (rank_isOrdinal ⟨x, y⟩ₖ).transitive _ hOuter _ hInner

theorem rank_lt_kpair_right (x y : V) : rank y ∈ rank ⟨x, y⟩ₖ := by
  have hInner : rank y ∈ rank ({x, y} : V) := rank_lt_of_mem (by simp)
  have hOuter : rank ({x, y} : V) ∈ rank ⟨x, y⟩ₖ := rank_lt_of_mem (by simp [kpair])
  exact (rank_isOrdinal ⟨x, y⟩ₖ).transitive _ hOuter _ hInner

theorem rank_lt_internalSetAnd_left (p q : V) : rank p ∈ rank (internalSetAnd p q) :=
  (rank_isOrdinal (internalSetAnd p q)).transitive _ (rank_lt_kpair_right _ _) _ (rank_lt_kpair_left p q)
theorem rank_lt_internalSetAnd_right (p q : V) : rank q ∈ rank (internalSetAnd p q) :=
  (rank_isOrdinal (internalSetAnd p q)).transitive _ (rank_lt_kpair_right _ _) _ (rank_lt_kpair_right p q)
theorem rank_lt_internalSetOr_left (p q : V) : rank p ∈ rank (internalSetOr p q) :=
  (rank_isOrdinal (internalSetOr p q)).transitive _ (rank_lt_kpair_right _ _) _ (rank_lt_kpair_left p q)
theorem rank_lt_internalSetOr_right (p q : V) : rank q ∈ rank (internalSetOr p q) :=
  (rank_isOrdinal (internalSetOr p q)).transitive _ (rank_lt_kpair_right _ _) _ (rank_lt_kpair_right p q)
theorem rank_lt_internalSetAll (p : V) : rank p ∈ rank (internalSetAll p) := rank_lt_kpair_right _ _
theorem rank_lt_internalSetExs (p : V) : rank p ∈ rank (internalSetExs p) := rank_lt_kpair_right _ _
end RankBounds

end LO.FirstOrder.SetTheory
