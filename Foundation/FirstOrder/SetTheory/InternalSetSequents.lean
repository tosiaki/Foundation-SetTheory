module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.InternalFiniteDefinitions
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Native formulas with no bound variables and internally natural free
names. Open here means that free names are permitted, not quantifier-free. -/
def IsInternalSetOpenFormula {V : Type*} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (p : V) : Prop :=
  IsInternalSetFormula (ω : V) (0 : V) p

def IsInternalSetOpenFormula.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ e, !isEmpty e ∧ !IsInternalSetFormula.dfn (!isω) e p”

/-- A native sequent is an internally finite set of open formula codes.
The finite-set representation makes contraction implicit. -/
def IsInternalSetSequent {V : Type*} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (Γ : V) : Prop :=
  IsFinite Γ ∧ ∀ p ∈ Γ, IsInternalSetOpenFormula p

def IsInternalSetSequent.dfn : Semisentence ℒₛₑₜ 1 := f“Γ.
  !IsFinite.dfn Γ ∧ ∀ p ∈ Γ, !IsInternalSetOpenFormula.dfn p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsInternalSetOpenFormula.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetOpenFormula := by
  unfold IsInternalSetOpenFormula
  definability

instance IsInternalSetOpenFormula.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetOpenFormula via IsInternalSetOpenFormula.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetOpenFormula.dfn, IsInternalSetOpenFormula, zero_def]⟩

instance IsInternalSetSequent.definable : ℒₛₑₜ-predicate[V] IsInternalSetSequent := by
  unfold IsInternalSetSequent
  definability

instance IsInternalSetSequent.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSequent via IsInternalSetSequent.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetSequent.dfn, IsInternalSetSequent]⟩

@[simp] theorem isInternalSetSequent_empty : IsInternalSetSequent (∅ : V) :=
  ⟨IsFinite.of_mem_ω zero_mem_ω, fun _ hp ↦ (not_mem_empty hp).elim⟩

theorem IsInternalSetSequent.insert {Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) : IsInternalSetSequent (insert p Γ) := by
  refine ⟨?_, ?_⟩
  · simpa only [insert_def] using (IsFinite.singleton p).union hΓ.1
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hΓ.2 q hq

theorem IsInternalSetSequent.subset {Γ Δ : V} (hΓ : IsInternalSetSequent Γ)
    (hΔΓ : Δ ⊆ Γ) : IsInternalSetSequent Δ :=
  ⟨IsFinite.of_subset hΔΓ hΓ.1, fun p hp ↦ hΓ.2 p (hΔΓ p hp)⟩

theorem IsInternalSetSequent.union {Γ Δ : V} (hΓ : IsInternalSetSequent Γ)
    (hΔ : IsInternalSetSequent Δ) : IsInternalSetSequent (Γ ∪ Δ) := by
  refine ⟨hΓ.1.union hΔ.1, ?_⟩
  intro p hp
  exact (mem_union_iff.mp hp).elim (hΓ.2 p) (hΔ.2 p)

/-- Native quotation of an external finite sequent. Only this bridge uses
external finite syntax; the native sequent predicate allows all internally
finite sequents in nonstandard models as well. -/
noncomputable def quoteInternalSetSequent (Γ : Finset (SyntacticFormula ℒₛₑₜ)) : V :=
  quoteInternalFiniteSet
    (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode) Γ

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_quoteInternalSetSequent {Γ : Finset (SyntacticFormula ℒₛₑₜ)} {p : V} :
    p ∈ quoteInternalSetSequent (V := V) Γ ↔ ∃ φ ∈ Γ,
      p = SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ :=
  mem_quoteInternalFiniteSet

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem quoteInternalSetSequent_empty :
    quoteInternalSetSequent (∅ : Finset (SyntacticFormula ℒₛₑₜ)) = (∅ : V) :=
  quoteInternalFiniteSet_empty _

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem quoteInternalSetSequent_insert (φ : SyntacticFormula ℒₛₑₜ)
    (Γ : Finset (SyntacticFormula ℒₛₑₜ)) :
    quoteInternalSetSequent (V := V) (insert φ Γ) =
      insert (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) (quoteInternalSetSequent Γ) :=
  quoteInternalFiniteSet_insert _ _ _

omit [V ⊧ₘ* 𝗭𝗙] in
theorem quoteInternalSetSequent_union (Γ Δ : Finset (SyntacticFormula ℒₛₑₜ)) :
    quoteInternalSetSequent (V := V) (Γ ∪ Δ) = quoteInternalSetSequent Γ ∪ quoteInternalSetSequent Δ :=
  quoteInternalFiniteSet_union _ _ _

theorem quoteInternalSetSequent_isSequent (Γ : Finset (SyntacticFormula ℒₛₑₜ)) :
    IsInternalSetSequent (quoteInternalSetSequent (V := V) Γ) := by
  refine ⟨quoteInternalFiniteSet_isFinite _ _, ?_⟩
  intro p hp
  obtain ⟨φ, _hφ, rfl⟩ := mem_quoteInternalSetSequent.mp hp
  exact IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode
    (fun i ↦ ofNat_mem_ω i) φ

end LO.FirstOrder.SetTheory
