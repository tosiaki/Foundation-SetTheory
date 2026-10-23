module

public import Foundation.FirstOrder.SetTheory.InternalAssignmentDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetBoundSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed name for the native bound-index map associated to a finite
external renaming template. Only this tuple, not the formula argument,
is constructed by external recursion. -/
def internalSetBoundRenamingMap.dfn {n m : ℕ} (σ : Fin n → Fin m) : Semisentence ℒₛₑₜ 1 :=
  quoteInternalAssignment.dfn
    (f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat m).name))”)
    (fun i ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))

/-- A fixed output-first formula for applying the bound renaming. The
native input p remains arbitrary, including nonstandard internal codes. -/
def internalSetBoundRename.dfn {n m : ℕ} (σ : Fin n → Fin m) : Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ e, !isEmpty e ∧ !internalSetSubstPackedAt.dfn q
    (!kpair.dfn (!isω) (!kpair.dfn (!((SetCodeExpr.nat m).name))
      (!kpair.dfn (!(internalSetBoundRenamingMap.dfn σ)) (!internalSetFreeIdentityMap.dfn)))) e p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The actual native finite tuple graph, not merely its external code. -/
noncomputable def internalSetBoundRenamingMap {n m : ℕ} (σ : Fin n → Fin m) : V :=
  quoteInternalBoundSubstitution SetSyntaxQuotation.natCode (ω : V)
    (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m))

instance internalSetBoundRenamingMap.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₀[V] (internalSetBoundRenamingMap σ : V) via internalSetBoundRenamingMap.dfn σ := by
  letI : ℒₛₑₜ-function₀[V] (internalSetTerms (ω : V) (m : V))
      via (f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat m).name))”) :=
    ⟨fun v ↦ by simp⟩
  have h := quoteInternalAssignment.defined (internalSetTerms (ω : V) (m : V))
    (f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat m).name))”)
    (fun i : Fin n ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))
  simpa [internalSetBoundRenamingMap.dfn, internalSetBoundRenamingMap,
    quoteInternalBoundSubstitution, SetCodeExpr.value, internalSetBvar] using h

theorem internalSetBoundRenamingMap_mem_function {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetBoundRenamingMap σ : V) ∈ internalSetTerms (ω : V) (m : V) ^ (n : V) :=
  quoteInternalBoundSubstitution_mem_function SetSyntaxQuotation.natCode ofNat_mem_ω _

theorem internalSetBoundRenamingMap_value {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    (internalSetBoundRenamingMap σ : V) ‘ ((i : ℕ) : V) = internalSetBvar ((σ i).val : V) := by
  simpa only [quoteSetTerm_bvar] using
    quoteInternalBoundSubstitution_value SetSyntaxQuotation.natCode ofNat_mem_ω
      (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m)) i

/-- The same free identity graph is typed in every native natural bound
context, not just the zero context used in its original construction. -/
theorem internalSetFreeIdentityMap_mem_function_context {M : V} (hM : M ∈ (ω : V)) :
    (internalSetFreeIdentityMap : V) ∈ internalSetTerms (ω : V) M ^ (ω : V) := by
  apply mem_function_of_mem_function_of_subset internalSetFreeIdentityMap_mem_function
  intro t ht
  rcases (mem_internalSetTerms.mp ht).2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
  · exact mem_internalSetTerms.mpr (isInternalSetTerm_fvar_iff.mpr ⟨hM, hx⟩)

theorem internalSetBoundRenamingMap_certificate {n m : ℕ} (σ : Fin n → Fin m) :
    IsInternalSetRewQuotation (ω : V) (ω : V) (m : V)
      SetSyntaxQuotation.natCode SetSyntaxQuotation.natCode
      (Rew.subst (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m)))
      (internalSetBoundRenamingMap σ) internalSetFreeIdentityMap := by
  refine ⟨ofNat_mem_ω, internalSetBoundRenamingMap_mem_function σ,
    internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m), ?_, ?_⟩
  · intro i
    simpa only [Rew.subst_bvar, quoteSetTerm_bvar] using internalSetBoundRenamingMap_value σ i
  · intro x
    change (internalSetFreeIdentityMap : V) ‘ (x : V) = _
    rw [internalSetFreeIdentityMap_value (ofNat_mem_ω x), Rew.subst_fvar, quoteSetTerm_fvar]
    rfl

variable [V ⊧ₘ* 𝗭𝗙]

/-- Apply a fixed bound-index renaming template to an arbitrary native
formula. Free natural-number names are left unchanged. -/
noncomputable def internalSetBoundRename {n m : ℕ} (σ : Fin n → Fin m) (p : V) : V :=
  internalSetSubst (ω : V) (m : V) (internalSetBoundRenamingMap σ) internalSetFreeIdentityMap p

instance internalSetBoundRename.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetBoundRename σ : V → V) via internalSetBoundRename.dfn σ :=
  ⟨fun v ↦ by
    simp [internalSetBoundRename.dfn, internalSetBoundRename, internalSetSubst,
      internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetBoundRename.definable {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetBoundRename σ : V → V) :=
  (internalSetBoundRename.defined σ).to_definable

theorem IsInternalSetFormula.boundRename {n m : ℕ} {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) (σ : Fin n → Fin m) :
    IsInternalSetFormula (ω : V) (m : V) (internalSetBoundRename σ p) :=
  hp.subst (ofNat_mem_ω m) (internalSetBoundRenamingMap_mem_function σ)
    (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m))

/-- Literal agreement with external bound substitution, preserving all
free names. This quotation bridge does not restrict the native operation
to externally standard formula trees. -/
theorem internalSetBoundRename_quoteFormula {n m : ℕ} (σ : Fin n → Fin m)
    (φ : SyntacticSemiformula ℒₛₑₜ n) :
    internalSetBoundRename σ
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode
          (Rew.subst (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m)) ▹ φ) :=
  internalSetSubst_quoteFormula _ _ _ (ofNat_mem_ω m) (internalSetBoundRenamingMap_certificate σ) φ

end LO.FirstOrder.SetTheory
