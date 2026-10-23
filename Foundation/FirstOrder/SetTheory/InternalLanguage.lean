module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native language data is a pair of omega-indexed families of sets:
the function symbols and the relation symbols of each finite arity.
Symbols are arbitrary internal sets, not necessarily natural numbers. -/
def IsInternalLanguage (L : V) : Prop :=
  L = ⟨kpair.π₁ L, kpair.π₂ L⟩ₖ ∧
    IsFunction (kpair.π₁ L) ∧ domain (kpair.π₁ L) = ω ∧
    IsFunction (kpair.π₂ L) ∧ domain (kpair.π₂ L) = ω

instance IsInternalLanguage.definable : ℒₛₑₜ-predicate[V] IsInternalLanguage := by
  unfold IsInternalLanguage
  definability

/-- Arity-tagged function symbols of an internal language. Arity tags
distinguish occurrences even when the same set names several symbols. -/
noncomputable def internalFunctionSymbols (L : V) : V :=
  {p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₁ L);
    kpair.π₂ p ∈ (kpair.π₁ L) ‘ (kpair.π₁ p)}

/-- Arity-tagged relation symbols of an internal language. -/
noncomputable def internalRelationSymbols (L : V) : V :=
  {p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₂ L);
    kpair.π₂ p ∈ (kpair.π₂ L) ‘ (kpair.π₁ p)}

instance internalFunctionSymbols.definable : ℒₛₑₜ-function₁[V] internalFunctionSymbols := by
  have hd : ℒₛₑₜ-relation[V] (fun S L ↦ ∀ p,
      p ∈ S ↔ p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₁ L) ∧
        kpair.π₂ p ∈ (kpair.π₁ L) ‘ (kpair.π₁ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalFunctionSymbols (v 1) ↔ _
  simp only [mem_ext_iff, internalFunctionSymbols, mem_sep_iff]

instance internalRelationSymbols.definable : ℒₛₑₜ-function₁[V] internalRelationSymbols := by
  have hd : ℒₛₑₜ-relation[V] (fun S L ↦ ∀ p,
      p ∈ S ↔ p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₂ L) ∧
        kpair.π₂ p ∈ (kpair.π₂ L) ‘ (kpair.π₁ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalRelationSymbols (v 1) ↔ _
  simp only [mem_ext_iff, internalRelationSymbols, mem_sep_iff]

/-- A native set-sized structure is a carrier together with two internal
interpretation functions. An n-ary function symbol denotes a function
A^n -> A, and an n-ary relation symbol denotes a subset of A^n.
The nonempty-carrier condition matches ordinary first-order models. -/
def IsInternalStructure (L M : V) : Prop :=
  IsInternalLanguage L ∧
    M = ⟨kpair.π₁ M, ⟨kpair.π₁ (kpair.π₂ M), kpair.π₂ (kpair.π₂ M)⟩ₖ⟩ₖ ∧
    IsNonempty (kpair.π₁ M) ∧
    IsFunction (kpair.π₁ (kpair.π₂ M)) ∧
    domain (kpair.π₁ (kpair.π₂ M)) = internalFunctionSymbols L ∧
    (∀ p ∈ internalFunctionSymbols L,
      (kpair.π₁ (kpair.π₂ M)) ‘ p ∈ (kpair.π₁ M) ^ ((kpair.π₁ M) ^ (kpair.π₁ p))) ∧
    IsFunction (kpair.π₂ (kpair.π₂ M)) ∧
    domain (kpair.π₂ (kpair.π₂ M)) = internalRelationSymbols L ∧
    ∀ p ∈ internalRelationSymbols L,
      (kpair.π₂ (kpair.π₂ M)) ‘ p ⊆ (kpair.π₁ M) ^ (kpair.π₁ p)

instance IsInternalStructure.definable : ℒₛₑₜ-relation[V] IsInternalStructure := by
  unfold IsInternalStructure
  definability

/-- A native finite assignment is a function with the specified domain.
This is set-coded data; an arbitrary external Lean tuple is not silently
assumed to be such an internal function. -/
def IsInternalAssignment (A n v : V) : Prop := n ∈ (ω : V) ∧ v ∈ A ^ n

instance IsInternalAssignment.definable : ℒₛₑₜ-relation₃[V] IsInternalAssignment := by
  unfold IsInternalAssignment
  definability

theorem IsInternalStructure.language {L M : V} (h : IsInternalStructure L M) :
    IsInternalLanguage L := h.1

theorem IsInternalStructure.carrier_nonempty {L M : V} (h : IsInternalStructure L M) :
    IsNonempty (kpair.π₁ M) := h.2.2.1

theorem IsInternalAssignment.isFunction {A n v : V} (h : IsInternalAssignment A n v) :
    IsFunction v := IsFunction.of_mem h.2

theorem IsInternalAssignment.domain_eq {A n v : V} (h : IsInternalAssignment A n v) :
    domain v = n := domain_eq_of_mem_function h.2

end LO.FirstOrder.SetTheory

