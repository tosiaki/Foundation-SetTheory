module

public import Foundation.FirstOrder.SetTheory.SetSentenceNames
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The five equality axioms of the pure set language. There are no
function symbols, and the only relation symbols are equality and membership. -/
def setEqualityAxioms : List (Sentence ℒₛₑₜ) :=
  [Theory.Eq.refl ℒₛₑₜ, Theory.Eq.symm ℒₛₑₜ, Theory.Eq.trans ℒₛₑₜ,
    Theory.Eq.relExt Language.Set.Rel.eq, Theory.Eq.relExt Language.Set.Rel.mem]

/-- The seven non-schema set-theoretic axioms shared by Z and ZF. -/
def setCoreAxioms : List (Sentence ℒₛₑₜ) :=
  [Axiom.empty, Axiom.extentionality, Axiom.pairing, Axiom.union,
    Axiom.power, Axiom.infinity, Axiom.foundation]

/-- The finite core only: separation and replacement schemas are not
included in this twelve-entry family. -/
def setFixedZFAxioms : List (Sentence ℒₛₑₜ) := setEqualityAxioms ++ setCoreAxioms

/-- Adding the single choice axiom gives the thirteen-entry ZFC core.
Recognizing its syntax does not assume the object-level axiom of choice. -/
def setFixedZFCAxioms : List (Sentence ℒₛₑₜ) := setFixedZFAxioms ++ [Axiom.choice]

theorem mem_setEqualityAxioms_iff (σ : Sentence ℒₛₑₜ) :
    σ ∈ setEqualityAxioms ↔ σ ∈ (𝗘𝗤 : Theory ℒₛₑₜ) := by
  constructor
  · intro h
    simp only [setEqualityAxioms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Theory.eqAxiom.refl
    · exact Theory.eqAxiom.symm
    · exact Theory.eqAxiom.trans
    · exact Theory.eqAxiom.relExt _
    · exact Theory.eqAxiom.relExt _
  · intro h
    cases h with
    | refl => simp [setEqualityAxioms]
    | symm => simp [setEqualityAxioms]
    | trans => simp [setEqualityAxioms]
    | funcExt f => exact Empty.elim f
    | relExt r => cases r <;> simp [setEqualityAxioms]

theorem mem_setFixedZFAxioms_iff (σ : Sentence ℒₛₑₜ) :
    σ ∈ setFixedZFAxioms ↔
      σ ∈ (𝗘𝗤 : Theory ℒₛₑₜ) ∨ σ ∈ setCoreAxioms := by
  simp only [setFixedZFAxioms, List.mem_append, mem_setEqualityAxioms_iff]

theorem mem_setFixedZFCAxioms_iff (σ : Sentence ℒₛₑₜ) :
    σ ∈ setFixedZFCAxioms ↔ σ ∈ setFixedZFAxioms ∨ σ = Axiom.choice := by
  simp [setFixedZFCAxioms]

theorem setCoreAxioms_subset_zf : ∀ σ ∈ setCoreAxioms, σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ) := by
  intro σ h
  simp only [setCoreAxioms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZermeloFraenkel.axiom_of_empty_set
  · exact ZermeloFraenkel.axiom_of_extentionality
  · exact ZermeloFraenkel.axiom_of_pairing
  · exact ZermeloFraenkel.axiom_of_union
  · exact ZermeloFraenkel.axiom_of_power_set
  · exact ZermeloFraenkel.axiom_of_infinity
  · exact ZermeloFraenkel.axiom_of_foundation

theorem setFixedZFAxioms_subset_zf : ∀ σ ∈ setFixedZFAxioms,
    σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ) := by
  intro σ h
  rcases (mem_setFixedZFAxioms_iff σ).mp h with hEq | hCore
  · exact ZermeloFraenkel.axiom_of_equality σ hEq
  · exact setCoreAxioms_subset_zf σ hCore

theorem setFixedZFCAxioms_subset_zfc : ∀ σ ∈ setFixedZFCAxioms,
    σ ∈ (𝗭𝗙𝗖 : Theory ℒₛₑₜ) := by
  intro σ h
  rcases (mem_setFixedZFCAxioms_iff σ).mp h with hZF | rfl
  · exact Or.inl (setFixedZFAxioms_subset_zf σ hZF)
  · exact Or.inr (by simp [AxiomOfChoice])

/-- A generic fixed formula for a finite external sentence family. Each
entry is formula-named; no native graph of an external map is postulated. -/
def IsInternalSetSentenceCodeFromList.dfn : List (Sentence ℒₛₑₜ) → Semisentence ℒₛₑₜ 1
  | [] => ⊥
  | σ :: S => setSentenceCodeName σ ⋎ IsInternalSetSentenceCodeFromList.dfn S

def IsInternalSetFixedZFAxiom.dfn : Semisentence ℒₛₑₜ 1 :=
  IsInternalSetSentenceCodeFromList.dfn setFixedZFAxioms

def IsInternalSetFixedZFCAxiom.dfn : Semisentence ℒₛₑₜ 1 :=
  IsInternalSetSentenceCodeFromList.dfn setFixedZFCAxioms

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Recognition of exactly the supplied finite family of quoted sentences.
This is not a recognizer for arbitrary native schema instances. -/
def IsInternalSetSentenceCodeFromList (S : List (Sentence ℒₛₑₜ)) (p : V) : Prop :=
  ∃ σ ∈ S, p = SetSyntaxQuotation.quoteSetSentence σ

instance IsInternalSetSentenceCodeFromList.defined (S : List (Sentence ℒₛₑₜ)) :
    ℒₛₑₜ-predicate[V] (IsInternalSetSentenceCodeFromList S)
      via IsInternalSetSentenceCodeFromList.dfn S := by
  refine ⟨fun v ↦ ?_⟩
  induction S with
  | nil => simp [IsInternalSetSentenceCodeFromList.dfn, IsInternalSetSentenceCodeFromList]
  | cons σ S ih =>
    simp [IsInternalSetSentenceCodeFromList.dfn, IsInternalSetSentenceCodeFromList,
      or_and_right, exists_or] at ih ⊢
    exact or_congr Iff.rfl ih

instance IsInternalSetSentenceCodeFromList.definable (S : List (Sentence ℒₛₑₜ)) :
    ℒₛₑₜ-predicate[V] (IsInternalSetSentenceCodeFromList S) :=
  (IsInternalSetSentenceCodeFromList.defined S).to_definable

theorem isInternalSetSentenceCodeFromList_quote_iff
    (S : List (Sentence ℒₛₑₜ)) (σ : Sentence ℒₛₑₜ) :
    IsInternalSetSentenceCodeFromList S (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      σ ∈ S := by
  simp [IsInternalSetSentenceCodeFromList, SetSyntaxQuotation.quoteSetSentence_injective.eq_iff]

def IsInternalSetFixedZFAxiom (p : V) : Prop :=
  IsInternalSetSentenceCodeFromList setFixedZFAxioms p

def IsInternalSetFixedZFCAxiom (p : V) : Prop :=
  IsInternalSetSentenceCodeFromList setFixedZFCAxioms p

instance IsInternalSetFixedZFAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFAxiom via IsInternalSetFixedZFAxiom.dfn :=
  IsInternalSetSentenceCodeFromList.defined setFixedZFAxioms

instance IsInternalSetFixedZFCAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFCAxiom via IsInternalSetFixedZFCAxiom.dfn :=
  IsInternalSetSentenceCodeFromList.defined setFixedZFCAxioms

instance IsInternalSetFixedZFAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetFixedZFAxiom :=
  IsInternalSetFixedZFAxiom.defined.to_definable

instance IsInternalSetFixedZFCAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetFixedZFCAxiom :=
  IsInternalSetFixedZFCAxiom.defined.to_definable

theorem isInternalSetFixedZFAxiom_quote_iff (σ : Sentence ℒₛₑₜ) :
    IsInternalSetFixedZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      σ ∈ setFixedZFAxioms :=
  isInternalSetSentenceCodeFromList_quote_iff _ σ

theorem isInternalSetFixedZFCAxiom_quote_iff (σ : Sentence ℒₛₑₜ) :
    IsInternalSetFixedZFCAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      σ ∈ setFixedZFCAxioms :=
  isInternalSetSentenceCodeFromList_quote_iff _ σ

theorem IsInternalSetFixedZFAxiom.of_equality {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ (𝗘𝗤 : Theory ℒₛₑₜ)) :
    IsInternalSetFixedZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (isInternalSetFixedZFAxiom_quote_iff σ).mpr ((mem_setFixedZFAxioms_iff σ).mpr (Or.inl hσ))

theorem IsInternalSetFixedZFAxiom.of_core {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ setCoreAxioms) :
    IsInternalSetFixedZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (isInternalSetFixedZFAxiom_quote_iff σ).mpr ((mem_setFixedZFAxioms_iff σ).mpr (Or.inr hσ))

theorem IsInternalSetFixedZFAxiom.to_zfc {p : V} (h : IsInternalSetFixedZFAxiom p) :
    IsInternalSetFixedZFCAxiom p := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact (isInternalSetFixedZFCAxiom_quote_iff σ).mpr ((mem_setFixedZFCAxioms_iff σ).mpr (Or.inl hσ))

theorem IsInternalSetFixedZFCAxiom.choice :
    IsInternalSetFixedZFCAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) Axiom.choice) :=
  (isInternalSetFixedZFCAxiom_quote_iff _).mpr
    ((mem_setFixedZFCAxioms_iff _).mpr (Or.inr rfl))

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsInternalSetSentenceCodeFromList.sentence {S : List (Sentence ℒₛₑₜ)} {p : V}
    (h : IsInternalSetSentenceCodeFromList S p) : IsInternalSetSentence p := by
  obtain ⟨σ, _hσ, rfl⟩ := h
  exact isInternalSetFormula_quoteSetSemisentence ∅ σ

theorem IsInternalSetFixedZFAxiom.sentence {p : V}
    (h : IsInternalSetFixedZFAxiom p) : IsInternalSetSentence p :=
  IsInternalSetSentenceCodeFromList.sentence h

theorem IsInternalSetFixedZFCAxiom.sentence {p : V}
    (h : IsInternalSetFixedZFCAxiom p) : IsInternalSetSentence p :=
  IsInternalSetSentenceCodeFromList.sentence h

end LO.FirstOrder.SetTheory
