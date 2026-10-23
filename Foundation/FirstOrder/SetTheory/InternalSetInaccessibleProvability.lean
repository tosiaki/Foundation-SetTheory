module

public import Foundation.FirstOrder.SetTheory.InternalSetTheoryExtensions
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation
public import Foundation.FirstOrder.SetTheory.InaccessibleExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory

def internalSetZFIAxioms.dfn : Semisentence ℒₛₑₜ 1 :=
  internalSetTheoryExtension.namedDfn internalSetZFAxioms.dfn Axiom.existsInaccessible

def internalSetZFCIAxioms.dfn : Semisentence ℒₛₑₜ 1 :=
  internalSetTheoryExtension.namedDfn internalSetZFCAxioms.dfn Axiom.existsInaccessible

/-- Concrete provability predicates for the two inaccessible extensions.
The extra axiom is a named syntax code, not an assumption that the ambient
model has an inaccessible cardinal or satisfies choice. -/
def InternalSetZFIProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFIAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

def InternalSetZFCIProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFCIAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

/-- These closed consistency sentences exclude an empty-sequent proof.
They are not identified here with operator-consistency at falsum. -/
def setZFIConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFIAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

def setZFCIConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFCIAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetZFIAxioms : V :=
  internalSetTheoryExtension Axiom.existsInaccessible (internalSetZFAxioms : V)

noncomputable def internalSetZFCIAxioms : V :=
  internalSetTheoryExtension Axiom.existsInaccessible (internalSetZFCAxioms : V)

instance internalSetZFIAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFIAxioms : V) via internalSetZFIAxioms.dfn :=
  internalSetTheoryExtension.named_defined internalSetZFAxioms.dfn
    Axiom.existsInaccessible (internalSetZFAxioms : V)

instance internalSetZFCIAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFCIAxioms : V) via internalSetZFCIAxioms.dfn :=
  internalSetTheoryExtension.named_defined internalSetZFCAxioms.dfn
    Axiom.existsInaccessible (internalSetZFCAxioms : V)

instance internalSetZFIAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFIAxioms : V) :=
  internalSetZFIAxioms.defined.to_definable

instance internalSetZFCIAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFCIAxioms : V) :=
  internalSetZFCIAxioms.defined.to_definable

@[simp] theorem mem_internalSetZFIAxioms {p : V} :
    p ∈ (internalSetZFIAxioms : V) ↔
      p = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨ IsInternalSetZFAxiom p := by
  simp only [internalSetZFIAxioms, mem_internalSetTheoryExtension, mem_internalSetZFAxioms]

@[simp] theorem mem_internalSetZFCIAxioms {p : V} :
    p ∈ (internalSetZFCIAxioms : V) ↔
      p = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨ IsInternalSetZFCAxiom p := by
  simp only [internalSetZFCIAxioms, mem_internalSetTheoryExtension, mem_internalSetZFCAxioms]

theorem internalSetZFAxioms_subset_internalSetZFIAxioms :
    (internalSetZFAxioms : V) ⊆ internalSetZFIAxioms :=
  subset_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFAxioms

theorem internalSetZFCAxioms_subset_internalSetZFCIAxioms :
    (internalSetZFCAxioms : V) ⊆ internalSetZFCIAxioms :=
  subset_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFCAxioms

theorem internalSetZFIAxioms_subset_internalSetZFCIAxioms :
    (internalSetZFIAxioms : V) ⊆ internalSetZFCIAxioms :=
  internalSetTheoryExtension_mono Axiom.existsInaccessible
    internalSetZFAxioms_subset_internalSetZFCAxioms

theorem internalSetZFIAxioms_sentences :
    ∀ p ∈ (internalSetZFIAxioms : V), IsInternalSetSentence p :=
  internalSetTheoryExtension_sentences Axiom.existsInaccessible internalSetZFAxioms_sentences

theorem internalSetZFCIAxioms_sentences :
    ∀ p ∈ (internalSetZFCIAxioms : V), IsInternalSetSentence p :=
  internalSetTheoryExtension_sentences Axiom.existsInaccessible internalSetZFCAxioms_sentences

theorem internalSetZFIAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFIAxioms : V) ⊆ cumulativeHierarchy (ω : V) :=
  fun p hp ↦ (internalSetZFIAxioms_sentences p hp).mem_cumulativeHierarchy_omega

theorem internalSetZFCIAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFCIAxioms : V) ⊆ cumulativeHierarchy (ω : V) :=
  fun p hp ↦ (internalSetZFCIAxioms_sentences p hp).mem_cumulativeHierarchy_omega

/-- Only forward external axiom inclusion is used; no standardness of
all native schema witnesses is inferred. -/
theorem quoteSetSentence_mem_internalSetZFIAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ ZermeloFraenkelInaccessible) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFIAxioms : V) := by
  rcases hσ with hZF | hI
  · exact internalSetZFAxioms_subset_internalSetZFIAxioms _
      (quoteSetSentence_mem_internalSetZFAxioms hZF)
  · have hEq : σ = Axiom.existsInaccessible := by
      simpa [InaccessibleCardinalExistence] using hI
    subst σ
    exact quote_mem_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFAxioms

theorem quoteSetSentence_mem_internalSetZFCIAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ ZermeloFraenkelChoiceInaccessible) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFCIAxioms : V) := by
  rcases hσ with hZFC | hI
  · exact internalSetZFCAxioms_subset_internalSetZFCIAxioms _
      (quoteSetSentence_mem_internalSetZFCAxioms hZFC)
  · have hEq : σ = Axiom.existsInaccessible := by
      simpa [InaccessibleCardinalExistence] using hI
    subst σ
    exact quote_mem_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFCAxioms

def InternalSetZFIProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFIAxioms : V) ({p} : V)

def InternalSetZFCIProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFCIAxioms : V) ({p} : V)

instance InternalSetZFIProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFIProvable via InternalSetZFIProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFIProvable.dfn, InternalSetZFIProvable]⟩

instance InternalSetZFCIProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCIProvable via InternalSetZFCIProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFCIProvable.dfn, InternalSetZFCIProvable]⟩

instance InternalSetZFIProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFIProvable :=
  InternalSetZFIProvable.defined.to_definable

instance InternalSetZFCIProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFCIProvable :=
  InternalSetZFCIProvable.defined.to_definable

@[simp] theorem models_setZFIConsistency_iff :
    V ⊧ₘ setZFIConsistency ↔ InternalSetTaitConsistent (internalSetZFIAxioms : V) := by
  simp [setZFIConsistency, models_iff]

@[simp] theorem models_setZFCIConsistency_iff :
    V ⊧ₘ setZFCIConsistency ↔ InternalSetTaitConsistent (internalSetZFCIAxioms : V) := by
  simp [setZFCIConsistency, models_iff]

theorem InternalSetZFProvable.to_zfi {p : V} (hp : InternalSetZFProvable p) :
    InternalSetZFIProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFAxioms_subset_internalSetZFIAxioms

theorem InternalSetZFCProvable.to_zfci {p : V} (hp : InternalSetZFCProvable p) :
    InternalSetZFCIProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFCAxioms_subset_internalSetZFCIAxioms

theorem InternalSetZFIProvable.to_zfci {p : V} (hp : InternalSetZFIProvable p) :
    InternalSetZFCIProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFIAxioms_subset_internalSetZFCIAxioms

theorem models_setZFConsistency_of_models_setZFIConsistency
    (h : V ⊧ₘ setZFIConsistency) : V ⊧ₘ setZFConsistency :=
  models_setZFConsistency_iff.mpr
    ((models_setZFIConsistency_iff.mp h).anti internalSetZFAxioms_subset_internalSetZFIAxioms)

theorem models_setZFCConsistency_of_models_setZFCIConsistency
    (h : V ⊧ₘ setZFCIConsistency) : V ⊧ₘ setZFCConsistency :=
  models_setZFCConsistency_iff.mpr
    ((models_setZFCIConsistency_iff.mp h).anti internalSetZFCAxioms_subset_internalSetZFCIAxioms)

theorem models_setZFIConsistency_of_models_setZFCIConsistency
    (h : V ⊧ₘ setZFCIConsistency) : V ⊧ₘ setZFIConsistency :=
  models_setZFIConsistency_iff.mpr
    ((models_setZFCIConsistency_iff.mp h).anti internalSetZFIAxioms_subset_internalSetZFCIAxioms)

end LO.FirstOrder.SetTheory
