module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaTemplate
public import Foundation.FirstOrder.SetTheory.InternalSetFixedAxioms
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact separation matrix, before closing its free natural names. -/
def separationTemplate : InternalSetFormulaTemplate 1 0 :=
  .all (.exs (.all (.iff (.rel .mem 0 1)
    (.and (.rel .mem 0 2) (.hole ![0])))))

/-- Exact replacement matrix. In particular the functionality premise
is global (∀ x, ∃! y), as in Axiom.replacementSchema, not restricted to X. -/
def replacementTemplate : InternalSetFormulaTemplate 2 0 :=
  .imp
    (.all (.exs (.and (.hole ![1, 0])
      (.all (.imp (.hole ![2, 0]) (.rel .eq 0 1))))))
    (.all (.exs (.all (.iff (.rel .mem 0 1)
      (.exs (.and (.rel .mem 0 3) (.hole ![0, 1])))))))

def internalSetSeparationMatrix.dfn : Semisentence ℒₛₑₜ 2 := separationTemplate.dfn
def internalSetReplacementMatrix.dfn : Semisentence ℒₛₑₜ 2 := replacementTemplate.dfn

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetSeparationMatrix (p : V) : V := separationTemplate.nativeValue p
noncomputable def internalSetReplacementMatrix (p : V) : V := replacementTemplate.nativeValue p

instance internalSetSeparationMatrix.defined :
    ℒₛₑₜ-function₁[V] internalSetSeparationMatrix via internalSetSeparationMatrix.dfn :=
  InternalSetFormulaTemplate.defined separationTemplate

instance internalSetReplacementMatrix.defined :
    ℒₛₑₜ-function₁[V] internalSetReplacementMatrix via internalSetReplacementMatrix.dfn :=
  InternalSetFormulaTemplate.defined replacementTemplate

instance internalSetSeparationMatrix.definable :
    ℒₛₑₜ-function₁[V] internalSetSeparationMatrix := internalSetSeparationMatrix.defined.to_definable

instance internalSetReplacementMatrix.definable :
    ℒₛₑₜ-function₁[V] internalSetReplacementMatrix := internalSetReplacementMatrix.defined.to_definable

theorem IsInternalSetFormula.separationMatrix {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSeparationMatrix p) :=
  separationTemplate.formula hp

theorem IsInternalSetFormula.replacementMatrix {p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetReplacementMatrix p) :=
  replacementTemplate.formula hp

/-- An actual native schema instance. The source formula is a native set,
not an element of an external enumeration of Lean syntax. -/
def IsInternalSetSeparationAxiom (q : V) : Prop :=
  ∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧
    IsInternalSetUnivClosure q (internalSetSeparationMatrix p)

def IsInternalSetReplacementAxiom (q : V) : Prop :=
  ∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧
    IsInternalSetUnivClosure q (internalSetReplacementMatrix p)

def IsInternalSetSeparationAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  ∃ p m, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p ∧
    !internalSetSeparationMatrix.dfn m p ∧ !IsInternalSetUnivClosure.dfn q m”

def IsInternalSetReplacementAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  ∃ p m, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p ∧
    !internalSetReplacementMatrix.dfn m p ∧ !IsInternalSetUnivClosure.dfn q m”

instance IsInternalSetSeparationAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSeparationAxiom via IsInternalSetSeparationAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetSeparationAxiom.dfn, IsInternalSetSeparationAxiom]⟩

instance IsInternalSetReplacementAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetReplacementAxiom via IsInternalSetReplacementAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetReplacementAxiom.dfn, IsInternalSetReplacementAxiom]⟩

instance IsInternalSetSeparationAxiom.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetSeparationAxiom := IsInternalSetSeparationAxiom.defined.to_definable

instance IsInternalSetReplacementAxiom.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetReplacementAxiom := IsInternalSetReplacementAxiom.defined.to_definable

theorem IsInternalSetSeparationAxiom.sentence {q : V}
    (hq : IsInternalSetSeparationAxiom q) : IsInternalSetSentence q := hq.choose_spec.2.sentence

theorem IsInternalSetReplacementAxiom.sentence {q : V}
    (hq : IsInternalSetReplacementAxiom q) : IsInternalSetSentence q := hq.choose_spec.2.sentence

def IsInternalSetZFAxiom (q : V) : Prop :=
  IsInternalSetFixedZFAxiom q ∨ IsInternalSetSeparationAxiom q ∨ IsInternalSetReplacementAxiom q

def IsInternalSetZFCAxiom (q : V) : Prop :=
  IsInternalSetFixedZFCAxiom q ∨ IsInternalSetSeparationAxiom q ∨ IsInternalSetReplacementAxiom q

def IsInternalSetZFAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  !IsInternalSetFixedZFAxiom.dfn q ∨ !IsInternalSetSeparationAxiom.dfn q ∨
    !IsInternalSetReplacementAxiom.dfn q”

def IsInternalSetZFCAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  !IsInternalSetFixedZFCAxiom.dfn q ∨ !IsInternalSetSeparationAxiom.dfn q ∨
    !IsInternalSetReplacementAxiom.dfn q”

instance IsInternalSetZFAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFAxiom via IsInternalSetZFAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetZFAxiom.dfn, IsInternalSetZFAxiom]⟩

instance IsInternalSetZFCAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFCAxiom via IsInternalSetZFCAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetZFCAxiom.dfn, IsInternalSetZFCAxiom]⟩

instance IsInternalSetZFAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetZFAxiom :=
  IsInternalSetZFAxiom.defined.to_definable

instance IsInternalSetZFCAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetZFCAxiom :=
  IsInternalSetZFCAxiom.defined.to_definable

theorem IsInternalSetZFAxiom.sentence {q : V} (hq : IsInternalSetZFAxiom q) :
    IsInternalSetSentence q := hq.elim (·.sentence) (fun h ↦ h.elim (·.sentence) (·.sentence))

theorem IsInternalSetZFCAxiom.sentence {q : V} (hq : IsInternalSetZFCAxiom q) :
    IsInternalSetSentence q := hq.elim (·.sentence) (fun h ↦ h.elim (·.sentence) (·.sentence))

theorem IsInternalSetZFAxiom.to_zfc {q : V} (hq : IsInternalSetZFAxiom q) :
    IsInternalSetZFCAxiom q := hq.elim (fun h ↦ Or.inl h.to_zfc) Or.inr

theorem IsInternalSetFormula.exists_separationAxiom {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    ∃ q, IsInternalSetUnivClosure q (internalSetSeparationMatrix p) ∧ IsInternalSetSeparationAxiom q := by
  obtain ⟨q, hq, _⟩ := hp.separationMatrix.existsUnique_univClosure
  exact ⟨q, hq, p, hp, hq⟩

theorem IsInternalSetFormula.exists_replacementAxiom {p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    ∃ q, IsInternalSetUnivClosure q (internalSetReplacementMatrix p) ∧ IsInternalSetReplacementAxiom q := by
  obtain ⟨q, hq, _⟩ := hp.replacementMatrix.existsUnique_univClosure
  exact ⟨q, hq, p, hp, hq⟩

end LO.FirstOrder.SetTheory
