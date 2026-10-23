module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSets
public import Foundation.FirstOrder.SetTheory.InternalSetTaitDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetTaitMonotonicity

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Concrete parameter-free native ZF provability, applied to a sentence
code. The theory argument is now the actual native axiom set, not a free
parameter or a quoted enumeration of external axioms. -/
def InternalSetZFProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

def InternalSetZFCProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFCAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

/-- Concrete consistency sentences for the native Tait calculus. As in
the underlying checker, consistency excludes a proof of the empty sequent.
These definitions do not assert the Hilbert--Bernays--Loeb conditions. -/
def setZFConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

def setZFCConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFCAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def InternalSetZFProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFAxioms : V) ({p} : V)

def InternalSetZFCProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFCAxioms : V) ({p} : V)

instance InternalSetZFProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFProvable via InternalSetZFProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFProvable.dfn, InternalSetZFProvable]⟩

instance InternalSetZFCProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCProvable via InternalSetZFCProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFCProvable.dfn, InternalSetZFCProvable]⟩

instance InternalSetZFProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFProvable :=
  InternalSetZFProvable.defined.to_definable

instance InternalSetZFCProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFCProvable :=
  InternalSetZFCProvable.defined.to_definable

@[simp] theorem models_setZFConsistency_iff :
    V ⊧ₘ setZFConsistency ↔ InternalSetTaitConsistent (internalSetZFAxioms : V) := by
  simp [setZFConsistency, models_iff]

@[simp] theorem models_setZFCConsistency_iff :
    V ⊧ₘ setZFCConsistency ↔ InternalSetTaitConsistent (internalSetZFCAxioms : V) := by
  simp [setZFCConsistency, models_iff]

theorem InternalSetZFProvable.to_zfc {p : V} (hp : InternalSetZFProvable p) :
    InternalSetZFCProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFAxioms_subset_internalSetZFCAxioms

theorem models_setZFConsistency_of_models_setZFCConsistency
    (h : V ⊧ₘ setZFCConsistency) : V ⊧ₘ setZFConsistency :=
  models_setZFConsistency_iff.mpr
    ((models_setZFCConsistency_iff.mp h).anti internalSetZFAxioms_subset_internalSetZFCAxioms)

end LO.FirstOrder.SetTheory
