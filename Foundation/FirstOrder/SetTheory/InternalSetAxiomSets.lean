module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.CumulativeHierarchyDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! Actual native sets of all recognized axioms. The fixed naming formulas
use the guarded hierarchy graph at native omega; they contain no native
parameters or externally indexed family of formula codes. -/

def internalSetZFAxioms.dfn : Semisentence ℒₛₑₜ 1 := f“T.
  ∃ w H, !isω w ∧ !IsCumulativeHierarchyValue.dfn H w ∧
    ∀ p, p ∈ T ↔ p ∈ H ∧ !IsInternalSetZFAxiom.dfn p”

def internalSetZFCAxioms.dfn : Semisentence ℒₛₑₜ 1 := f“T.
  ∃ w H, !isω w ∧ !IsCumulativeHierarchyValue.dfn H w ∧
    ∀ p, p ∈ T ↔ p ∈ H ∧ !IsInternalSetZFCAxiom.dfn p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Separation on Vω includes every native ZF axiom code, including
internally nonstandard schema instances. This definition makes no
assertion about a carrier modeling the resulting native theory. -/
noncomputable def internalSetZFAxioms : V :=
  {p ∈ cumulativeHierarchy (ω : V); IsInternalSetZFAxiom p}

/-- The ZFC axiom set is constructed in ambient ZF, without assuming
object-level choice. Membership recognizes the choice code syntactically. -/
noncomputable def internalSetZFCAxioms : V :=
  {p ∈ cumulativeHierarchy (ω : V); IsInternalSetZFCAxiom p}

theorem internalSetZFAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFAxioms : V) ⊆ cumulativeHierarchy (ω : V) := sep_subset

theorem internalSetZFCAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFCAxioms : V) ⊆ cumulativeHierarchy (ω : V) := sep_subset

/-- The Vω bound is automatic from sentencehood, so membership is exactly
the unrestricted native recognizer, not just its bounded fragment. -/
@[simp] theorem mem_internalSetZFAxioms {p : V} :
    p ∈ (internalSetZFAxioms : V) ↔ IsInternalSetZFAxiom p := by
  constructor
  · exact fun hp ↦ (mem_sep_iff.mp hp).2
  · intro hp
    exact mem_sep_iff.mpr ⟨hp.sentence.mem_cumulativeHierarchy_omega, hp⟩

@[simp] theorem mem_internalSetZFCAxioms {p : V} :
    p ∈ (internalSetZFCAxioms : V) ↔ IsInternalSetZFCAxiom p := by
  constructor
  · exact fun hp ↦ (mem_sep_iff.mp hp).2
  · intro hp
    exact mem_sep_iff.mpr ⟨hp.sentence.mem_cumulativeHierarchy_omega, hp⟩

instance internalSetZFAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFAxioms : V) via internalSetZFAxioms.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v internalSetZFAxioms.dfn ↔
      ∀ p, p ∈ v 0 ↔ p ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetZFAxiom p := by
    simp [internalSetZFAxioms.dfn, IsCumulativeHierarchyValue]
  rw [hEval]
  simp only [mem_ext_iff, internalSetZFAxioms, mem_sep_iff]

instance internalSetZFCAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFCAxioms : V) via internalSetZFCAxioms.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v internalSetZFCAxioms.dfn ↔
      ∀ p, p ∈ v 0 ↔ p ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetZFCAxiom p := by
    simp [internalSetZFCAxioms.dfn, IsCumulativeHierarchyValue]
  rw [hEval]
  simp only [mem_ext_iff, internalSetZFCAxioms, mem_sep_iff]

instance internalSetZFAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFAxioms : V) :=
  internalSetZFAxioms.defined.to_definable

instance internalSetZFCAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFCAxioms : V) :=
  internalSetZFCAxioms.defined.to_definable

theorem internalSetZFAxioms_subset_internalSetZFCAxioms :
    (internalSetZFAxioms : V) ⊆ internalSetZFCAxioms := by
  intro p hp
  exact mem_internalSetZFCAxioms.mpr (mem_internalSetZFAxioms.mp hp).to_zfc

theorem internalSetZFAxioms_sentences :
    ∀ p ∈ (internalSetZFAxioms : V), IsInternalSetSentence p :=
  fun _ hp ↦ (mem_internalSetZFAxioms.mp hp).sentence

theorem internalSetZFCAxioms_sentences :
    ∀ p ∈ (internalSetZFCAxioms : V), IsInternalSetSentence p :=
  fun _ hp ↦ (mem_internalSetZFCAxioms.mp hp).sentence

end LO.FirstOrder.SetTheory
