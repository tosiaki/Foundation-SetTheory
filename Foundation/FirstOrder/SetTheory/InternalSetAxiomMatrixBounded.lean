module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaTemplateBounded
public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemas

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact separation matrix checking, before universal closure of its
free names. Arguments y,p,W; p has one bound input variable. -/
def boundedInternalSetSeparationMatrixWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetFormulaTemplateWitness separationTemplate

/-- Exact replacement matrix checking, including the original global
functionality premise. Arguments y,p,W; p has two bound input variables. -/
def boundedInternalSetReplacementMatrixWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetFormulaTemplateWitness replacementTemplate

theorem boundedInternalSetSeparationMatrixWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSeparationMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_membershipBounded separationTemplate

theorem boundedInternalSetReplacementMatrixWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetReplacementMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_membershipBounded replacementTemplate

def internalSetSeparationMatrixCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  internalSetFormulaTemplateCertificateGraph separationTemplate

def internalSetReplacementMatrixCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  internalSetFormulaTemplateCertificateGraph replacementTemplate

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetSeparationMatrixWitness_mono_support {y p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y,p,W] boundedInternalSetSeparationMatrixWitness) :
    V ⊧/![y,p,D] boundedInternalSetSeparationMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_mono_support separationTemplate hWD h

theorem boundedInternalSetReplacementMatrixWitness_mono_support {y p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y,p,W] boundedInternalSetReplacementMatrixWitness) :
    V ⊧/![y,p,D] boundedInternalSetReplacementMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_mono_support replacementTemplate hWD h

theorem boundedInternalSetSeparationMatrixWitness_sound {y p W : V}
    (h : V ⊧/![y,p,W] boundedInternalSetSeparationMatrixWitness) :
    IsInternalSetFormula (ω : V) (1 : V) p ∧ y = internalSetSeparationMatrix p :=
  boundedInternalSetFormulaTemplateWitness_sound separationTemplate h

theorem boundedInternalSetReplacementMatrixWitness_sound {y p W : V}
    (h : V ⊧/![y,p,W] boundedInternalSetReplacementMatrixWitness) :
    IsInternalSetFormula (ω : V) (2 : V) p ∧ y = internalSetReplacementMatrix p :=
  boundedInternalSetFormulaTemplateWitness_sound replacementTemplate h

theorem exists_hf_boundedInternalSetSeparationMatrixWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSeparationMatrix p,p,W] boundedInternalSetSeparationMatrixWitness :=
  exists_hf_boundedInternalSetFormulaTemplateWitness separationTemplate hp

theorem exists_hf_boundedInternalSetReplacementMatrixWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetReplacementMatrix p,p,W] boundedInternalSetReplacementMatrixWitness :=
  exists_hf_boundedInternalSetFormulaTemplateWitness replacementTemplate hp

@[simp] theorem eval_internalSetSeparationMatrixCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSeparationMatrixCertificateGraph ↔
      IsInternalSetFormula (ω : V) (1 : V) (e 1) ∧ e 0 = internalSetSeparationMatrix (e 1) :=
  eval_internalSetFormulaTemplateCertificateGraph_iff separationTemplate e

@[simp] theorem eval_internalSetReplacementMatrixCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetReplacementMatrixCertificateGraph ↔
      IsInternalSetFormula (ω : V) (2 : V) (e 1) ∧ e 0 = internalSetReplacementMatrix (e 1) :=
  eval_internalSetFormulaTemplateCertificateGraph_iff replacementTemplate e

instance internalSetSeparationMatrixCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (1 : V) p ∧ y = internalSetSeparationMatrix p)
      via internalSetSeparationMatrixCertificateGraph :=
  ⟨eval_internalSetSeparationMatrixCertificateGraph_iff⟩

instance internalSetReplacementMatrixCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (2 : V) p ∧ y = internalSetReplacementMatrix p)
      via internalSetReplacementMatrixCertificateGraph :=
  ⟨eval_internalSetReplacementMatrixCertificateGraph_iff⟩

theorem eval_internalSetSeparationMatrixCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    V ⊧/![y,p] internalSetSeparationMatrixCertificateGraph ↔
      V ⊧/![y,p] internalSetSeparationMatrix.dfn := by simp [hp]

theorem eval_internalSetReplacementMatrixCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    V ⊧/![y,p] internalSetReplacementMatrixCertificateGraph ↔
      V ⊧/![y,p] internalSetReplacementMatrix.dfn := by simp [hp]

end LO.FirstOrder.SetTheory
