module

public import Foundation.FirstOrder.SetTheory.InaccessibleSentence
public import Foundation.FirstOrder.SetTheory.InaccessibleRankModel

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The fixed inaccessible-existence sentence is literally the negation
of the fixed no-inaccessible sentence. -/
def Axiom.existsInaccessible : Sentence ℒₛₑₜ := ∼Axiom.noInaccessible

def InaccessibleCardinalExistence : Theory ℒₛₑₜ := {Axiom.existsInaccessible}
abbrev ZermeloFraenkelInaccessible : Theory ℒₛₑₜ := 𝗭𝗙 + InaccessibleCardinalExistence
abbrev ZermeloFraenkelChoiceInaccessible : Theory ℒₛₑₜ := 𝗭𝗙𝗖 + InaccessibleCardinalExistence

instance : 𝗭𝗙 ⪯ ZermeloFraenkelInaccessible := inferInstance
instance : InaccessibleCardinalExistence ⪯ ZermeloFraenkelInaccessible := inferInstance
instance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceInaccessible := inferInstance
instance : InaccessibleCardinalExistence ⪯ ZermeloFraenkelChoiceInaccessible := inferInstance

@[simp] theorem neg_existsInaccessible : ∼Axiom.existsInaccessible = Axiom.noInaccessible := by
  simp [Axiom.existsInaccessible]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem models_existsInaccessible_iff :
    V ⊧ₘ Axiom.existsInaccessible ↔ ∃ κ : V, IsInaccessible κ := by
  classical
  simp [models_iff, Axiom.existsInaccessible, Axiom.noInaccessible]

@[simp] theorem models_InaccessibleCardinalExistence_iff :
    V ⊧ₘ* InaccessibleCardinalExistence ↔ ∃ κ : V, IsInaccessible κ := by
  simp [InaccessibleCardinalExistence]

theorem models_zf_inaccessible_iff :
    V ⊧ₘ* ZermeloFraenkelInaccessible ↔
      V ⊧ₘ* 𝗭𝗙 ∧ ∃ κ : V, IsInaccessible κ := by
  simp only [ZermeloFraenkelInaccessible, ModelsTheory.add_iff,
    models_InaccessibleCardinalExistence_iff]

theorem models_zfc_inaccessible_iff :
    V ⊧ₘ* ZermeloFraenkelChoiceInaccessible ↔
      V ⊧ₘ* 𝗭𝗙𝗖 ∧ ∃ κ : V, IsInaccessible κ := by
  simp only [ZermeloFraenkelChoiceInaccessible, ModelsTheory.add_iff,
    models_InaccessibleCardinalExistence_iff]

/-- A model of ZF with an inaccessible has a native set-coded rank
structure whose carrier satisfies every fixed external ZF axiom instance.
No internal set of all axiom codes or internal proof-soundness claim is made. -/
theorem exists_zf_rankModel_of_models_inaccessible
    (h : V ⊧ₘ* ZermeloFraenkelInaccessible) :
    ∃ κ : V, IsInaccessible κ ∧
      IsInternalStructure internalSetLanguage (internalSetStructure (cumulativeHierarchy κ)) ∧
      setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 := by
  obtain ⟨hZF, κ, hκ⟩ := models_zf_inaccessible_iff.mp h
  letI : V ⊧ₘ* 𝗭𝗙 := hZF
  exact ⟨κ, hκ, hκ.internalSetStructure_cumulativeHierarchy,
    hκ.setModelsZF_cumulativeHierarchy⟩

/-- ZFC supplies the explicit ambient choice hypothesis needed to make
the same rank structure a ZFC set model. -/
theorem exists_zfc_rankModel_of_models_inaccessible
    (h : V ⊧ₘ* ZermeloFraenkelChoiceInaccessible) :
    ∃ κ : V, IsInaccessible κ ∧
      IsInternalStructure internalSetLanguage (internalSetStructure (cumulativeHierarchy κ)) ∧
      setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙𝗖 := by
  obtain ⟨hZFC, κ, hκ⟩ := models_zfc_inaccessible_iff.mp h
  letI : V ⊧ₘ* 𝗭𝗙 := models_of_subtheory hZFC
  have hAC : HasChoice V := models_AC_iff.mp (models_of_subtheory hZFC)
  exact ⟨κ, hκ, hκ.internalSetStructure_cumulativeHierarchy,
    hκ.setModelsZFC_cumulativeHierarchy hAC⟩

local instance extensionElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem consistent_of_nonempty_setModels {A : V} {T : Theory ℒₛₑₜ}
    (hA : IsNonempty A) (hT : setModelsTheory A T) : Entailment.Consistent T := by
  letI : Nonempty {x : V // x ∈ A} := by
    obtain ⟨x, hx⟩ := hA
    exact ⟨⟨x, hx⟩⟩
  letI : {x : V // x ∈ A} ⊧ₘ* T := (setModelsTheory_iff_subtype A T).mp hT
  exact consistent_of_model T {x : V // x ∈ A}

/-- An external consistency consequence of the checked rank set model.
This is not a statement that the extension proves an arithmetized Con(ZF). -/
theorem consistent_zf_of_model_inaccessible
    (h : V ⊧ₘ* ZermeloFraenkelInaccessible) : Entailment.Consistent 𝗭𝗙 := by
  letI : V ⊧ₘ* 𝗭𝗙 := (models_zf_inaccessible_iff.mp h).1
  obtain ⟨_, hκ, _, hModel⟩ := exists_zf_rankModel_of_models_inaccessible h
  exact consistent_of_nonempty_setModels hκ.isLimitOrdinal.nonempty_cumulativeHierarchy hModel

/-- The analogous external consistency consequence for ZFC. -/
theorem consistent_zfc_of_model_inaccessible
    (h : V ⊧ₘ* ZermeloFraenkelChoiceInaccessible) : Entailment.Consistent 𝗭𝗙𝗖 := by
  letI : V ⊧ₘ* 𝗭𝗙 := models_of_subtheory (models_zfc_inaccessible_iff.mp h).1
  obtain ⟨_, hκ, _, hModel⟩ := exists_zfc_rankModel_of_models_inaccessible h
  exact consistent_of_nonempty_setModels hκ.isLimitOrdinal.nonempty_cumulativeHierarchy hModel

end LO.FirstOrder.SetTheory

