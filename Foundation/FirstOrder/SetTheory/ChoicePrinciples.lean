module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Countable and dependent choice

ZFC (`𝗭𝗙𝗖`) is already defined in `Basic.Axioms` as `𝗭𝗙 + 𝗔𝗖`.
The weaker choice principles below are single first-order sentences, not axiom
schemata: families, binary relations and infinite sequences are all sets.
The `f“...”` notation expands definable functions into the pure membership language.
-/

namespace Axiom

/-- Countable choice: every `ω`-indexed family of nonempty sets has a choice
function. The family's range supplies a set bounding all possible choices. -/
def countableChoice : Sentence ℒₛₑₜ := f“∀ A,
  !IsFunction.dfn A ∧ !domain.dfn A = !isω ∧
    (∀ n ∈ !isω, !isNonempty (!value.dfn A n)) →
  ∃ f ∈ !function.dfn (!sUnion.dfn (!range.dfn A)) (!isω),
    ∀ n ∈ !isω, !value.dfn f n ∈ !value.dfn A n”

/-- Dependent choice, in the pointed form: every serial relation on a set
has an `ω`-long chain starting at any prescribed point of that set.
Quantifying over the empty set `z` expresses index zero in the pure language. -/
def dependentChoice : Sentence ℒₛₑₜ := f“∀ z, !isEmpty z → ∀ X R,
  R ⊆ !prod.dfn X X ∧ (∀ x ∈ X, ∃ y ∈ X, !kpair.dfn x y ∈ R) →
  ∀ a ∈ X, ∃ f ∈ !function.dfn X (!isω),
    !value.dfn f z = a ∧
      ∀ n ∈ !isω, !kpair.dfn (!value.dfn f n) (!value.dfn f (!succ.dfn n)) ∈ R”

end Axiom

/-- The singleton theory asserting countable choice. -/
def AxiomOfCountableChoice : Theory ℒₛₑₜ := {Axiom.countableChoice}

notation "𝗔𝗖ω" => AxiomOfCountableChoice

/-- The singleton theory asserting dependent choice. -/
def AxiomOfDependentChoice : Theory ℒₛₑₜ := {Axiom.dependentChoice}

notation "𝗗𝗖" => AxiomOfDependentChoice

abbrev ZermeloCountableChoice : Theory ℒₛₑₜ := 𝗭 + 𝗔𝗖ω
abbrev ZermeloDependentChoice : Theory ℒₛₑₜ := 𝗭 + 𝗗𝗖
abbrev ZermeloFraenkelCountableChoice : Theory ℒₛₑₜ := 𝗭𝗙 + 𝗔𝗖ω
abbrev ZermeloFraenkelDependentChoice : Theory ℒₛₑₜ := 𝗭𝗙 + 𝗗𝗖

notation "𝗭𝗔𝗖ω" => ZermeloCountableChoice
notation "𝗭𝗗𝗖" => ZermeloDependentChoice
notation "𝗭𝗙𝗔𝗖ω" => ZermeloFraenkelCountableChoice
notation "𝗭𝗙𝗗𝗖" => ZermeloFraenkelDependentChoice

instance : 𝗭 ⪯ 𝗭𝗔𝗖ω := inferInstance
instance : 𝗭 ⪯ 𝗭𝗗𝗖 := inferInstance
instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗔𝗖ω := inferInstance
instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗗𝗖 := inferInstance
instance : 𝗔𝗖ω ⪯ 𝗭𝗔𝗖ω := inferInstance
instance : 𝗗𝗖 ⪯ 𝗭𝗗𝗖 := inferInstance
instance : 𝗔𝗖ω ⪯ 𝗭𝗙𝗔𝗖ω := inferInstance
instance : 𝗗𝗖 ⪯ 𝗭𝗙𝗗𝗖 := inferInstance

instance : 𝗘𝗤 ⪯ 𝗭𝗔𝗖ω :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗭)) inferInstance
instance : 𝗘𝗤 ⪯ 𝗭𝗗𝗖 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗭)) inferInstance
instance : 𝗘𝗤 ⪯ 𝗭𝗙𝗔𝗖ω :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗭𝗙)) inferInstance
instance : 𝗘𝗤 ⪯ 𝗭𝗙𝗗𝗖 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗭𝗙)) inferInstance

lemma zacω_subset_zfacω : 𝗭𝗔𝗖ω ⊆ 𝗭𝗙𝗔𝗖ω := Set.union_subset_union_left _ z_subset_zf
lemma zdc_subset_zfdc : 𝗭𝗗𝗖 ⊆ 𝗭𝗙𝗗𝗖 := Set.union_subset_union_left _ z_subset_zf

instance : 𝗭𝗔𝗖ω ⪯ 𝗭𝗙𝗔𝗖ω := Entailment.WeakerThan.ofSubset zacω_subset_zfacω
instance : 𝗭𝗗𝗖 ⪯ 𝗭𝗙𝗗𝗖 := Entailment.WeakerThan.ofSubset zdc_subset_zfdc

section Semantics

variable (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The set-coded, semantic form of countable choice in a model of Zermelo theory. -/
def HasCountableChoice : Prop :=
  ∀ A : V, IsFunction A ∧ domain A = (ω : V) ∧
    (∀ n ∈ (ω : V), IsNonempty (A ‘ n)) →
    ∃ f ∈ (⋃ˢ range A) ^ (ω : V), ∀ n ∈ (ω : V), f ‘ n ∈ A ‘ n

/-- The semantic pointed-dependent-choice principle. Seriality is only required
on the given set, and a chain is required for every starting point in that set. -/
def HasDependentChoice : Prop :=
  ∀ X R : V, R ⊆ X ×ˢ X ∧ (∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ R) →
    ∀ a ∈ X, ∃ f ∈ X ^ (ω : V), f ‘ 0 = a ∧
      ∀ n ∈ (ω : V), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ R

/-- The countable-choice sentence has exactly its intended set-coded meaning. -/
@[simp] lemma models_countableChoice_iff :
    V ⊧ₘ Axiom.countableChoice ↔ HasCountableChoice V := by
  simp [models_iff, Axiom.countableChoice, HasCountableChoice]

/-- The dependent-choice sentence has exactly its intended set-coded meaning. -/
@[simp] lemma models_dependentChoice_iff :
    V ⊧ₘ Axiom.dependentChoice ↔ HasDependentChoice V := by
  simp [models_iff, Axiom.dependentChoice, HasDependentChoice, zero_def]

@[simp] lemma models_axiomOfCountableChoice_iff :
    V ⊧ₘ* 𝗔𝗖ω ↔ HasCountableChoice V := by
  simp [AxiomOfCountableChoice]

@[simp] lemma models_axiomOfDependentChoice_iff :
    V ⊧ₘ* 𝗗𝗖 ↔ HasDependentChoice V := by
  simp [AxiomOfDependentChoice]

lemma models_zfacω_iff : V ⊧ₘ* 𝗭𝗙𝗔𝗖ω ↔ V ⊧ₘ* 𝗭𝗙 ∧ HasCountableChoice V := by
  simp only [ZermeloFraenkelCountableChoice, ModelsTheory.add_iff, models_axiomOfCountableChoice_iff]

lemma models_zfdc_iff : V ⊧ₘ* 𝗭𝗙𝗗𝗖 ↔ V ⊧ₘ* 𝗭𝗙 ∧ HasDependentChoice V := by
  simp only [ZermeloFraenkelDependentChoice, ModelsTheory.add_iff, models_axiomOfDependentChoice_iff]

variable {V}

/-- Use an explicit object-level countable-choice assumption to choose a sequence. -/
lemma countable_choice [V ⊧ₘ* 𝗔𝗖ω] {A : V}
    (hA : IsFunction A) (hDom : domain A = (ω : V))
    (hNonempty : ∀ n ∈ (ω : V), IsNonempty (A ‘ n)) :
    ∃ f ∈ (⋃ˢ range A) ^ (ω : V), ∀ n ∈ (ω : V), f ‘ n ∈ A ‘ n :=
  (models_axiomOfCountableChoice_iff V).mp inferInstance A ⟨hA, hDom, hNonempty⟩

/-- Use an explicit object-level dependent-choice assumption to construct a chain. -/
lemma dependent_choice [V ⊧ₘ* 𝗗𝗖] {X R a : V}
    (hR : R ⊆ X ×ˢ X) (hSerial : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ R) (ha : a ∈ X) :
    ∃ f ∈ X ^ (ω : V), f ‘ 0 = a ∧ ∀ n ∈ (ω : V), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ R :=
  (models_axiomOfDependentChoice_iff V).mp inferInstance X R ⟨hR, hSerial⟩ a ha

end Semantics

end LO.FirstOrder.SetTheory
