module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteness
public import Foundation.FirstOrder.SetTheory.CardinalProduct
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Values in row i of the matrix a, whose column-index set is J(i). -/
noncomputable def booleanRowValues (B a J i : V) : V :=
  sep B (fun b ↦ ∃ k ∈ J ‘ i, a ‘ ⟨i, k⟩ₖ = b) (by definability)

/-- Values along the branch selected by the dependent choice function f. -/
noncomputable def booleanBranchValues (B a I f : V) : V :=
  sep B (fun b ↦ ∃ i ∈ I, a ‘ ⟨i, f ‘ i⟩ₖ = b) (by definability)

@[simp] theorem mem_booleanRowValues {B a J i b : V} :
    b ∈ booleanRowValues B a J i ↔ b ∈ B ∧ ∃ k ∈ J ‘ i, a ‘ ⟨i, k⟩ₖ = b := mem_sep_iff
@[simp] theorem mem_booleanBranchValues {B a I f b : V} :
    b ∈ booleanBranchValues B a I f ↔ b ∈ B ∧ ∃ i ∈ I, a ‘ ⟨i, f ‘ i⟩ₖ = b := mem_sep_iff

instance booleanRowValues.definable : ℒₛₑₜ-function₄[V] booleanRowValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun R B a J i : V ↦
      ∀ b, b ∈ R ↔ b ∈ B ∧ ∃ k ∈ J ‘ i, a ‘ ⟨i, k⟩ₖ = b) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanRowValues (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanRowValues]
instance booleanBranchValues.definable : ℒₛₑₜ-function₄[V] booleanBranchValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun R B a I f : V ↦
      ∀ b, b ∈ R ↔ b ∈ B ∧ ∃ i ∈ I, a ‘ ⟨i, f ‘ i⟩ₖ = b) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanBranchValues (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanBranchValues]

def IsBooleanRowJoins (u J a I B m c z : V) : Prop :=
  u ∈ B ^ I ∧ ∀ i ∈ I, IsBooleanJoin B m c z (booleanRowValues B a J i) (u ‘ i)

def IsBooleanBranchMeets (v J a I B m c z : V) : Prop :=
  v ∈ B ^ indexedProduct J I ∧ ∀ f ∈ indexedProduct J I,
    IsBooleanMeet B m c z (booleanBranchValues B a I f) (v ‘ f)

instance IsBooleanRowJoins.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 8 → V ↦ IsBooleanRowJoins (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsBooleanRowJoins
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 9 → V ↦ v 5), (fun v ↦ v 6), (fun v ↦ v 7), (fun v ↦ v 8),
      (fun v ↦ booleanRowValues (v 5) (v 3) (v 2) (v 0)), (fun v ↦ value (v 1) (v 0))])
    IsBooleanJoin.definable (by intro i; fin_cases i <;>
      first | exact (Language.DefinableFunction₄.comp (F := booleanRowValues)
        (by definability) (by definability) (by definability) (by definability)) | definability)

instance IsBooleanBranchMeets.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 8 → V ↦ IsBooleanBranchMeets (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsBooleanBranchMeets
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 9 → V ↦ v 5), (fun v ↦ v 6), (fun v ↦ v 7), (fun v ↦ v 8),
      (fun v ↦ booleanBranchValues (v 5) (v 3) (v 4) (v 0)), (fun v ↦ value (v 1) (v 0))])
    IsBooleanMeet.definable (by intro i; fin_cases i <;>
      first | exact (Language.DefinableFunction₄.comp (F := booleanBranchValues)
        (by definability) (by definability) (by definability) (by definability)) | definability)

/-- All the bounds displayed in the distributive identity. The matrix is
an internal function on the disjoint union of the column-index sets. -/
def IsBooleanDistributiveWitness (J a u v s t I B m c z : V) : Prop :=
  IsFunction J ∧ domain J = I ∧ a ∈ B ^ indexedDisjointUnion J I ∧
  IsBooleanRowJoins u J a I B m c z ∧ IsBooleanBranchMeets v J a I B m c z ∧
  IsBooleanMeet B m c z (range u) s ∧ IsBooleanJoin B m c z (range v) t

instance IsBooleanDistributiveWitness.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 11 → V ↦ IsBooleanDistributiveWitness (v 0) (v 1) (v 2) (v 3)
      (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) := by
  unfold IsBooleanDistributiveWitness
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · exact IsBooleanRowJoins.definable.retraction ![2, 0, 1, 6, 7, 8, 9, 10]
  apply Language.Definable.and
  · exact IsBooleanBranchMeets.definable.retraction ![3, 0, 1, 6, 7, 8, 9, 10]
  apply Language.Definable.and
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 11 → V ↦ v 7), (fun v ↦ v 8), (fun v ↦ v 9), (fun v ↦ v 10),
        (fun v ↦ range (v 2)), (fun v ↦ v 4)]) IsBooleanMeet.definable
      (by intro i; fin_cases i <;> definability)
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 11 → V ↦ v 7), (fun v ↦ v 8), (fun v ↦ v 9), (fun v ↦ v 10),
        (fun v ↦ range (v 3)), (fun v ↦ v 5)]) IsBooleanJoin.definable
      (by intro i; fin_cases i <;> definability)

/-- Meet of row joins equals join of branch meets, for all matrices with
index set I, whenever all the displayed bounds exist. Empty rows and the
empty outer index are included. No AC is part of the definition. -/
def BooleanIndexedDistributive (B m c z I : V) : Prop :=
  ∀ J a u v s t : V, IsBooleanDistributiveWitness J a u v s t I B m c z → s = t

instance BooleanIndexedDistributive.definable : ℒₛₑₜ-relation₅[V] BooleanIndexedDistributive := by
  unfold BooleanIndexedDistributive
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.imp
  · exact IsBooleanDistributiveWitness.definable.retraction ![5, 4, 3, 2, 1, 0, 10, 6, 7, 8, 9]
  · definability

/-- Exactly kappa many rows (not fewer than kappa). -/
def IsCardinalDistributiveBooleanAlgebraOn (B j m c z o κ : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ IsCardinal κ ∧ BooleanIndexedDistributive B m c z κ

instance IsCardinalDistributiveBooleanAlgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsCardinalDistributiveBooleanAlgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsCardinalDistributiveBooleanAlgebraOn
  apply Language.Definable.and
  · exact IsBooleanAlgebraOn.definable.retraction ![0, 1, 2, 3, 4, 5]
  apply Language.Definable.and
  · definability
  · exact BooleanIndexedDistributive.definable.retraction ![0, 2, 3, 4, 6]

end LO.FirstOrder.SetTheory
