module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Definability over the set-sized membership structure A, with native
finite parameter assignments from A. Both the formula code and its finite
arity may be internally nonstandard. This is not ambient universe truth. -/
def IsSetDefinableSubset (A B : V) : Prop :=
  B ⊆ A ∧ ∃ n p v : V,
    IsInternalSetFormula (∅ : V) (succ n) p ∧ IsInternalAssignment A n v ∧
      ∀ x ∈ A, x ∈ B ↔
        InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p

instance IsSetDefinableSubset.definable :
    ℒₛₑₜ-relation[V] (IsSetDefinableSubset (V := V)) := by
  unfold IsSetDefinableSubset
  apply Language.Definable.and
  · definability
  · apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinableRel₃.comp (P := IsInternalSetFormula)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction₁.comp (F := succ)
          (Language.DefinableFunction.projection 2))
        (Language.DefinableFunction.projection 1)
    · apply Language.Definable.and
      · exact Language.DefinableRel₃.comp (P := IsInternalAssignment)
          (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 0)
      · apply Language.Definable.all
        apply Language.Definable.imp
        · definability
        · apply Language.Definable.biconditional
          · definability
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.projection 4)
              (Language.DefinableFunction.const (∅ : V))
              (Language.DefinableFunction.const (∅ : V))
              (Language.DefinableFunction₄.comp (F := assignmentPrepend)
                (Language.DefinableFunction.projection 4)
                (Language.DefinableFunction.projection 3)
                (Language.DefinableFunction.projection 0)
                (Language.DefinableFunction.projection 1))
              (Language.DefinableFunction.projection 2)

/-- The native definable power set. Separation on the actual power set
collects all and only subsets defined over A with finite parameters. -/
noncomputable def definablePowerSet (A : V) : V :=
  sep (℘ A) (IsSetDefinableSubset A)
    (Language.DefinableRel.comp (P := IsSetDefinableSubset)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0))

instance definablePowerSet.definable : ℒₛₑₜ-function₁[V] (definablePowerSet (V := V)) := by
  have hd : ℒₛₑₜ-relation[V] (fun D A : V ↦ ∀ B : V,
      B ∈ D ↔ B ⊆ A ∧ IsSetDefinableSubset A B) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = definablePowerSet (v 1) ↔ _
  simp only [mem_ext_iff,definablePowerSet,mem_sep_iff,mem_power_iff]

@[simp] theorem mem_definablePowerSet {A B : V} :
    B ∈ definablePowerSet A ↔ IsSetDefinableSubset A B := by
  rw [definablePowerSet,mem_sep_iff,mem_power_iff]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨h.1,h⟩⟩

/-- Fully native membership characterization, with all grammar and
parameter-assignment guards explicit. No external syntax enumeration is used. -/
theorem mem_definablePowerSet_iff {A B : V} :
    B ∈ definablePowerSet A ↔ B ⊆ A ∧ ∃ n p v : V,
      IsInternalSetFormula (∅ : V) (succ n) p ∧ IsInternalAssignment A n v ∧
        ∀ x ∈ A, x ∈ B ↔ InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p := by
  rw [mem_definablePowerSet]
  rfl

theorem definablePowerSet_subset_power (A : V) : definablePowerSet A ⊆ ℘ A := sep_subset

/-- Admit a subset defined by any valid native code and parameter graph. -/
theorem mem_definablePowerSet_of_native {A B n p v : V}
    (hBA : B ⊆ A) (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hv : IsInternalAssignment A n v)
    (hDef : ∀ x ∈ A, x ∈ B ↔ InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p) :
    B ∈ definablePowerSet A :=
  mem_definablePowerSet.mpr ⟨hBA,n,p,v,hp,hv,hDef⟩

/-- Fixed external formulas can be admitted through the exact native
quotation bridge. Only the specified finite parameter tuple is quoted;
no arbitrary external infinite assignment is assumed to be a set. -/
theorem mem_definablePowerSet_of_evalInSet {A B : V} {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V) (he : ∀ i, e i ∈ A)
    (hBA : B ⊆ A)
    (hDef : ∀ x ∈ A, x ∈ B ↔ evalInSet A (x :> e) Empty.elim φ) :
    B ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (n := (n : V))
    (p := SetSyntaxQuotation.quoteSetSemisentence φ) (v := quoteInternalAssignment A e) hBA
  · simpa only [num_succ_def,cast_zero_def] using
      isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  · exact quoteInternalAssignment_valid e he
  · intro x hx
    change x ∈ B ↔ InternalSetEval A ∅ ∅
      (quoteInternalAssignment A (x :> e)) (SetSyntaxQuotation.quoteSetSemisentence φ)
    exact (hDef x hx).trans
      (internalSetEval_quoteSetSemisentence_iff A φ (x :> e)
        (fun i ↦ Fin.cases hx (fun j ↦ he j) i)).symm

/-- Every carrier is definable over itself by the true formula with no
parameters, including the empty carrier. -/
theorem mem_definablePowerSet_self (A : V) : A ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (n := (0 : V))
    (p := (internalSetVerum : V)) (v := (∅ : V)) (subset_refl A)
    (isInternalSetFormula_verum_iff.mpr (ω_succ_closed zero_mem_ω))
    (IsInternalAssignment.empty A)
  intro x hx
  exact iff_of_true hx (internalSetEval_verum ((IsInternalAssignment.empty A).prepend hx))

/-- The empty subset is defined over any carrier by the false formula,
again with the empty parameter assignment. -/
theorem empty_mem_definablePowerSet (A : V) : (∅ : V) ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (n := (0 : V))
    (p := (internalSetFalsum : V)) (v := (∅ : V)) (empty_subset A)
    (isInternalSetFormula_falsum_iff.mpr (ω_succ_closed zero_mem_ω))
    (IsInternalAssignment.empty A)
  intro x _hx
  exact iff_of_false not_mem_empty (internalSetEval_falsum _ _ _ _)

/-- Each element of a transitive carrier is the subset defined by
membership in that element, used as one parameter. -/
theorem IsTransitive.subset_definablePowerSet {A : V} (hA : IsTransitive A) :
    A ⊆ definablePowerSet A := by
  intro a ha
  apply mem_definablePowerSet_of_evalInSet
    (Semiformula.rel Language.Set.Rel.mem ![#0,#1] : Semisentence ℒₛₑₜ 2)
    ![a] (fun i ↦ Fin.cases ha (fun j ↦ Fin.elim0 j) i)
    (fun x hx ↦ hA.transitive a ha x hx)
  intro x _hx
  rw [evalInSet_rel_iff]
  rfl

/-- The definable power set of a transitive set is transitive. -/
theorem definablePowerSet_isTransitive {A : V} (hA : IsTransitive A) :
    IsTransitive (definablePowerSet A) := by
  refine ⟨?_⟩
  intro B hB x hx
  exact hA.subset_definablePowerSet x
    ((mem_power_iff.mp (definablePowerSet_subset_power A B hB)) x hx)

end LO.FirstOrder.SetTheory
