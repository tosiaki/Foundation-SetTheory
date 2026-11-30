module

public import Foundation.FirstOrder.SetTheory.InternalGodelMembershipRestrictionEnumeration
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionSyntax
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Literal supplied compilers in the existing binary opcode order.
No compiler is extracted from an existential semantic certificate. -/
noncomputable def internalGodelSuppliedBinaryEnumeratorFixed
    (i : Fin 5) : V → V → V → V → V :=
  ![internalGodelDoubletonEnumeration,internalGodelProdEnumeration,
    internalGodelMembershipRestrictionEnumeration,internalGodelDiffEnumeration,
    internalGodelInterEnumeration] i

/-- The existing unary order is union, domain, inverse, cycle, swap. -/
noncomputable def internalGodelSuppliedUnaryEnumeratorFixed
    (i : Fin 5) : V → V → V → V → V :=
  ![internalGodelSUnionEnumeration,internalGodelDomainEnumeration,
    internalGodelInverseEnumeration,internalGodelTripleCycleEnumeration,
    internalGodelTripleSwapEnumeration] i

/-- Fixed finite syntax data paired literally with the binary compilers. -/
def boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    (i : Fin 5) : Semisentence ℒₛₑₜ 6 :=
  ![boundedInternalGodelDoubletonEnumerationWitness,boundedInternalGodelProdEnumerationWitness,
    boundedInternalGodelMembershipRestrictionEnumerationWitness,
    boundedInternalGodelSubsetEnumerationWitness false,
    boundedInternalGodelSubsetEnumerationWitness true] i

/-- Fixed finite syntax data paired literally with the unary compilers. -/
def boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    (i : Fin 5) : Semisentence ℒₛₑₜ 6 :=
  ![boundedInternalGodelSUnionEnumerationWitness,boundedInternalGodelDomainEnumerationWitness,
    boundedInternalGodelInverseEnumerationWitness,boundedInternalGodelTripleCycleEnumerationWitness,
    boundedInternalGodelTripleSwapEnumerationWitness] i

theorem boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  · exact boundedInternalGodelProdEnumerationWitness_membershipBounded
  · exact boundedInternalGodelMembershipRestrictionEnumerationWitness_membershipBounded
  · exact boundedInternalGodelSubsetEnumerationWitness_membershipBounded false
  · exact boundedInternalGodelSubsetEnumerationWitness_membershipBounded true

theorem boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact boundedInternalGodelSUnionEnumerationWitness_membershipBounded
  · exact boundedInternalGodelDomainEnumerationWitness_membershipBounded
  · exact boundedInternalGodelInverseEnumerationWitness_membershipBounded
  · exact boundedInternalGodelTripleCycleEnumerationWitness_membershipBounded
  · exact boundedInternalGodelTripleSwapEnumerationWitness_membershipBounded

instance internalGodelSuppliedBinaryEnumeratorFixed.definable (i : Fin 5) :
    ℒₛₑₜ-function₄[V] (internalGodelSuppliedBinaryEnumeratorFixed i) := by

  fin_cases i
  · exact internalGodelDoubletonEnumeration.definable
  · exact internalGodelProdEnumeration.definable
  · exact internalGodelMembershipRestrictionEnumeration.definable
  · exact internalGodelDiffEnumeration.definable
  · exact internalGodelInterEnumeration.definable

instance internalGodelSuppliedUnaryEnumeratorFixed.definable (i : Fin 5) :
    ℒₛₑₜ-function₄[V] (internalGodelSuppliedUnaryEnumeratorFixed i) := by

  fin_cases i
  · exact internalGodelSUnionEnumeration.definable
  · exact internalGodelDomainEnumeration.definable
  · exact internalGodelInverseEnumeration.definable
  · exact internalGodelTripleCycleEnumeration.definable
  · exact internalGodelTripleSwapEnumeration.definable

theorem internalGodelSuppliedBinaryEnumeratorFixed_deterministic (i : Fin 5) :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (i.val : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
      (internalGodelSuppliedBinaryEnumeratorFixed i) := by

  fin_cases i
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (0 : V) (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelDoubletonEnumeration
    simpa only [internalGodelBinaryValue_zero] using internalGodelDoubletonEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (1 : V) (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelProdEnumeration
    simpa only [internalGodelBinaryValue_one] using internalGodelProdEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (2 : V) (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelMembershipRestrictionEnumeration
    simpa only [internalGodelBinaryValue_two] using internalGodelMembershipRestrictionEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (3 : V) (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelDiffEnumeration
    simpa only [internalGodelBinaryValue_three] using internalGodelDiffEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (4 : V) (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelInterEnumeration
    simpa only [internalGodelBinaryValue_four] using internalGodelInterEnumeration_deterministic (V := V)

theorem internalGodelSuppliedUnaryEnumeratorFixed_deterministic (i : Fin 5) :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (i.val : V) (w ‘ (0 : V)))
      (internalGodelSuppliedUnaryEnumeratorFixed i) := by

  fin_cases i
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (0 : V) (w ‘ (0 : V))) internalGodelSUnionEnumeration
    simpa only [internalGodelUnaryValue_zero] using internalGodelSUnionEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (1 : V) (w ‘ (0 : V))) internalGodelDomainEnumeration
    simpa only [internalGodelUnaryValue_one] using internalGodelDomainEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (2 : V) (w ‘ (0 : V))) internalGodelInverseEnumeration
    simpa only [internalGodelUnaryValue_two] using internalGodelInverseEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (3 : V) (w ‘ (0 : V))) internalGodelTripleCycleEnumeration
    simpa only [internalGodelUnaryValue_three] using internalGodelTripleCycleEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (4 : V) (w ‘ (0 : V))) internalGodelTripleSwapEnumeration
    simpa only [internalGodelUnaryValue_four] using internalGodelTripleSwapEnumeration_deterministic (V := V)

/-- All ten entries have bounded-source production. The original five
full-source producers enter only through the one-way forgetting adapter. -/
theorem internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (2 : V)
      (internalGodelSuppliedBinaryEnumeratorFixed i)
      (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact IsInternalSetBoundedSourceProduction.of_enumerator internalGodelDoubletonEnumeration_production
  · exact internalGodelProdEnumeration_boundedSourceProduction
  · exact internalGodelMembershipRestrictionEnumeration_boundedSourceProduction
  · exact IsInternalSetBoundedSourceProduction.of_enumerator internalGodelDiffEnumeration_production
  · exact IsInternalSetBoundedSourceProduction.of_enumerator internalGodelInterEnumeration_production

theorem internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (1 : V)
      (internalGodelSuppliedUnaryEnumeratorFixed i)
      (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact IsInternalSetBoundedSourceProduction.of_enumerator internalGodelSUnionEnumeration_production
  · exact IsInternalSetBoundedSourceProduction.of_enumerator internalGodelDomainEnumeration_production
  · exact internalGodelInverseEnumeration_boundedSourceProduction
  · exact internalGodelTripleCycleEnumeration_boundedSourceProduction
  · exact internalGodelTripleSwapEnumeration_boundedSourceProduction

private noncomputable def suppliedDispatchFive (E : Fin 5 → V → V → V → V → V)
    (o X n t p : V) : V :=
  if o = 0 then E 0 X n t p else if o = 1 then E 1 X n t p
  else if o = 2 then E 2 X n t p else if o = 3 then E 3 X n t p
  else if o = 4 then E 4 X n t p else internalSetFalsum

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem supplied_ite_definable {m : ℕ}
    (P : (Fin m → V) → Prop) (f g : (Fin m → V) → V)
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ (fun v ↦ if P v then f v else g v) := by
  apply (((hP.retraction Fin.succ).and hf).or
    ((hP.retraction Fin.succ).not.and hg)).of_iff
  intro v
  by_cases h : P (v ·.succ) <;> simp only [h,if_pos,if_neg,true_and,false_and,
    not_true_eq_false,not_false_eq_true,or_false,false_or]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem suppliedDispatchFive_definable
    (E : Fin 5 → V → V → V → V → V)
    (hE : ∀ i, ℒₛₑₜ-function₄[V] (E i)) :
    Language.DefinableFunction₅ ℒₛₑₜ (suppliedDispatchFive E) := by
  have hBranch (i : Fin 5) :
      Language.DefinableFunction ℒₛₑₜ
        (fun v : Fin 5 → V ↦ E i (v 1) (v 2) (v 3) (v 4)) := by
    letI := hE i
    exact Language.DefinableFunction₄.comp (F := E i)
      (.projection 1) (.projection 2) (.projection 3) (.projection 4)
  have hTest (a : V) :
      Language.Definable ℒₛₑₜ (fun v : Fin 5 → V ↦ v 0 = a) :=
    Language.DefinableRel.comp (.projection 0) (.const a)
  exact supplied_ite_definable _ _ _ (hTest 0) (hBranch 0)
    (supplied_ite_definable _ _ _ (hTest 1) (hBranch 1)
      (supplied_ite_definable _ _ _ (hTest 2) (hBranch 2)
        (supplied_ite_definable _ _ _ (hTest 3) (hBranch 3)
          (supplied_ite_definable _ _ _ (hTest 4) (hBranch 4) (.const internalSetFalsum)))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem suppliedDispatchFive_eq_fixed
    (E : Fin 5 → V → V → V → V → V) (i : Fin 5) :
    suppliedDispatchFive E (i.val : V) = E i := by
  have hNe (a b : ℕ) (h : a ≠ b) : (a : V) ≠ (b : V) :=
    (SetSyntaxQuotation.natCode_eq_iff a b).not.mpr h
  fin_cases i
  · change suppliedDispatchFive E (0 : V) = E 0
    funext X n t p
    unfold suppliedDispatchFive
    rw [if_pos rfl]
  · change suppliedDispatchFive E (1 : V) = E 1
    funext X n t p
    have h0 : (1 : V) ≠ (0 : V) := hNe 1 0 (by decide)
    unfold suppliedDispatchFive
    rw [if_neg h0,if_pos rfl]
  · change suppliedDispatchFive E (2 : V) = E 2
    funext X n t p
    have h0 : (2 : V) ≠ (0 : V) := hNe 2 0 (by decide)
    have h1 : (2 : V) ≠ (1 : V) := hNe 2 1 (by decide)
    unfold suppliedDispatchFive
    rw [if_neg h0,if_neg h1,if_pos rfl]
  · change suppliedDispatchFive E (3 : V) = E 3
    funext X n t p
    have h0 : (3 : V) ≠ (0 : V) := hNe 3 0 (by decide)
    have h1 : (3 : V) ≠ (1 : V) := hNe 3 1 (by decide)
    have h2 : (3 : V) ≠ (2 : V) := hNe 3 2 (by decide)
    unfold suppliedDispatchFive
    rw [if_neg h0,if_neg h1,if_neg h2,if_pos rfl]
  · change suppliedDispatchFive E (4 : V) = E 4
    funext X n t p
    have h0 : (4 : V) ≠ (0 : V) := hNe 4 0 (by decide)
    have h1 : (4 : V) ≠ (1 : V) := hNe 4 1 (by decide)
    have h2 : (4 : V) ≠ (2 : V) := hNe 4 2 (by decide)
    have h3 : (4 : V) ≠ (3 : V) := hNe 4 3 (by decide)
    unfold suppliedDispatchFive
    rw [if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos rfl]

/-- Total native opcode dispatch. Invalid raw labels return native false;
the literal production matrix below deliberately rejects those labels. -/
noncomputable def internalGodelSuppliedBinaryEnumerator (o X n t p : V) : V :=
  if o = 0 then internalGodelSuppliedBinaryEnumeratorFixed 0 X n t p
  else if o = 1 then internalGodelSuppliedBinaryEnumeratorFixed 1 X n t p
  else if o = 2 then internalGodelSuppliedBinaryEnumeratorFixed 2 X n t p
  else if o = 3 then internalGodelSuppliedBinaryEnumeratorFixed 3 X n t p
  else if o = 4 then internalGodelSuppliedBinaryEnumeratorFixed 4 X n t p
  else internalSetFalsum

noncomputable def internalGodelSuppliedUnaryEnumerator (o X n t p : V) : V :=
  if o = 0 then internalGodelSuppliedUnaryEnumeratorFixed 0 X n t p
  else if o = 1 then internalGodelSuppliedUnaryEnumeratorFixed 1 X n t p
  else if o = 2 then internalGodelSuppliedUnaryEnumeratorFixed 2 X n t p
  else if o = 3 then internalGodelSuppliedUnaryEnumeratorFixed 3 X n t p
  else if o = 4 then internalGodelSuppliedUnaryEnumeratorFixed 4 X n t p
  else internalSetFalsum

instance internalGodelSuppliedBinaryEnumerator.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedBinaryEnumerator (V := V)) :=
  suppliedDispatchFive_definable _ (fun i ↦ internalGodelSuppliedBinaryEnumeratorFixed.definable i)

instance internalGodelSuppliedUnaryEnumerator.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedUnaryEnumerator (V := V)) :=
  suppliedDispatchFive_definable _ (fun i ↦ internalGodelSuppliedUnaryEnumeratorFixed.definable i)

theorem internalGodelSuppliedBinaryEnumerator_eq_fixed (i : Fin 5) :
    internalGodelSuppliedBinaryEnumerator (i.val : V) =
      internalGodelSuppliedBinaryEnumeratorFixed i :=
  suppliedDispatchFive_eq_fixed _ i

theorem internalGodelSuppliedUnaryEnumerator_eq_fixed (i : Fin 5) :
    internalGodelSuppliedUnaryEnumerator (i.val : V) =
      internalGodelSuppliedUnaryEnumeratorFixed i :=
  suppliedDispatchFive_eq_fixed _ i

theorem internalGodelSuppliedBinaryEnumerator_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue o (w ‘ (0 : V)) (w ‘ (1 : V)))
      (internalGodelSuppliedBinaryEnumerator o) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedBinaryEnumerator_eq_fixed]
  exact internalGodelSuppliedBinaryEnumeratorFixed_deterministic i

theorem internalGodelSuppliedUnaryEnumerator_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue o (w ‘ (0 : V)))
      (internalGodelSuppliedUnaryEnumerator o) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedUnaryEnumerator_eq_fixed]
  exact internalGodelSuppliedUnaryEnumeratorFixed_deterministic i

private def suppliedUniformWitness (φ : Fin 5 → Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((φ i).subst ![#0,#2,#3,#4,#5,#6])

private theorem suppliedUniformWitness_bounded
    (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (suppliedUniformWitness φ) := by
  have hDisj {m l : ℕ} (ψ : Fin m → Semisentence ℒₛₑₜ l)
      (hψ : ∀ i, IsMembershipBounded (ψ i)) : IsMembershipBounded (Matrix.disj ψ) := by
    induction m with
    | zero => exact .falsum
    | succ m ih => exact .or (hψ 0) (ih (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ))
  exact hDisj _ (fun i ↦ .and (boundedNumeralGraph_membershipBounded _ _)
    ((hφ i).subst _))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem suppliedUniformWitness_eval
    (φ : Fin 5 → Semisentence ℒₛₑₜ 6) (e : Fin 7 → V) :
    V ⊧/e (suppliedUniformWitness φ) ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6] (φ i) := by
  have hSub (i : Fin 5) :
      V ⊧/e ((φ i).subst ![#0,#2,#3,#4,#5,#6]) ↔
        V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6] (φ i) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun j ↦ (![#0,#2,#3,#4,#5,#6] j :
        Semiterm ℒₛₑₜ Empty 7).valm V e Empty.elim) =
        ![e 0,e 2,e 3,e 4,e 5,e 6] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  simp only [suppliedUniformWitness,Matrix.disj_hom_prop,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,eval_boundedNumeralGraph_iff,
    Semiterm.val_bvar,hSub]


omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem suppliedUniformView_mono
    (codes : Fin 5 → V) (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 7)
    (hView : ∀ e : Fin 7 → V, (V ⊧/e ψ) ↔
      ∃ i : Fin 5, e 1 = codes i ∧ V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6] (φ i))
    (hMono : ∀ i : Fin 5, ∀ y X n t p C D : V, C ⊆ D →
      (V ⊧/![y,X,n,t,p,C] (φ i)) → (V ⊧/![y,X,n,t,p,D] (φ i)))
    (y o X n t p C D : V) (hCD : C ⊆ D)
    (h : V ⊧/![y,o,X,n,t,p,C] ψ) : V ⊧/![y,o,X,n,t,p,D] ψ := by
  have hData := (hView (show Fin 7 → V from ![y,o,X,n,t,p,C])).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,hi,hLeaf⟩ := hData
  have hLeafD : V ⊧/![y,X,n,t,p,D] (φ i) := hMono i y X n t p C D hCD hLeaf
  apply (hView (show Fin 7 → V from ![y,o,X,n,t,p,D])).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i,hi,hLeafD⟩

/-- A uniform object-level label test, in order y,o,X,n,t,p,C.
Unlike a meta-level family, the native opcode is an actual matrix argument. -/
def boundedInternalGodelSuppliedBinaryEnumeratorWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i).subst ![#0,#2,#3,#4,#5,#6])

def boundedInternalGodelSuppliedUnaryEnumeratorWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i).subst ![#0,#2,#3,#4,#5,#6])

theorem boundedInternalGodelSuppliedBinaryEnumeratorWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedBinaryEnumeratorWitness :=
  suppliedUniformWitness_bounded boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded

theorem boundedInternalGodelSuppliedUnaryEnumeratorWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedUnaryEnumeratorWitness :=
  suppliedUniformWitness_bounded boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedBinaryEnumeratorWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6]
          (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i) :=
  suppliedUniformWitness_eval boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness e

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedUnaryEnumeratorWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6]
          (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i) :=
  suppliedUniformWitness_eval boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness e

theorem boundedInternalGodelSuppliedBinaryEnumeratorWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedBinaryEnumeratorWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedBinaryEnumerator o X n t p := by
  obtain ⟨i,rfl,h⟩ := (eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff ![y,o,X,n,t,p,C]).mp h
  refine ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,?_⟩
  rw [internalGodelSuppliedBinaryEnumerator_eq_fixed]
  exact (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i).sound h

theorem boundedInternalGodelSuppliedUnaryEnumeratorWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedUnaryEnumeratorWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedUnaryEnumerator o X n t p := by
  obtain ⟨i,rfl,h⟩ := (eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff ![y,o,X,n,t,p,C]).mp h
  refine ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,?_⟩
  rw [internalGodelSuppliedUnaryEnumerator_eq_fixed]
  exact (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i).sound h

theorem boundedInternalGodelSuppliedBinaryEnumeratorWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedBinaryEnumeratorWitness) :
    V ⊧/![y,o,X,n,t,p,D] boundedInternalGodelSuppliedBinaryEnumeratorWitness := by
  refine suppliedUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedBinaryEnumeratorWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

theorem boundedInternalGodelSuppliedUnaryEnumeratorWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedUnaryEnumeratorWitness) :
    V ⊧/![y,o,X,n,t,p,D] boundedInternalGodelSuppliedUnaryEnumeratorWitness := by
  refine suppliedUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedUnaryEnumeratorWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

theorem internalGodelSuppliedBinaryEnumerator_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedBinaryEnumerator o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedBinaryEnumerator o X n t p,o,X,n,t,p,C]
          boundedInternalGodelSuppliedBinaryEnumeratorWitness := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedBinaryEnumerator_eq_fixed]
  obtain ⟨hy,C,hC,h⟩ := (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i).complete hX ht htHF hp
  exact ⟨hy,C,hC,(eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff
    ![internalGodelSuppliedBinaryEnumeratorFixed i X n t p,(i.val : V),X,n,t,p,C]).mpr ⟨i,rfl,h⟩⟩

theorem internalGodelSuppliedUnaryEnumerator_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedUnaryEnumerator o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedUnaryEnumerator o X n t p,o,X,n,t,p,C]
          boundedInternalGodelSuppliedUnaryEnumeratorWitness := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedUnaryEnumerator_eq_fixed]
  obtain ⟨hy,C,hC,h⟩ := (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i).complete hX ht htHF hp
  exact ⟨hy,C,hC,(eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff
    ![internalGodelSuppliedUnaryEnumeratorFixed i X n t p,(i.val : V),X,n,t,p,C]).mpr ⟨i,rfl,h⟩⟩

theorem internalGodelSuppliedBinaryEnumerator_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedBinaryEnumerator o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedBinaryEnumeratorWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedBinaryEnumerator_complete ho hX ht htHF hp).2
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalGodelSuppliedBinaryEnumeratorWitness_sound
      (y := y) (o := o) (X := X) (n := n) (t := t) (p := p) (C := C) h).2

theorem internalGodelSuppliedUnaryEnumerator_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedUnaryEnumerator o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedUnaryEnumeratorWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedUnaryEnumerator_complete ho hX ht htHF hp).2
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalGodelSuppliedUnaryEnumeratorWitness_sound
      (y := y) (o := o) (X := X) (n := n) (t := t) (p := p) (C := C) h).2

end LO.FirstOrder.SetTheory


