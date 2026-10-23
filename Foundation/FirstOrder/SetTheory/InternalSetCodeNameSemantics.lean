module

public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameGrammar
public import Foundation.FirstOrder.SetTheory.TransitiveSetPrimitiveEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Natural leaves and doubleton closure place every native code-tree
value in A. No external decoding or finiteness assumption is used. -/
theorem IsInternalSetCodeTree.mem_of_omega_subset_doubleton_closed {A p : V}
    (hp : IsInternalSetCodeTree p) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A) : p ∈ A := by
  refine hp.induction (fun p ↦ p ∈ A) (by definability)
    (fun n hn ↦ hOmega n hn) ?_
  intro x y _hx _hy hx hy
  simpa [kpair, ← pair_eq_doubleton] using
    hPair (doubleton x x) (hPair x hx x hx) (doubleton x y) (hPair x hx y hy)


private theorem codeName_correct_predicate_definable (A : V) :
    ℒₛₑₜ-predicate[V] (fun p ↦ ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName p) z ↔ z = p) := by
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.biconditional
    · exact Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction₁.comp (F := internalSetCodeName)
          (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction.projection 0)
    · definability

/-- A native successor-name has the intended one-witness semantics.
The child code may be any valid closed unary native formula. -/
theorem internalSetEval_succName {A a z : V} (hA : IsTransitive A)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetSuccName a) ↔
      ∃ x ∈ A, InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x]) a ∧ z = succ x := by
  have hv := quoteInternalAssignment_valid (A := A) ![z] (by simp [hz])
  have hCallA : IsInternalSetFormula (∅ : V) (2 : V)
      (internalSetClosedGraphCall (m := 2) ![0] a) := ha.closedGraphCall ![0]
  have hSucc := isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc
  have hCallS := hSucc.closedGraphCall (m := 2) ![1, 0]
  rw [internalSetSuccName, internalSetEval_exs hv
    (isInternalSetFormula_and_iff.mpr ⟨hCallA, hCallS⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have he : ∀ i : Fin 2, (![x, z] : Fin 2 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x, z])
      (internalSetAnd _ _) ↔ _
  rw [internalSetEval_and (quoteInternalAssignment_valid ![x, z] he) hCallA hCallS,
    internalSetEval_closedGraphCall_quoteAssignment ![0] ha ![x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![1, 0] hSucc ![x, z] he]
  simp only [Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_eq]
  rw [internalSetEval_quote_isSucc hA ![z, x] (by simp [Fin.forall_fin_succ, hx, hz])]
  rfl

/-- Doubleton closure supplies the actual intermediate witnesses in the
literal pair graph. No set-theory axioms are required inside A. -/
theorem internalSetEval_pairName {A a b z : V} (hA : IsTransitive A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetPairName a b) ↔
      ∃ x ∈ A, ∃ y ∈ A,
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x]) a ∧
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y]) b ∧ z = ⟨x, y⟩ₖ := by
  have hv := quoteInternalAssignment_valid (A := A) ![z] (by simp [hz])
  have hCallA : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![1] a) := ha.closedGraphCall ![1]
  have hCallB : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![0] b) := hb.closedGraphCall ![0]
  have hKPair := isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn
  have hCallK := hKPair.closedGraphCall (m := 3) ![2, 1, 0]
  have hBC := isInternalSetFormula_and_iff.mpr ⟨hCallB, hCallK⟩
  have hBody := isInternalSetFormula_and_iff.mpr ⟨hCallA, hBC⟩
  rw [internalSetPairName, internalSetEval_exs hv
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hBody⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have hxz : ∀ i : Fin 2, (![x, z] : Fin 2 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x, z])
    (internalSetExs _) ↔ _
  rw [internalSetEval_exs (quoteInternalAssignment_valid ![x, z] hxz) hBody]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have he : ∀ i : Fin 3, (![y, x, z] : Fin 3 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hy, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y, x, z])
      (internalSetAnd _ (internalSetAnd _ _)) ↔ _
  have hv3 := quoteInternalAssignment_valid ![y, x, z] he
  rw [internalSetEval_and hv3 hCallA hBC, internalSetEval_and hv3 hCallB hCallK,
    internalSetEval_closedGraphCall_quoteAssignment ![1] ha ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![0] hb ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![2, 1, 0] hKPair ![y, x, z] he]
  simp only [Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_eq]
  rw [internalSetEval_quote_kpair hA hPair ![z, x, y]
    (by simp [Fin.forall_fin_succ, hz, hx, hy])]
  rfl

/-- Correct naming of every native natural, including internally
nonstandard naturals. The induction property is first-order definable. -/
theorem internalSetEval_codeName_of_nat {A n z : V} (hA : IsTransitive A)
    (hOmega : (ω : V) ⊆ A) (hn : n ∈ (ω : V)) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetCodeName n) ↔ z = n := by
  have hAll : ∀ n ∈ (ω : V), ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName n) z ↔ z = n := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ z ∈ A, InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName n) z ↔ z = n)
      (codeName_correct_predicate_definable A)
    · intro z hz
      change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
        (internalSetCodeName (0 : V)) ↔ z = (0 : V)
      rw [show (0 : V) = ∅ from rfl, internalSetCodeName_empty]
      exact internalSetEval_quote_isEmpty hA ![z] (by simp [hz])
    · intro i hi ih z hz
      change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
        (internalSetCodeName (succ i)) ↔ z = succ i
      rw [internalSetCodeName_succ hi,
        internalSetEval_succName hA (internalSetCodeName_formula i) hz]
      constructor
      · rintro ⟨x, hx, hEval, hEq⟩
        have hxi : x = i := (ih x hx).mp hEval
        exact hxi ▸ hEq
      · intro hEq
        exact ⟨i, hOmega i hi, (ih i (hOmega i hi)).mpr rfl, hEq⟩
  exact hAll n hn z hz

/-- Actual native naming correctness on certified code trees. The carrier
need only be transitive, contain omega pointwise, and be doubleton-closed;
it is not assumed to be a model of ZF. Arbitrary HF graphs are not covered. -/
theorem internalSetEval_codeName {A p z : V} (hp : IsInternalSetCodeTree p)
    (hA : IsTransitive A) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetCodeName p) ↔ z = p := by
  have hAll : ∀ z ∈ A, InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName p) z ↔ z = p := by
    refine hp.induction
      (fun p ↦ ∀ z ∈ A, InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName p) z ↔ z = p)
      (codeName_correct_predicate_definable A) ?_ ?_
    · intro n hn z hz
      exact internalSetEval_codeName_of_nat hA hOmega hn hz
    · intro x y hx hy ihx ihy z hz
      change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
        (internalSetCodeName ⟨x, y⟩ₖ) ↔ z = ⟨x, y⟩ₖ
      rw [internalSetCodeName_kpair,
        internalSetEval_pairName hA hPair (internalSetCodeName_formula x)
          (internalSetCodeName_formula y) hz]
      constructor
      · rintro ⟨u, hu, v, hv, hEu, hEv, hEq⟩
        have hux : u = x := (ihx u hu).mp hEu
        have hvy : v = y := (ihy v hv).mp hEv
        exact hvy ▸ hux ▸ hEq
      · intro hEq
        have hxA := hx.mem_of_omega_subset_doubleton_closed hOmega hPair
        have hyA := hy.mem_of_omega_subset_doubleton_closed hOmega hPair
        exact ⟨x, hxA, y, hyA, (ihx x hxA).mpr rfl, (ihy y hyA).mpr rfl, hEq⟩
  exact hAll z hz

/-- Formula-code specialization still permits arbitrary native syntax. -/
theorem IsInternalSetFormula.eval_codeName {A n p z : V}
    (hp : IsInternalSetFormula (ω : V) n p) (hA : IsTransitive A)
    (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetCodeName p) ↔ z = p :=
  internalSetEval_codeName hp.codeTree hA hOmega hPair hz

end LO.FirstOrder.SetTheory

