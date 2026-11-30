module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderStepSemantics
public import Foundation.FirstOrder.SetTheory.BoundedWellOrderOperations
public import Foundation.FirstOrder.SetTheory.LevyGodelClosureComplexity
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

private theorem orderingConj_bounded {ξ : Type*} {n m : ℕ}
    (p : Fin m → Semiformula ℒₛₑₜ ξ n) (hp : ∀ i, IsMembershipBounded (p i)) :
    IsMembershipBounded (Matrix.conj p) := by
  induction m with
  | zero => exact .verum
  | succ m ih => exact .and (hp 0) (ih _ (fun i ↦ hp i.succ))

private theorem orderingDisj_bounded {ξ : Type*} {n m : ℕ}
    (p : Fin m → Semiformula ℒₛₑₜ ξ n) (hp : ∀ i, IsMembershipBounded (p i)) :
    IsMembershipBounded (Matrix.disj p) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hp 0) (ih _ (fun i ↦ hp i.succ))

/-- An operation-code output is checked by intrinsic bounded decoding.
The finite labels are native sets; no arbitrary code is decoded externally. -/
def boundedGodelOrderingOutput {ξ : Type*} {n : ℕ} (z c : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedPairComponents #0 (boundedPairComponents #0
    (Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #0 ⋏
      ((boundedNumeralGraph 0 #1 ⋏ boundedGodelBinaryGraph i (boundedLiftTerm 6 z) #5 #3) ⋎
        (boundedNumeralGraph 1 #1 ⋏ boundedGodelUnaryGraph i (boundedLiftTerm 6 z) #5)))))

theorem boundedGodelOrderingOutput_membershipBounded {ξ : Type*} {n : ℕ}
    (z c : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelOrderingOutput z c) :=
  boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
    (boundedPairComponents_membershipBounded _ (orderingDisj_bounded _ (fun _i ↦
      .and (boundedNumeralGraph_membershipBounded _ _)
        (.or (.and (boundedNumeralGraph_membershipBounded _ _)
          (boundedGodelBinaryGraph_membershipBounded _ _ _ _))
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (boundedGodelUnaryGraph_membershipBounded _ _ _)))))))

/-- A bounded whole evaluation graph on a supplied domain and range bound.
Its intended domain consists of the actual well-formed operation codes. -/
def boundedGodelOrderingEvaluationGraph {ξ : Type*} {n : ℕ}
    (E D B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph E D B ⋏ membershipBall D (membershipBex (Rew.bShift B)
    (boundedPairMemGraph (boundedLiftTerm 2 E) #1 #0 ⋏ boundedGodelOrderingOutput #0 #1))

theorem boundedGodelOrderingEvaluationGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (E D B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelOrderingEvaluationGraph E D B) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball D (.bex _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedGodelOrderingOutput_membershipBounded _ _))))

/-- Sixteen concrete witnesses precede (output,old order,old carrier).
Every check is literal membership bounded, including whole evaluation. -/
def godelOrderingStepChecks : Fin 15 → Semisentence ℒₛₑₜ 19 :=
  ![boundedNumeralGraph 5 #0,
    boundedNumeralGraph 2 #1,
    boundedGodelMembershipRestrictionGraph #3 #0 #0,
    boundedGodelMembershipRestrictionGraph #4 #1 #1,
    boundedOrderProdGraph #5 #3 #0 #4 #1 #2,
    boundedProdGraph #6 #2 #18,
    boundedProdGraph #7 #6 #18,
    boundedOrderProdGraph #8 #5 #2 #17 #18 #6,
    boundedOrderProdGraph #9 #8 #6 #17 #18 #7,
    boundedGodelOrderingEvaluationGraph #10 #7 #11,
    boundedRangeGraph #11 #10,
    boundedGodelDiffGraph #12 #11 #18,
    boundedOrderedImageGraph #13 #9 #7 #10 #11,
    boundedRelationRestrictionGraph #14 #13 #12,
    boundedOrderedUnionGraph #16 #17 #18 #14 #12 #15]

def godelOrderingStepMatrix : Semisentence ℒₛₑₜ 19 := Matrix.conj godelOrderingStepChecks

private theorem orderingCheck0_bounded : IsMembershipBounded (godelOrderingStepChecks 0) :=
  boundedNumeralGraph_membershipBounded _ _
private theorem orderingCheck1_bounded : IsMembershipBounded (godelOrderingStepChecks 1) :=
  boundedNumeralGraph_membershipBounded _ _
private theorem orderingCheck2_bounded : IsMembershipBounded (godelOrderingStepChecks 2) :=
  boundedGodelMembershipRestrictionGraph_membershipBounded _ _ _
private theorem orderingCheck3_bounded : IsMembershipBounded (godelOrderingStepChecks 3) :=
  boundedGodelMembershipRestrictionGraph_membershipBounded _ _ _
private theorem orderingCheck4_bounded : IsMembershipBounded (godelOrderingStepChecks 4) :=
  boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
private theorem orderingCheck5_bounded : IsMembershipBounded (godelOrderingStepChecks 5) :=
  boundedProdGraph_membershipBounded _ _ _
private theorem orderingCheck6_bounded : IsMembershipBounded (godelOrderingStepChecks 6) :=
  boundedProdGraph_membershipBounded _ _ _
private theorem orderingCheck7_bounded : IsMembershipBounded (godelOrderingStepChecks 7) :=
  boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
private theorem orderingCheck8_bounded : IsMembershipBounded (godelOrderingStepChecks 8) :=
  boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
private theorem orderingCheck9_bounded : IsMembershipBounded (godelOrderingStepChecks 9) :=
  boundedGodelOrderingEvaluationGraph_membershipBounded _ _ _
private theorem orderingCheck10_bounded : IsMembershipBounded (godelOrderingStepChecks 10) :=
  boundedRangeGraph_membershipBounded _ _
private theorem orderingCheck11_bounded : IsMembershipBounded (godelOrderingStepChecks 11) :=
  boundedGodelDiffGraph_membershipBounded _ _ _
private theorem orderingCheck12_bounded : IsMembershipBounded (godelOrderingStepChecks 12) :=
  boundedOrderedImageGraph_membershipBounded _ _ _ _ _
private theorem orderingCheck13_bounded : IsMembershipBounded (godelOrderingStepChecks 13) :=
  boundedRelationRestrictionGraph_membershipBounded _ _ _
private theorem orderingCheck14_bounded : IsMembershipBounded (godelOrderingStepChecks 14) :=
  boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _

theorem godelOrderingStepMatrix_membershipBounded : IsMembershipBounded godelOrderingStepMatrix := by
  apply orderingConj_bounded
  exact Fin.cases orderingCheck0_bounded (Fin.cases orderingCheck1_bounded
    (Fin.cases orderingCheck2_bounded (Fin.cases orderingCheck3_bounded
    (Fin.cases orderingCheck4_bounded (Fin.cases orderingCheck5_bounded
    (Fin.cases orderingCheck6_bounded (Fin.cases orderingCheck7_bounded
    (Fin.cases orderingCheck8_bounded (Fin.cases orderingCheck9_bounded
    (Fin.cases orderingCheck10_bounded (Fin.cases orderingCheck11_bounded
    (Fin.cases orderingCheck12_bounded (Fin.cases orderingCheck13_bounded
    (Fin.cases orderingCheck14_bounded (fun i ↦ Fin.elim0 i)))))))))))))))

def godelOrderingStepFormula : Semisentence ℒₛₑₜ 3 := ∃⁰^[16] godelOrderingStepMatrix

private theorem orderingExsItr_sigma {n m : ℕ} {φ : Semisentence ℒₛₑₜ (n+m)}
    (hφ : IsLevyFormula.{0,v} 𝚺 1 φ) : IsLevyFormula.{0,v} 𝚺 1 (∃⁰^[m] φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact ih hφ.exs

theorem godelOrderingStepFormula_sigmaOne : IsLevyFormula.{0,v} 𝚺 1 godelOrderingStepFormula :=
  orderingExsItr_sigma ((IsLevyFormula.of_bounded 𝚺 godelOrderingStepMatrix_membershipBounded).of_zero)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedGodelOrderingOutput_raw {ξ : Type*} {n : ℕ}
    (z c : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelOrderingOutput z c) ↔
      ∃ p a : V, c.valm V e ε = ⟨p,a⟩ₖ ∧ ∃ l b : V, p = ⟨l,b⟩ₖ ∧
        ∃ o t : V, l = ⟨o,t⟩ₖ ∧ ∃ i : Fin 5, o = (i.val : V) ∧
          ((t = 0 ∧ z.valm V e ε = godelBinaryOperation i a b) ∨
            (t = 1 ∧ z.valm V e ε = godelUnaryOperation i a)) := by
  have hInner (p a l b o t : V) :
      Semiformula.Evalm V (o :> t :> l :> b :> p :> a :> e) ε
        (Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #0 ⋏
          ((boundedNumeralGraph 0 #1 ⋏ boundedGodelBinaryGraph i (boundedLiftTerm 6 z) #5 #3) ⋎
            (boundedNumeralGraph 1 #1 ⋏ boundedGodelUnaryGraph i (boundedLiftTerm 6 z) #5))) ↔
      ∃ i : Fin 5, o = (i.val : V) ∧
        ((t = 0 ∧ z.valm V e ε = godelBinaryOperation i a b) ∨
          (t = 1 ∧ z.valm V e ε = godelUnaryOperation i a)) := by
    have hLift : (boundedLiftTerm 6 z).valm V (o :> t :> l :> b :> p :> a :> e) ε =
        z.valm V e ε := eval_boundedLiftTerm 6 ![o,t,l,b,p,a] e ε z
    simp only [Matrix.disj_hom_prop,LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or,eval_boundedNumeralGraph_iff,
      eval_boundedGodelBinaryGraph,eval_boundedGodelUnaryGraph,hLift,Semiterm.val_bvar]
    rfl
  simp only [boundedGodelOrderingOutput,eval_boundedPairComponents,
    Semiterm.val_bvar,Matrix.cons_val_zero,hInner]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedGodelOrderingOutput {ξ : Type*} {n : ℕ}
    (z c : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) (S : V)
    (hc : c.valm V e ε ∈ godelOrderingCodeDomain S) :
    Semiformula.Evalm V e ε (boundedGodelOrderingOutput z c) ↔
      z.valm V e ε = godelOrderingCodeValue (c.valm V e ε) := by
  obtain ⟨p,hp,a,ha,hcEq⟩ := mem_prod_iff.mp hc
  obtain ⟨l,hl,b,hb,hpEq⟩ := mem_prod_iff.mp hp
  obtain ⟨o,ho,t,ht,hlEq⟩ := mem_prod_iff.mp hl
  obtain ⟨i,hi⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  obtain ⟨j,hj⟩ := (mem_natCast_iff_exists_fin 2 t).mp ht
  have hRaw := eval_boundedGodelOrderingOutput_raw z c e ε
  rw [hcEq,hpEq,hlEq,hi,hj] at hRaw ⊢
  rw [hRaw]
  have hTags (a b : Fin 5) : ((a.val : V) = (b.val : V)) ↔ a = b := by
    change SetSyntaxQuotation.natCode a.val = SetSyntaxQuotation.natCode b.val ↔ a = b
    rw [SetSyntaxQuotation.natCode_eq_iff]
    exact Fin.ext_iff.symm
  simp only [kpair_iff]
  fin_cases j <;> simp [and_assoc,hTags,godelOrderingCodeValue,godelOrderingLabelValue,
    internalGodelBinaryValue_fin,internalGodelUnaryValue_fin]

theorem eval_boundedGodelOrderingEvaluationGraph {ξ : Type*} {n : ℕ}
    (E D B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) (S : V)
    (hD : D.valm V e ε = godelOrderingCodeDomain S) :
    Semiformula.Evalm V e ε (boundedGodelOrderingEvaluationGraph E D B) ↔
      E.valm V e ε = godelOrderingEvaluation S ∧
        E.valm V e ε ∈ B.valm V e ε ^ D.valm V e ε := by
  have hRaw : Semiformula.Evalm V e ε (boundedGodelOrderingEvaluationGraph E D B) ↔
      E.valm V e ε ∈ B.valm V e ε ^ D.valm V e ε ∧
      ∀ c ∈ D.valm V e ε, ∃ z ∈ B.valm V e ε,
        ⟨c,z⟩ₖ ∈ E.valm V e ε ∧ z = godelOrderingCodeValue c := by
    rw [boundedGodelOrderingEvaluationGraph,LogicalConnective.HomClass.map_and,
      eval_boundedFunctionGraph_iff,eval_membershipBall]
    apply and_congr_right
    intro _hf
    apply forall_congr' (fun c ↦ imp_congr_right (fun hc ↦ ?_))
    rw [eval_membershipBex]
    have hShift : (Rew.bShift B).valm V (c :> e) ε = B.valm V e ε :=
      Semiterm.val_bShift c B
    rw [hShift]
    apply exists_congr (fun z ↦ and_congr_right (fun _hz ↦ ?_))
    rw [LogicalConnective.HomClass.map_and,eval_boundedPairMemGraph_iff,
      eval_boundedGodelOrderingOutput #0 #1 (z :> c :> e) ε S (hD ▸ hc)]
    have hLift : (boundedLiftTerm 2 E).valm V (z :> c :> e) ε = E.valm V e ε :=
      eval_boundedLiftTerm 2 ![z,c] e ε E
    rw [hLift]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hf,hRows⟩
    letI := IsFunction.of_mem hf
    refine ⟨?_,hf⟩
    have hGraph : E.valm V e ε = classFunctionRestriction godelOrderingCodeValue
        godelOrderingCodeValue.definable (D.valm V e ε) := by
      apply classFunctionRestriction_eq_of_graph godelOrderingCodeValue.definable
        (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
      intro c hc z
      obtain ⟨y,_hy,hcy,hy⟩ := hRows c hc
      constructor
      · intro hcz
        exact (IsFunction.unique (f := E.valm V e ε) hcz hcy).trans hy
      · intro hz
        exact hz.symm ▸ hy ▸ hcy
    rw [hGraph,hD]
    rfl
  · rintro ⟨hE,hf⟩
    refine ⟨hf,?_⟩
    intro c hc
    obtain ⟨z,hz,hcz⟩ := exists_of_mem_function hf c hc
    refine ⟨z,hz,hcz,?_⟩
    rw [hE] at hcz
    exact (kpair_mem_godelOrderingEvaluation.mp hcz).2

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordering_memRelOn_eq (X : V) :
    IsOrdinal.memRelOn X = membershipRestriction X X := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (IsOrdinal.memRelOn_subset_prod X p hp)
    exact kpair_mem_membershipRestriction_iff.mpr (IsOrdinal.kpair_mem_memRelOn_iff.mp hp)
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (membershipRestriction_subset_prod X X p hp)
    exact IsOrdinal.kpair_mem_memRelOn_iff.mpr (kpair_mem_membershipRestriction_iff.mp hp)

/-- The concrete finite witness list used for local completeness. This
does not include an omega operation hull or any transfinite history. -/
noncomputable def godelOrderingStepWitnesses (R S : V) : Fin 16 → V :=
  ![5,2,godelOrderingLabelDomain,IsOrdinal.memRelOn 5,IsOrdinal.memRelOn 2,
    godelOrderingLabelOrder,godelOrderingLabelDomain ×ˢ S,godelOrderingCodeDomain S,
    orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain R S,
    godelOrderingCodeOrder R S,godelOrderingEvaluation S,range (godelOrderingEvaluation S),
    godelOrderingNew S,
    orderedImageOrder (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S) (godelOrderingEvaluation S),
    orderedImageOrder (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ∩
      (godelOrderingNew S ×ˢ godelOrderingNew S),S ∪ godelOrderingNew S]

theorem godelOrderingStepMatrix_sound (e : Fin 19 → V) (ε : Empty → V)
    (h : Semiformula.Evalm V e ε godelOrderingStepMatrix) :
    e 16 = godelOrderingStep (e 17) (e 18) := by
  have hChecks : ∀ i : Fin 15, Semiformula.Evalm V e ε (godelOrderingStepChecks i) := by
    simpa only [godelOrderingStepMatrix,Matrix.conj_hom_prop] using h
  have h0 : e 0 = (5 : V) := (eval_boundedNumeralGraph_iff 5 #0 e ε).mp (hChecks 0)
  have h1 : e 1 = (2 : V) := (eval_boundedNumeralGraph_iff 2 #1 e ε).mp (hChecks 1)
  have h3raw := (eval_boundedGodelMembershipRestrictionGraph #3 #0 #0 e ε).mp (hChecks 2)
  have h4raw := (eval_boundedGodelMembershipRestrictionGraph #4 #1 #1 e ε).mp (hChecks 3)
  have h3 : e 3 = IsOrdinal.memRelOn 5 := by
    simpa only [Semiterm.val_bvar,h0,ordering_memRelOn_eq] using h3raw
  have h4 : e 4 = IsOrdinal.memRelOn 2 := by
    simpa only [Semiterm.val_bvar,h1,ordering_memRelOn_eq] using h4raw
  have hLabel := (eval_boundedOrderProdGraph #5 #3 #0 #4 #1 #2 e ε).mp (hChecks 4)
  have h2 : e 2 = godelOrderingLabelDomain := by
    simpa only [Semiterm.val_bvar,h0,h1,godelOrderingLabelDomain] using hLabel.1
  have h5 : e 5 = godelOrderingLabelOrder := by
    simpa only [Semiterm.val_bvar,h3,h0,h4,h1,godelOrderingLabelOrder] using hLabel.2
  have h6 : e 6 = godelOrderingLabelDomain ×ˢ e 18 := by
    simpa only [Semiterm.val_bvar,h2] using (eval_boundedProdGraph_iff #6 #2 #18 e ε).mp (hChecks 5)
  have h7 : e 7 = godelOrderingCodeDomain (e 18) := by
    simpa only [Semiterm.val_bvar,h6,godelOrderingCodeDomain] using
      (eval_boundedProdGraph_iff #7 #6 #18 e ε).mp (hChecks 6)
  have h8 : e 8 = orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain (e 17) (e 18) := by
    simpa only [Semiterm.val_bvar,h5,h2] using
      ((eval_boundedOrderProdGraph #8 #5 #2 #17 #18 #6 e ε).mp (hChecks 7)).2
  have h9 : e 9 = godelOrderingCodeOrder (e 17) (e 18) := by
    simpa only [Semiterm.val_bvar,h8,h6,godelOrderingCodeOrder] using
      ((eval_boundedOrderProdGraph #9 #8 #6 #17 #18 #7 e ε).mp (hChecks 8)).2
  have h10 : e 10 = godelOrderingEvaluation (e 18) := ((eval_boundedGodelOrderingEvaluationGraph #10 #7 #11 e ε (e 18) h7).mp
    (hChecks 9)).1
  have hRange : e 11 = range (e 10) := (eval_boundedRangeGraph_iff #11 #10 e ε).mp (hChecks 10)
  have h11 : e 11 = range (godelOrderingEvaluation (e 18)) := by
    simpa only [h10] using hRange
  have h12 : e 12 = godelOrderingNew (e 18) := by
    simpa only [Semiterm.val_bvar,h11,godelOrderingNew] using
      (eval_boundedGodelDiffGraph #12 #11 #18 e ε).mp (hChecks 11)
  have h13 : e 13 = orderedImageOrder (godelOrderingCodeOrder (e 17) (e 18))
      (godelOrderingCodeDomain (e 18)) (godelOrderingEvaluation (e 18)) := by
    simpa only [Semiterm.val_bvar,h9,h7,h10] using
      (eval_boundedOrderedImageGraph #13 #9 #7 #10 #11 e ε hRange).mp (hChecks 12)
  have h14 : e 14 = e 13 ∩ (e 12 ×ˢ e 12) :=
    (eval_boundedRelationRestrictionGraph #14 #13 #12 e ε).mp (hChecks 13)
  have hFinal : e 16 = orderedUnionRel (e 17) (e 18) (e 14) (e 12) :=
    ((eval_boundedOrderedUnionGraph #16 #17 #18 #14 #12 #15 e ε).mp (hChecks 14)).2
  simpa only [h14,h13,h12,godelOrderingStep] using hFinal

theorem godelOrderingStepWitnesses_matrix (e : Fin 3 → V) (ε : Empty → V)
    (hT : e 0 = godelOrderingStep (e 1) (e 2)) :
    Semiformula.Evalm V (Matrix.appendr (godelOrderingStepWitnesses (e 1) (e 2)) e) ε
      godelOrderingStepMatrix := by
  let a := Matrix.appendr (godelOrderingStepWitnesses (e 1) (e 2)) e
  change Semiformula.Evalm V a ε (Matrix.conj godelOrderingStepChecks)
  simp only [Matrix.conj_hom_prop]
  intro i
  fin_cases i
  · exact (eval_boundedNumeralGraph_iff 5 #0 a ε).mpr rfl
  · exact (eval_boundedNumeralGraph_iff 2 #1 a ε).mpr rfl
  · exact (eval_boundedGodelMembershipRestrictionGraph #3 #0 #0 a ε).mpr (ordering_memRelOn_eq 5)
  · exact (eval_boundedGodelMembershipRestrictionGraph #4 #1 #1 a ε).mpr (ordering_memRelOn_eq 2)
  · exact (eval_boundedOrderProdGraph #5 #3 #0 #4 #1 #2 a ε).mpr ⟨rfl,rfl⟩
  · exact (eval_boundedProdGraph_iff #6 #2 #18 a ε).mpr rfl
  · exact (eval_boundedProdGraph_iff #7 #6 #18 a ε).mpr rfl
  · exact (eval_boundedOrderProdGraph #8 #5 #2 #17 #18 #6 a ε).mpr ⟨rfl,rfl⟩
  · exact (eval_boundedOrderProdGraph #9 #8 #6 #17 #18 #7 a ε).mpr ⟨rfl,rfl⟩
  · exact (eval_boundedGodelOrderingEvaluationGraph #10 #7 #11 a ε (e 2) rfl).mpr
      ⟨rfl,godelOrderingEvaluation_mem_function (e 2)⟩
  · exact (eval_boundedRangeGraph_iff #11 #10 a ε).mpr rfl
  · exact (eval_boundedGodelDiffGraph #12 #11 #18 a ε).mpr rfl
  · exact (eval_boundedOrderedImageGraph #13 #9 #7 #10 #11 a ε rfl).mpr rfl
  · exact (eval_boundedRelationRestrictionGraph #14 #13 #12 a ε).mpr rfl
  · exact (eval_boundedOrderedUnionGraph #16 #17 #18 #14 #12 #15 a ε).mpr ⟨rfl,hT⟩

theorem eval_godelOrderingStepFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) := by
  rw [godelOrderingStepFormula,Semiformula.eval_exsItr]
  constructor
  · rintro ⟨w,hw⟩
    exact godelOrderingStepMatrix_sound (Matrix.appendr w e) ε hw
  · intro h
    exact ⟨godelOrderingStepWitnesses (e 1) (e 2),godelOrderingStepWitnesses_matrix e ε h⟩

private theorem ordering_appendr_mem {W : Type*} {P : W → Prop} {n m : ℕ}
    (w : Fin m → W) (e : Fin n → W) (hw : ∀ i, P (w i)) (he : ∀ i, P (e i)) :
    ∀ i, P (Matrix.appendr w e i) := by
  induction m with
  | zero => simpa only [Matrix.empty_eq,Matrix.appendr_nil] using he
  | succ m ih =>
    have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [← hSplit,Matrix.appendr_cons]
    exact Fin.cases (hw 0) (ih _ (fun i ↦ hw i.succ))

private theorem ordering_evalInSet_exsItr {W : Type*} [SetStructure W]
    {n m : ℕ} (M : W) (e : Fin n → W) (φ : Semisentence ℒₛₑₜ (n+m)) :
    evalInSet M e Empty.elim (∃⁰^[m] φ) ↔
      ∃ w : Fin m → W, (∀ i, w i ∈ M) ∧
        evalInSet M (Matrix.appendr w e) Empty.elim φ := by
  induction m with
  | zero =>
    constructor
    · intro h
      exact ⟨![],fun i ↦ Fin.elim0 i,by simpa only [Matrix.appendr_nil] using h⟩
    · rintro ⟨w,_hw,h⟩
      simpa only [Matrix.empty_eq,Matrix.appendr_nil] using h
  | succ m ih =>
    rw [exsItr_succ,ih]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨x,hx,hφ⟩ := (evalInSet_exs_iff _ _ _ _).mp h
      exact ⟨x :> w,Fin.cases hx hw,by simpa only [Matrix.appendr_cons] using hφ⟩
    · rintro ⟨w,hw,hφ⟩
      refine ⟨(fun i ↦ w i.succ),(fun i ↦ hw i.succ),?_⟩
      apply (evalInSet_exs_iff _ _ _ _).mpr
      refine ⟨w 0,hw 0,?_⟩
      have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← Matrix.appendr_cons,hSplit]
      exact hφ

/-- Literal bounded certificates are locally sound without any local
axioms or assumption that the concrete certificate exists in the carrier. -/
theorem evalInSet_godelOrderingStepFormula_sound {M : V} (hTrans : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (h : evalInSet M e Empty.elim godelOrderingStepFormula) :
    e 0 = godelOrderingStep (e 1) (e 2) := by
  obtain ⟨w,hw,hMatrix⟩ := (ordering_evalInSet_exsItr (m := 16) M e godelOrderingStepMatrix).mp h
  have hAbs := godelOrderingStepMatrix_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (Matrix.appendr w e) Empty.elim
    (ordering_appendr_mem w e hw he) (fun i ↦ nomatch i)
  exact godelOrderingStepMatrix_sound _ Empty.elim (hAbs.mp hMatrix)

/-- Exact local graph semantics needs only the displayed finite family
of actual witnesses. It does not follow merely from global Delta-one
classification, and no whole omega closure or local ZF model is assumed. -/
theorem evalInSet_godelOrderingStepFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hWitnesses : ∀ i, godelOrderingStepWitnesses (e 1) (e 2) i ∈ M) :
    evalInSet M e Empty.elim godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) := by
  refine ⟨evalInSet_godelOrderingStepFormula_sound hTrans e he,?_⟩
  intro h
  apply (ordering_evalInSet_exsItr (m := 16) M e godelOrderingStepMatrix).mpr
  refine ⟨godelOrderingStepWitnesses (e 1) (e 2),hWitnesses,?_⟩
  have hAbs := godelOrderingStepMatrix_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb)
    (Matrix.appendr (godelOrderingStepWitnesses (e 1) (e 2)) e) Empty.elim
    (ordering_appendr_mem _ e hWitnesses he) (fun i ↦ nomatch i)
  exact hAbs.mpr (godelOrderingStepWitnesses_matrix e Empty.elim h)

theorem godelOrderingStepFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingStepFormula ∧
      IsLevyFormula.{0,v} 𝚷 1 godelOrderingStepFormula := by
  apply godelOrderingStepFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε P Q hP hQ
    exact ((eval_godelOrderingStepFormula (P :> e) ε).mp hP).trans
      ((eval_godelOrderingStepFormula (Q :> e) ε).mp hQ).symm
  · intro V _ _ _ _ e ε
    exact ⟨godelOrderingStep (e 0) (e 1),(eval_godelOrderingStepFormula _ ε).mpr rfl⟩

end LO.FirstOrder.SetTheory
