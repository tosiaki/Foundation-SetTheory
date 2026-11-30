module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionHistoryBounded
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionCallHistory
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionPrimitiveCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionNativeConstructors
public import Foundation.FirstOrder.SetTheory.InternalSetBinaryBodyCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetComponentBodyCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Variable step: an actual native index, the exact map value (even for
a raw map), and an instantiation certificate. X,H,c,n,t,p,y,C. -/
def boundedInternalGodelVariableCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedWitnessBlock 3 #7
    (boundedGodelVarConstructor #5 #0 ⋏
      (boundedValueGraph #1 #7 #0 ⋏
        boundedInternalSetBodyInstantiationWitness.subst ![#9,#3,#6,#1,#8,#2]))

theorem boundedInternalGodelVariableCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelVariableCallRow :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedGodelVarConstructor_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)))

/-- Unary step. Use the identity component map and the one-variable
body lift, with an actual child record for the resulting continuation. -/
def boundedInternalGodelUnaryCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedWitnessBlock 8 #7
    (boundedGodelNativeUnaryConstructor #10 #0 #1 ⋏
      (boundedInsertGraph #2 #11 #11 ⋏
        ((boundedInternalSetComponentArgumentMapWitness 1).subst ![#3,#15] ⋏
          ((boundedInternalSetBodyLiftWitness 1).subst ![#4,#8,#11,#13,#6] ⋏
            (boundedInternalGodelSuppliedUnaryBodyWitness.subst ![#5,#0,#8,#2,#3,#4,#7] ⋏
              boundedInternalGodelCallIn.subst ![#9,#1,#11,#12,#5,#14,#15])))))

theorem boundedInternalGodelUnaryCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelUnaryCallRow :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedGodelNativeUnaryConstructor_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and ((boundedInternalSetComponentArgumentMapWitness_membershipBounded 1).subst _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 1).subst _)
            (.and (boundedInternalGodelSuppliedUnaryBodyWitness_membershipBounded.subst _)
              (boundedInternalGodelCallIn_membershipBounded.subst _))))))

/-- Binary step. The right record's actual output Q is the continuation
of the left record, not a value read from the reference compiler. -/
def boundedInternalGodelBinaryCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedWitnessBlock 14 #7
    (boundedGodelNativeBinaryConstructor #16 #0 #1 #2 ⋏
      (boundedInsertGraph #3 #17 #17 ⋏ boundedInsertGraph #4 #3 #3 ⋏
        ((boundedInternalSetBodyLiftWitness 2).subst ![#5,#14,#17,#19,#10] ⋏
          (boundedInternalSetBinaryBoundArgumentMapWitness.subst ![#6,#11] ⋏
            (boundedInternalSetShiftMapContainerWitness.subst ![#7,#14,#17,#18,#12] ⋏
              (boundedInternalGodelSuppliedBinaryBodyWitness.subst ![#8,#0,#14,#4,#6,#5,#13] ⋏
                (boundedInternalGodelCallIn.subst ![#15,#2,#3,#7,#8,#9,#21] ⋏
                  boundedInternalGodelCallIn.subst ![#15,#1,#17,#18,#9,#20,#21])))))))

theorem boundedInternalGodelBinaryCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelBinaryCallRow :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedGodelNativeBinaryConstructor_membershipBounded _ _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 2).subst _)
            (.and (boundedInternalSetBinaryBoundArgumentMapWitness_membershipBounded.subst _)
              (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
                (.and (boundedInternalGodelSuppliedBinaryBodyWitness_membershipBounded.subst _)
                  (.and (boundedInternalGodelCallIn_membershipBounded.subst _)
                    (boundedInternalGodelCallIn_membershipBounded.subst _)))))))))

def boundedInternalGodelCompilationCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedInternalGodelVariableCallRow ⋎
    (boundedInternalGodelBinaryCallRow ⋎ boundedInternalGodelUnaryCallRow)

theorem boundedInternalGodelCompilationCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelCompilationCallRow :=
  .or boundedInternalGodelVariableCallRow_membershipBounded
    (.or boundedInternalGodelBinaryCallRow_membershipBounded
      boundedInternalGodelUnaryCallRow_membershipBounded)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem compile_row_val_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem compile_row_val_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalGodelVariableCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelVariableCallRow ↔
      ∃ w : Fin 3 → V, (∀ i, w i ∈ e 7) ∧ e 2 = internalGodelVar (w 0) ∧
        w 1 = (e 4) ‘ (w 0) ∧
        V ⊧/![e 6,e 0,e 3,w 1,e 5,w 2] boundedInternalSetBodyInstantiationWitness := by
  simp only [boundedInternalGodelVariableCallRow,eval_boundedWitnessBlock,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedGodelVarConstructor,eval_boundedValueGraph_iff,
    Semiformula.eval_substs,compile_row_val_cons,compile_row_val_empty,Semiterm.val_bvar]
  rfl

theorem eval_boundedInternalGodelUnaryCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelUnaryCallRow ↔
      ∃ w : Fin 8 → V, (∀ i, w i ∈ e 7) ∧
        e 2 = internalGodelUnary (w 0) (w 1) ∧ w 2 = succ (e 3) ∧
        (V ⊧/![w 3,e 7] (boundedInternalSetComponentArgumentMapWitness 1)) ∧
        (V ⊧/![w 4,e 0,e 3,e 5,w 6] (boundedInternalSetBodyLiftWitness 1)) ∧
        (V ⊧/![w 5,w 0,e 0,w 2,w 3,w 4,w 7] boundedInternalGodelSuppliedUnaryBodyWitness) ∧
        V ⊧/![e 1,w 1,e 3,e 4,w 5,e 6,e 7] boundedInternalGodelCallIn := by
  simp only [boundedInternalGodelUnaryCallRow,eval_boundedWitnessBlock,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedGodelNativeUnaryConstructor,eval_boundedInsertGraph_iff,
    Semiformula.eval_substs,compile_row_val_cons,compile_row_val_empty,Semiterm.val_bvar,succ]
  rfl

theorem eval_boundedInternalGodelBinaryCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelBinaryCallRow ↔
      ∃ w : Fin 14 → V, (∀ i, w i ∈ e 7) ∧
        e 2 = internalGodelBinary (w 0) (w 1) (w 2) ∧
        w 3 = succ (e 3) ∧ w 4 = succ (w 3) ∧
        (V ⊧/![w 5,e 0,e 3,e 5,w 10] (boundedInternalSetBodyLiftWitness 2)) ∧
        (V ⊧/![w 6,w 11] boundedInternalSetBinaryBoundArgumentMapWitness) ∧
        (V ⊧/![w 7,e 0,e 3,e 4,w 12] boundedInternalSetShiftMapContainerWitness) ∧
        (V ⊧/![w 8,w 0,e 0,w 4,w 6,w 5,w 13] boundedInternalGodelSuppliedBinaryBodyWitness) ∧
        (V ⊧/![e 1,w 2,w 3,w 7,w 8,w 9,e 7] boundedInternalGodelCallIn) ∧
        V ⊧/![e 1,w 1,e 3,e 4,w 9,e 6,e 7] boundedInternalGodelCallIn := by
  simp only [boundedInternalGodelBinaryCallRow,eval_boundedWitnessBlock,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedGodelNativeBinaryConstructor,eval_boundedInsertGraph_iff,
    Semiformula.eval_substs,compile_row_val_cons,compile_row_val_empty,Semiterm.val_bvar,succ]
  rfl


omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalGodelCompilationCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelCompilationCallRow ↔
      (V ⊧/e boundedInternalGodelVariableCallRow) ∨
      (V ⊧/e boundedInternalGodelBinaryCallRow) ∨
      (V ⊧/e boundedInternalGodelUnaryCallRow) := by
  simp only [boundedInternalGodelCompilationCallRow,LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.or_eq]

/-- A shared support contains a separate support for each row. The
literal row certificate is checked with its own original support. -/
def boundedInternalGodelCompilationCallCertificate : Semisentence ℒₛₑₜ 8 :=
  membershipBex #7 (boundedInternalGodelCompilationCallRow.subst ![#1,#2,#3,#4,#5,#6,#7,#0])

theorem boundedInternalGodelCompilationCallCertificate_membershipBounded :
    IsMembershipBounded boundedInternalGodelCompilationCallCertificate :=
  .bex _ (boundedInternalGodelCompilationCallRow_membershipBounded.subst _)

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalGodelCompilationCallCertificate_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelCompilationCallCertificate ↔
      ∃ C ∈ e 7, V ⊧/![e 0,e 1,e 2,e 3,e 4,e 5,e 6,C]
        boundedInternalGodelCompilationCallRow := by
  simp only [boundedInternalGodelCompilationCallCertificate,eval_membershipBex,
    Semiformula.eval_substs,compile_row_val_cons,compile_row_val_empty,Semiterm.val_bvar,
    Matrix.cons_val]


/-- A transitive support containing H contains the intermediate pairs
of every actual call, without any assumption about its local check. -/
theorem eval_boundedInternalGodelCallIn_of_transitive {H c n t p y C : V}
    (hC : IsTransitive C) (hH : H ∈ C)
    (hActual : (⟨c,⟨internalGodelBodyCompileState n t p,y⟩ₖ⟩ₖ : V) ∈ H) :
    V ⊧/![H,c,n,t,p,y,C] boundedInternalGodelCallIn := by
  have hPair {a b : V} (h : (⟨a,b⟩ₖ : V) ∈ C) : a ∈ C ∧ b ∈ C :=
    kpair_components_mem_of_mem_transitive (U := fun x : V ↦ x ∈ C)
      (fun a ha b hb ↦ hC.transitive a ha b hb) h
  have hOuter := (hPair (hC.transitive H hH _ hActual)).2
  have hState := (hPair hOuter).1
  have hTail := (hPair (show (⟨n,⟨t,p⟩ₖ⟩ₖ : V) ∈ C from hState)).2
  exact (eval_boundedInternalGodelCallIn_iff _).mpr ⟨hTail,hState,hOuter,hActual⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem exists_hf_expressionCallSupport {j : ℕ} (w : Fin j → V)
    (hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V)) {H : V}
    (hH : H ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), IsTransitive C ∧ H ∈ C ∧ ∀ i, w i ∈ C := by
  let v := H :> w
  let S := quoteInternalFiniteSet v Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact (Fin.cases hH hw : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) i)
  obtain ⟨C,hC,hTrans,hSC⟩ := exists_hf_transitive_support hS
  have hMem (i : Fin (j+1)) : v i ∈ C :=
    hTrans.transitive S hSC _ (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  exact ⟨C,hC,hTrans,hMem 0,fun i ↦ hMem i.succ⟩

/-- Every accepted row determines its actual primitive operation and the
actual recursive calls. HF comes from the stored record, not from shared
support or from a claim that a whole reference table is HF. -/
theorem boundedInternalGodelCompilationCallRow_sound {X H c n t p y C : V}
    (hH : H ∈ cumulativeHierarchy (ω : V))
    (hCall : internalGodelExpressionCall c n t p y ∈ H)
    (h : V ⊧/![X,H,c,n,t,p,y,C] boundedInternalGodelCompilationCallRow) :
    IsInternalGodelExpressionCallRow X H c n t p y := by
  have hRec := (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hCall
  have hPair : (⟨c,⟨internalGodelBodyCompileState n t p,y⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) := hRec
  have hState := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hPair)
  refine ⟨by simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hState,?_⟩
  rcases (eval_boundedInternalGodelCompilationCallRow_iff _).mp h with h | h | h
  · obtain ⟨w,_hw,hc,hu,hW⟩ := (eval_boundedInternalGodelVariableCallRow_iff _).mp h
    exact .inl ⟨w 0,hc,hu ▸ (boundedInternalSetBodyInstantiationWitness_sound hW).2.2.2⟩
  · obtain ⟨w,_hw,hc,hN,hNN,hL,hU,hS,hR,hB,hA⟩ :=
      (eval_boundedInternalGodelBinaryCallRow_iff _).mp h
    have hL' := (boundedInternalSetBodyLiftWitness_sound 2 hL).2.2.2
    have hU' := boundedInternalSetBinaryBoundArgumentMapWitness_sound hU
    have hS' := boundedInternalSetShiftMapContainerWitness_sound hS
    obtain ⟨ho,hR'⟩ := boundedInternalGodelSuppliedBinaryBodyWitness_sound hR
    have hB' := ((eval_boundedInternalGodelCallIn_iff _).mp hB).2.2.2
    refine .inr (.inl ⟨w 0,w 1,w 2,w 9,ho,hc,?_,
      ((eval_boundedInternalGodelCallIn_iff _).mp hA).2.2.2⟩)
    simpa only [internalGodelExpressionCall,internalGodelBodyCompileState,
      internalGodelCallBinaryBody,internalSetNativeContext,internalSetNativeMapLift,
      hN,hNN,hL',hU',hS',hR'] using hB'
  · obtain ⟨w,_hw,hc,hN,hMap,hL,hB,hA⟩ := (eval_boundedInternalGodelUnaryCallRow_iff _).mp h
    have hMap' := boundedInternalSetComponentArgumentMapWitness_sound 1 hMap
    have hL' := (boundedInternalSetBodyLiftWitness_sound 1 hL).2.2.2
    obtain ⟨ho,hB'⟩ := boundedInternalGodelSuppliedUnaryBodyWitness_sound hB
    have hA' := ((eval_boundedInternalGodelCallIn_iff _).mp hA).2.2.2
    refine .inr (.inr ⟨w 0,w 1,ho,hc,?_⟩)
    simpa only [internalGodelExpressionCall,internalGodelBodyCompileState,
      internalGodelCallUnaryBody,hN,hMap',hL',hB'] using hA'

theorem exists_hf_boundedInternalGodelVariableCallRow {X H i n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hH : H ∈ cumulativeHierarchy (ω : V))
    (hi : i ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n (t ‘ i))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,H,internalGodelVar i,n,t,p,internalSetBoundedInstantiateBody X n (t ‘ i) p,C]
        boundedInternalGodelVariableCallRow := by
  obtain ⟨W,hW,hInst⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht hp.formula
  have hTerm := ht.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)
  let w : Fin 3 → V := ![i,t ‘ i,W]
  have hw : ∀ j, w j ∈ cumulativeHierarchy (ω : V) :=
    Fin.cases hi (Fin.cases hTerm (Fin.cases hW (fun j ↦ Fin.elim0 j)))
  obtain ⟨C,hC,_hTrans,_hHC,hMem⟩ := exists_hf_expressionCallSupport w hw hH
  exact ⟨C,hC,(eval_boundedInternalGodelVariableCallRow_iff _).mpr
    ⟨w,hMem,rfl,rfl,hInst⟩⟩


/-- Actual unary-call completeness needs no functionhood of H and no
input-map typing beyond the supplied actual child record. -/
theorem exists_hf_boundedInternalGodelUnaryCallRow
    {X H o a n t p y : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hH : H ∈ cumulativeHierarchy (ω : V))
    (hChild : (⟨a,⟨internalGodelBodyCompileState n t
      (internalGodelSuppliedUnaryBody o X (succ n) (internalSetComponentArgumentMap 1)
        (internalSetBoundedBodyLift 1 X n p)),y⟩ₖ⟩ₖ : V) ∈ H) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,H,internalGodelUnary o a,n,t,p,y,C] boundedInternalGodelUnaryCallRow := by
  let L := internalSetBoundedBodyLift 1 X n p
  let U : V := internalSetComponentArgumentMap 1
  let P := internalGodelSuppliedUnaryBody o X (succ n) U L
  have hoHF : o ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)
  have hRecordHF : (⟨a,⟨internalGodelBodyCompileState n t P,y⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hChild
  have haHF : a ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hRecordHF
  have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    internalSetComponentArgumentMap_mem_cumulativeHierarchy_omega 1
  have hLHF : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 1 hX hn hp.formula
  have hUTyped : U ∈ internalSetTerms X (succ n) ^ (1 : V) :=
    internalSetComponentArgumentMap_mem_function 1 hn
  have hLTyped : IsInternalBoundedFormula X (succ (succ n)) L :=
    internalSetBoundedBodyLift_bounded hn hp 1
  obtain ⟨hPHF,WB,hWB,hBody⟩ := internalGodelSuppliedUnaryBody_complete ho hX hUTyped hLTyped
  obtain ⟨WL,hWL,hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 1 hX hn hp.formula
  let w : Fin 8 → V := ![o,a,succ n,U,L,P,WL,WB]
  have hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V) := by
    simp only [w,Fin.forall_fin_succ,Matrix.cons_val]
    exact ⟨hoHF,haHF,hNHF,hUHF,hLHF,hPHF,hWL,hWB,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hCHF,hC,hHC,hwC⟩ := exists_hf_expressionCallSupport w hw hH
  have hMap : V ⊧/![U,C] (boundedInternalSetComponentArgumentMapWitness 1) :=
    boundedInternalSetComponentArgumentMapWitness_complete 1 C
  have hCall : V ⊧/![H,a,n,t,P,y,C] boundedInternalGodelCallIn :=
    eval_boundedInternalGodelCallIn_of_transitive hC hHC hChild
  refine ⟨C,hCHF,(eval_boundedInternalGodelUnaryCallRow_iff
    ![X,H,internalGodelUnary o a,n,t,p,y,C]).mpr ?_⟩
  exact ⟨w,hwC,rfl,rfl,hMap,hLift,hBody,hCall⟩

/-- Actual binary-call completeness packages the primitive preparation
and both child records. The right record supplies the exact continuation Q
of the left record; no reference compiler value or history functionhood
is substituted for the stored Q. -/
theorem exists_hf_boundedInternalGodelBinaryCallRow
    {X H o a b n t p Q y : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hH : H ∈ cumulativeHierarchy (ω : V))
    (hRight : (⟨b,⟨internalGodelBodyCompileState (succ n) (internalSetShiftMap X n t)
      (internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
        internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p)),Q⟩ₖ⟩ₖ : V) ∈ H)
    (hLeft : (⟨a,⟨internalGodelBodyCompileState n t Q,y⟩ₖ⟩ₖ : V) ∈ H) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,H,internalGodelBinary o a b,n,t,p,y,C] boundedInternalGodelBinaryCallRow := by
  let L := internalSetBoundedBodyLift 2 X n p
  let U : V := internalSetBinaryBoundArgumentMap
  let S := internalSetShiftMap X n t
  let P := internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n) U L
  have hoHF : o ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)
  have hLeftHF : (⟨a,⟨internalGodelBodyCompileState n t Q,y⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hLeft
  have hRightHF : (⟨b,⟨internalGodelBodyCompileState (succ n) S P,Q⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hRight
  have haHF : a ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hLeftHF
  have hbHF : b ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hRightHF
  have hLeftTailHF : (⟨internalGodelBodyCompileState n t Q,y⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hLeftHF
  have hStateHF : internalGodelBodyCompileState n t Q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hLeftTailHF
  have hStateTailHF : (⟨t,Q⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) := by
    simpa only [internalGodelBodyCompileState,kpair.π₂_kpair] using
      IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hStateHF
  have htHF : t ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hStateTailHF
  have hQHF : Q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hStateTailHF
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hN := ω_succ_closed hn
  have hNN := ω_succ_closed hN
  have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega hN
  have hNNHF := mem_cumulativeHierarchy_omega_of_mem_omega hNN
  have hLHF : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 2 hX hn hp.formula
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    internalSetBinaryBoundArgumentMap_mem_cumulativeHierarchy_omega
  have hSHF : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hUTyped : U ∈ internalSetTerms X (internalSetNativeContext 2 n) ^ (2 : V) :=
    internalSetBinaryBoundArgumentMap_mem_function hn
  have hLTyped : IsInternalBoundedFormula X (succ (internalSetNativeContext 2 n)) L :=
    internalSetBoundedBodyLift_bounded hn hp 2
  obtain ⟨hPHF,WB,hWB,hBody⟩ := internalGodelSuppliedBinaryBody_complete ho hX hUTyped hLTyped
  obtain ⟨WL,hWL,hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 2 hX hn hp.formula
  obtain ⟨WU,hWU,hBound⟩ := exists_hf_boundedInternalSetBinaryBoundArgumentMapWitness (V := V)
  obtain ⟨WS,hWS,hShift⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  let w : Fin 14 → V := ![o,a,b,succ n,succ (succ n),L,U,S,P,Q,WL,WU,WS,WB]
  have hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V) := by
    simp only [w,Fin.forall_fin_succ,Matrix.cons_val]
    exact ⟨hoHF,haHF,hbHF,hNHF,hNNHF,hLHF,hUHF,hSHF,hPHF,hQHF,hWL,hWU,hWS,hWB,
      fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hCHF,hC,hHC,hwC⟩ := exists_hf_expressionCallSupport w hw hH
  have hCallRight : V ⊧/![H,b,succ n,S,P,Q,C] boundedInternalGodelCallIn :=
    eval_boundedInternalGodelCallIn_of_transitive hC hHC hRight
  have hCallLeft : V ⊧/![H,a,n,t,Q,y,C] boundedInternalGodelCallIn :=
    eval_boundedInternalGodelCallIn_of_transitive hC hHC hLeft
  refine ⟨C,hCHF,(eval_boundedInternalGodelBinaryCallRow_iff
    ![X,H,internalGodelBinary o a b,n,t,p,y,C]).mpr ?_⟩
  exact ⟨w,hwC,rfl,rfl,rfl,hLift,hBound,hShift,hBody,hCallRight,hCallLeft⟩

end LO.FirstOrder.SetTheory
