module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallBounded
public import Foundation.FirstOrder.SetTheory.InternalSetInsertName

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The empty name is a fixed literal set-code expression. -/
def boundedInternalSetEmptyName : Semisentence ℒₛₑₜ 1 :=
  boundedSetCodeExpr (setFormulaCodeExpr isEmpty)

theorem boundedInternalSetEmptyName_membershipBounded :
    IsMembershipBounded boundedInternalSetEmptyName :=
  boundedSetCodeExpr_membershipBounded _

/-- One common support contains the fixed relation code, its graph-call
results and the one intermediate conjunction. Every quantifier here is
a literal membership bound. Arguments are y,a,C. -/
def boundedInternalSetSuccNameWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (boundedSetCodeExprGraph (setFormulaCodeExpr isSucc) #3 ⋏
      boundedInternalSetClosedGraphCallGraph (n := 1) (m := 2) ![0] #2 #5 #6 ⋏
      boundedInternalSetClosedGraphCallGraph (n := 2) (m := 2) ![1,0] #1 #3 #6 ⋏
      boundedInternalSetAndGraph #0 #2 #1 ⋏ boundedInternalSetExsGraph #4 #0))))

theorem boundedInternalSetSuccNameWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSuccNameWitness :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5
    (.and (boundedSetCodeExprGraph_membershipBounded _ _)
      (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
        (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
          (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
            (boundedInternalSetExsGraph_membershipBounded _ _))))))))

/-- A single constructor scheme covers pair names and insertion names;
only the fixed output-first binary relation is varied. Arguments y,a,b,C.
Seven auxiliaries encode the literal host AST, including both existential
binders and all three graph-call wrappers. -/
def boundedInternalSetBinaryNameWitness (r : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedSetCodeExprGraph (setFormulaCodeExpr r) #6 ⋏
        boundedInternalSetClosedGraphCallGraph (n := 1) (m := 3) ![1] #5 #8 #10 ⋏
        boundedInternalSetClosedGraphCallGraph (n := 1) (m := 3) ![0] #4 #9 #10 ⋏
        boundedInternalSetClosedGraphCallGraph (n := 3) (m := 3) ![2,1,0] #3 #6 #10 ⋏
        boundedInternalSetAndGraph #2 #4 #3 ⋏
        boundedInternalSetAndGraph #1 #5 #2 ⋏
        boundedInternalSetExsGraph #0 #1 ⋏ boundedInternalSetExsGraph #7 #0)))))))

theorem boundedInternalSetBinaryNameWitness_membershipBounded
    (r : Semisentence ℒₛₑₜ 3) : IsMembershipBounded (boundedInternalSetBinaryNameWitness r) :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedSetCodeExprGraph_membershipBounded _ _)
      (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
        (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
          (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
            (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
              (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
                (.and (boundedInternalSetExsGraph_membershipBounded _ _)
                  (boundedInternalSetExsGraph_membershipBounded _ _))))))))))))))

def internalSetSuccNameCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetSuccNameWitness.subst ![#1,#2,#0]

def internalSetBinaryNameCertificateGraph (r : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  ∃⁰ (boundedInternalSetBinaryNameWitness r).subst ![#1,#2,#3,#0]

def internalSetPairNameCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  internalSetBinaryNameCertificateGraph kpair.dfn

def internalSetInsertNameCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  internalSetBinaryNameCertificateGraph isInsert

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- This native expression is shared by the two existing binary-name
constructors, without changing either original total function. -/
noncomputable def internalSetBinaryNameOf (r : Semisentence ℒₛₑₜ 3) (a b : V) : V :=
  internalSetExs (internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 3) ![1] a)
    (internalSetAnd
      (internalSetClosedGraphCall (n := 1) (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
        (SetSyntaxQuotation.quoteSetSemisentence r)))))

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetEmptyName_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetEmptyName ↔ e 0 = internalSetEmptyName := by
  simp [boundedInternalSetEmptyName,internalSetEmptyName]

instance boundedInternalSetEmptyName.defined :
    ℒₛₑₜ-function₀[V] (internalSetEmptyName : V) via boundedInternalSetEmptyName :=
  ⟨eval_boundedInternalSetEmptyName_iff⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin l → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetSuccNameWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSuccNameWitness ↔
      ∃ q ∈ e 2, ∃ a ∈ e 2, ∃ r ∈ e 2, ∃ b ∈ e 2,
        q = SetSyntaxQuotation.quoteSetSemisentence isSucc ∧
        (V ⊧/![a,e 1,e 2] (boundedInternalSetClosedGraphCallWitness (n := 1) (m := 2) ![0])) ∧
        (V ⊧/![r,q,e 2] (boundedInternalSetClosedGraphCallWitness (n := 2) (m := 2) ![1,0])) ∧
        b = internalSetAnd a r ∧ e 0 = internalSetExs b := by
  simp [boundedInternalSetSuccNameWitness,eval_boundedSetCodeExprGraph_iff,
    eval_boundedInternalSetClosedGraphCallGraph_iff,eval_boundedInternalSetAndGraph_iff,
    eval_boundedInternalSetExsGraph_iff,-Defined.eval_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetBinaryNameWitness_iff
    (r : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetBinaryNameWitness r) ↔
      ∃ q ∈ e 3, ∃ a ∈ e 3, ∃ b ∈ e 3, ∃ c ∈ e 3,
        ∃ i ∈ e 3, ∃ o ∈ e 3, ∃ x ∈ e 3,
          q = SetSyntaxQuotation.quoteSetSemisentence r ∧
          (V ⊧/![a,e 1,e 3] (boundedInternalSetClosedGraphCallWitness (n := 1) (m := 3) ![1])) ∧
          (V ⊧/![b,e 2,e 3] (boundedInternalSetClosedGraphCallWitness (n := 1) (m := 3) ![0])) ∧
          (V ⊧/![c,q,e 3] (boundedInternalSetClosedGraphCallWitness (n := 3) (m := 3) ![2,1,0])) ∧
          i = internalSetAnd b c ∧ o = internalSetAnd a i ∧
          x = internalSetExs o ∧ e 0 = internalSetExs x := by
  simp [boundedInternalSetBinaryNameWitness,eval_boundedSetCodeExprGraph_iff,
    eval_boundedInternalSetClosedGraphCallGraph_iff,eval_boundedInternalSetAndGraph_iff,
    eval_boundedInternalSetExsGraph_iff,-Defined.eval_iff]

theorem boundedInternalSetSuccNameWitness_sound {y a C : V}
    (h : V ⊧/![y,a,C] boundedInternalSetSuccNameWitness) :
    a ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetSuccName a := by
  have hSem := (eval_boundedInternalSetSuccNameWitness_iff _).mp h
  obtain ⟨q,_hq,c,_hc,r,_hr,b,_hb,rfl,hc,hr,rfl,rfl⟩ := hSem
  obtain ⟨ha,hcEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hc
  obtain ⟨_hq,hrEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hr
  change c = internalSetClosedGraphCall (n := 1) (m := 2) ![0] a at hcEq
  change r = internalSetClosedGraphCall (n := 2) (m := 2) ![1,0]
    (SetSyntaxQuotation.quoteSetSemisentence isSucc) at hrEq
  exact ⟨ha,by simp only [internalSetSuccName,hcEq,hrEq]⟩

theorem boundedInternalSetBinaryNameWitness_sound {r : Semisentence ℒₛₑₜ 3}
    {y a b C : V} (h : V ⊧/![y,a,b,C] (boundedInternalSetBinaryNameWitness r)) :
    a ∈ cumulativeHierarchy (ω : V) ∧ b ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetBinaryNameOf r a b := by
  have hSem := (eval_boundedInternalSetBinaryNameWitness_iff _ _).mp h
  obtain ⟨q,_hq,ca,_ha,cb,_hb,cq,_hc,i,_hi,o,_ho,x,_hx,rfl,ha,hb,hq,rfl,rfl,rfl,rfl⟩ := hSem
  obtain ⟨ha,hcaEq⟩ := boundedInternalSetClosedGraphCallWitness_sound ha
  obtain ⟨hb,hcbEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hb
  obtain ⟨_hq,hcqEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hq
  change ca = internalSetClosedGraphCall (n := 1) (m := 3) ![1] a at hcaEq
  change cb = internalSetClosedGraphCall (n := 1) (m := 3) ![0] b at hcbEq
  change cq = internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
    (SetSyntaxQuotation.quoteSetSemisentence r) at hcqEq
  exact ⟨ha,hb,by simp only [internalSetBinaryNameOf,hcaEq,hcbEq,hcqEq]⟩


theorem exists_hf_boundedInternalSetSuccNameWitness {a : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSuccName a,a,C] boundedInternalSetSuccNameWitness := by
  let q : V := SetSyntaxQuotation.quoteSetSemisentence isSucc
  let ca : V := internalSetClosedGraphCall (n := 1) (m := 2) ![0] a
  let cq : V := internalSetClosedGraphCall (n := 2) (m := 2) ![1,0] q
  let b := internalSetAnd ca cq
  have hq : q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [q,value_setFormulaCodeExpr] using
      (setFormulaCodeExpr isSucc).value_mem_cumulativeHierarchy_omega (V := V)
  obtain ⟨A,hA,hca⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 1) (m := 2) ![0] ha
  obtain ⟨B,hB,hcq⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 2) (m := 2) ![1,0] hq
  have hcaHF : ca ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  have hcqHF : cq ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hq
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hcaHF hcqHF
  let C := insert q (insert ca (insert cq (insert b (A ∪ B))))
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hq
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcaHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcqHF
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hb
            (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB))))
  have hAC : A ⊆ C := by intro z hz; simp [C,hz]
  have hBC : B ⊆ C := by intro z hz; simp [C,hz]
  refine ⟨C,hC,(eval_boundedInternalSetSuccNameWitness_iff _).mpr ?_⟩
  exact ⟨q,by simp [C],ca,by simp [C],cq,by simp [C],b,by simp [C],rfl,
    boundedInternalSetClosedGraphCallWitness_mono_support hAC hca,
    boundedInternalSetClosedGraphCallWitness_mono_support hBC hcq,rfl,rfl⟩

theorem exists_hf_boundedInternalSetBinaryNameWitness (r : Semisentence ℒₛₑₜ 3)
    {a b : V} (ha : a ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBinaryNameOf r a b,a,b,C] (boundedInternalSetBinaryNameWitness r) := by
  let q : V := SetSyntaxQuotation.quoteSetSemisentence r
  let ca : V := internalSetClosedGraphCall (n := 1) (m := 3) ![1] a
  let cb : V := internalSetClosedGraphCall (n := 1) (m := 3) ![0] b
  let cq : V := internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0] q
  let i := internalSetAnd cb cq
  let o := internalSetAnd ca i
  let x := internalSetExs o
  have hq : q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [q,value_setFormulaCodeExpr] using
      (setFormulaCodeExpr r).value_mem_cumulativeHierarchy_omega (V := V)
  obtain ⟨A,hA,hca⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 1) (m := 3) ![1] ha
  obtain ⟨B,hB,hcb⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 1) (m := 3) ![0] hb
  obtain ⟨R,hR,hcq⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 3) (m := 3) ![2,1,0] hq
  have hcaHF : ca ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  have hcbHF : cb ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hb
  have hcqHF : cq ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hq
  have hi : i ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hcbHF hcqHF
  have ho : o ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hcaHF hi
  have hx : x ∈ cumulativeHierarchy (ω : V) :=
    internalSetExs_mem_cumulativeHierarchy_omega ho
  let C := insert q (insert ca (insert cb (insert cq (insert i (insert o (insert x ((A ∪ B) ∪ R)))))))
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hq
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcaHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcbHF
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcqHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hi
              (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ho
                (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx
                  (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
                    (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hR)))))))
  have hAC : A ⊆ C := by intro z hz; simp [C,hz]
  have hBC : B ⊆ C := by intro z hz; simp [C,hz]
  have hRC : R ⊆ C := by intro z hz; simp [C,hz]
  refine ⟨C,hC,(eval_boundedInternalSetBinaryNameWitness_iff _ _).mpr ?_⟩
  exact ⟨q,by simp [C],ca,by simp [C],cb,by simp [C],cq,by simp [C],
    i,by simp [C],o,by simp [C],x,by simp [C],rfl,
    boundedInternalSetClosedGraphCallWitness_mono_support hAC hca,
    boundedInternalSetClosedGraphCallWitness_mono_support hBC hcb,
    boundedInternalSetClosedGraphCallWitness_mono_support hRC hcq,rfl,rfl,rfl,rfl⟩

@[simp] theorem eval_internalSetSuccNameCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSuccNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetSuccName (e 1) := by
  have hRaw : V ⊧/e internalSetSuccNameCertificateGraph ↔
      ∃ C, V ⊧/![e 0,e 1,C] boundedInternalSetSuccNameWitness := by
    simp [internalSetSuccNameCertificateGraph,Matrix.constant_eq_singleton]
  rw [hRaw]
  constructor
  · rintro ⟨C,h⟩
    exact boundedInternalSetSuccNameWitness_sound h
  · rintro ⟨ha,hy⟩
    obtain ⟨C,_hC,h⟩ := exists_hf_boundedInternalSetSuccNameWitness ha
    exact ⟨C,hy.symm ▸ h⟩

@[simp] theorem eval_internalSetBinaryNameCertificateGraph_iff
    (r : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (internalSetBinaryNameCertificateGraph r) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetBinaryNameOf r (e 1) (e 2) := by
  have hRaw : V ⊧/e (internalSetBinaryNameCertificateGraph r) ↔
      ∃ C, V ⊧/![e 0,e 1,e 2,C] (boundedInternalSetBinaryNameWitness r) := by
    simp [internalSetBinaryNameCertificateGraph,Matrix.constant_eq_singleton,-Defined.eval_iff]
  rw [hRaw]
  constructor
  · rintro ⟨C,h⟩
    exact boundedInternalSetBinaryNameWitness_sound h
  · rintro ⟨ha,hb,hy⟩
    obtain ⟨C,_hC,h⟩ := exists_hf_boundedInternalSetBinaryNameWitness r ha hb
    exact ⟨C,hy.symm ▸ h⟩

@[simp] theorem eval_internalSetPairNameCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetPairNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetPairName (e 1) (e 2) :=
  eval_internalSetBinaryNameCertificateGraph_iff kpair.dfn e

@[simp] theorem eval_internalSetInsertNameCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetInsertNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetInsertName (e 1) (e 2) :=
  eval_internalSetBinaryNameCertificateGraph_iff isInsert e

instance internalSetSuccNameCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y a ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetSuccName a) via internalSetSuccNameCertificateGraph :=
  ⟨eval_internalSetSuccNameCertificateGraph_iff⟩

instance internalSetBinaryNameCertificateGraph.defined (r : Semisentence ℒₛₑₜ 3) :
    ℒₛₑₜ-relation₃[V] (fun y a b ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      b ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetBinaryNameOf r a b)
        via internalSetBinaryNameCertificateGraph r :=
  ⟨eval_internalSetBinaryNameCertificateGraph_iff r⟩

instance internalSetPairNameCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y a b ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      b ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetPairName a b)
        via internalSetPairNameCertificateGraph :=
  ⟨eval_internalSetPairNameCertificateGraph_iff⟩

instance internalSetInsertNameCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y a b ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      b ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetInsertName a b)
        via internalSetInsertNameCertificateGraph :=
  ⟨eval_internalSetInsertNameCertificateGraph_iff⟩

theorem eval_internalSetSuccNameCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetSuccNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ V ⊧/e internalSetSuccName.dfn := by simp

theorem eval_internalSetPairNameCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetPairNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        V ⊧/e internalSetPairName.dfn := by simp

theorem eval_internalSetInsertNameCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetInsertNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        V ⊧/e internalSetInsertName.dfn := by simp


theorem internalSetSuccName_mem_cumulativeHierarchy_omega {a : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) :
    internalSetSuccName a ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetSuccName
  apply internalSetExs_mem_cumulativeHierarchy_omega
  apply internalSetAnd_mem_cumulativeHierarchy_omega
  · exact internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  · apply internalSetClosedGraphCall_mem_cumulativeHierarchy_omega
    simpa only [value_setFormulaCodeExpr] using
      (setFormulaCodeExpr isSucc).value_mem_cumulativeHierarchy_omega (V := V)

theorem internalSetBinaryNameOf_mem_cumulativeHierarchy_omega
    (r : Semisentence ℒₛₑₜ 3) {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetBinaryNameOf r a b ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetBinaryNameOf
  apply internalSetExs_mem_cumulativeHierarchy_omega
  apply internalSetExs_mem_cumulativeHierarchy_omega
  apply internalSetAnd_mem_cumulativeHierarchy_omega
  · exact internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  · apply internalSetAnd_mem_cumulativeHierarchy_omega
    · exact internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hb
    · apply internalSetClosedGraphCall_mem_cumulativeHierarchy_omega
      simpa only [value_setFormulaCodeExpr] using
        (setFormulaCodeExpr r).value_mem_cumulativeHierarchy_omega (V := V)

theorem internalSetPairName_mem_cumulativeHierarchy_omega {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetPairName a b ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryNameOf_mem_cumulativeHierarchy_omega kpair.dfn ha hb

theorem internalSetInsertName_mem_cumulativeHierarchy_omega {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetInsertName a b ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryNameOf_mem_cumulativeHierarchy_omega isInsert ha hb

end LO.FirstOrder.SetTheory

