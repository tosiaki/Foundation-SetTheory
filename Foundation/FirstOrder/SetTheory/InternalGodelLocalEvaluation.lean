module

public import Foundation.FirstOrder.SetTheory.InternalGodelFiniteEvaluation
public import Foundation.FirstOrder.SetTheory.LevyGodelPrimitiveGraphs
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

def boundedGodelVarConstructor (c i : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 0 #0 ⋏
    .rel Language.Set.Rel.eq ![#1,boundedLiftTerm 2 i])

def boundedGodelBinaryConstructor (j : Fin 5) (c p q : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 1 #0 ⋏
    boundedPairComponents #1 (boundedNumeralGraph j.val #0 ⋏
      boundedKPairGraph #1 (boundedLiftTerm 4 p) (boundedLiftTerm 4 q)))

def boundedGodelUnaryConstructor (j : Fin 5) (c p : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 2 #0 ⋏
    boundedPairComponents #1 (boundedNumeralGraph j.val #0 ⋏
      .rel Language.Set.Rel.eq ![#1,boundedLiftTerm 4 p]))

theorem boundedGodelVarConstructor_membershipBounded (c i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelVarConstructor c i) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))

theorem boundedGodelBinaryConstructor_membershipBounded (j : Fin 5)
    (c p q : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelBinaryConstructor j c p q) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (boundedNumeralGraph_membershipBounded _ _) (boundedKPairGraph_membershipBounded _ _ _))))

theorem boundedGodelUnaryConstructor_membershipBounded (j : Fin 5)
    (c p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelUnaryConstructor j c p) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))))

section ConstructorSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedGodelVarConstructor (c i : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelVarConstructor c i) ↔
      c.valm V e ε = internalGodelVar (i.valm V e ε) := by
  have hLift (a b : V) : (boundedLiftTerm 2 i).valm V (a :> b :> e) ε = i.valm V e ε :=
    eval_boundedLiftTerm 2 ![a,b] e ε i
  simp only [boundedGodelVarConstructor,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂,Semiterm.val_bvar,Matrix.cons_val_zero,hLift]
  simp [internalGodelVar,standardStructure]

theorem eval_boundedGodelBinaryConstructor (j : Fin 5) (c p q : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelBinaryConstructor j c p q) ↔
      c.valm V e ε = internalGodelBinary (j.val : V) (p.valm V e ε) (q.valm V e ε) := by
  have hLift (a b d r : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).valm V (a :> b :> d :> r :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 4 ![a,b,d,r] e ε t
  simp only [boundedGodelBinaryConstructor,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff,Semiterm.val_bvar,Matrix.cons_val_zero,hLift]
  simp [internalGodelBinary]

theorem eval_boundedGodelUnaryConstructor (j : Fin 5) (c p : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelUnaryConstructor j c p) ↔
      c.valm V e ε = internalGodelUnary (j.val : V) (p.valm V e ε) := by
  have hLift (a b d r : V) :
      (boundedLiftTerm 4 p).valm V (a :> b :> d :> r :> e) ε = p.valm V e ε :=
    eval_boundedLiftTerm 4 ![a,b,d,r] e ε p
  simp only [boundedGodelUnaryConstructor,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂,Semiterm.val_bvar,Matrix.cons_val_zero,hLift]
  simp [internalGodelUnary,standardStructure]

theorem internalGodelBinaryValue_fin (j : Fin 5) (x y : V) :
    internalGodelBinaryValue (j.val : V) x y = godelBinaryOperation j x y := by
  fin_cases j <;> simp [godelBinaryOperation]

theorem internalGodelUnaryValue_fin (j : Fin 5) (x : V) :
    internalGodelUnaryValue (j.val : V) x = godelUnaryOperation j x := by
  fin_cases j <;> simp [godelUnaryOperation]

end ConstructorSemantics

private theorem localEvaluationDisj_bounded (p : Fin m → Semiformula ℒₛₑₜ ξ n)
    (hp : ∀ i, IsMembershipBounded (p i)) : IsMembershipBounded (Matrix.disj p) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hp 0) (ih (fun i ↦ p i.succ) (fun i ↦ hp i.succ))

/-- A literal bounded sparse evaluation row. The function rows supply
child values, while fixed finite label disjunctions choose the ten actual
primitive graph formulas. No rank, hierarchy, or grammar graph is called. -/
def boundedInternalGodelEvaluationRow (y c N e D f B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex N (boundedGodelVarConstructor (Rew.bShift c) #0 ⋏
    boundedValueGraph (Rew.bShift y) (Rew.bShift e) #0) ⋎
  ((Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift D)
    (membershipBex (boundedLiftTerm 2 B) (membershipBex (boundedLiftTerm 3 B)
      (boundedGodelBinaryConstructor j (boundedLiftTerm 4 c) #3 #2 ⋏
        (boundedPairMemGraph (boundedLiftTerm 4 f) #3 #1 ⋏
          (boundedPairMemGraph (boundedLiftTerm 4 f) #2 #0 ⋏
            boundedGodelBinaryGraph j (boundedLiftTerm 4 y) #1 #0))))))) ⋎
  (Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift B)
    (boundedGodelUnaryConstructor j (boundedLiftTerm 2 c) #1 ⋏
      (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ⋏
        boundedGodelUnaryGraph j (boundedLiftTerm 2 y) #0)))))

theorem boundedInternalGodelEvaluationRow_membershipBounded
    (y c N e D f B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelEvaluationRow y c N e D f B) :=
  .or (.bex N (.and (boundedGodelVarConstructor_membershipBounded _ _)
    (boundedValueGraph_membershipBounded _ _ _)))
    (.or (localEvaluationDisj_bounded _ (fun j ↦ .bex D (.bex _ (.bex _ (.bex _
      (.and (boundedGodelBinaryConstructor_membershipBounded j _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelBinaryGraph_membershipBounded j _ _ _)))))))))
      (localEvaluationDisj_bounded _ (fun j ↦ .bex D (.bex _
        (.and (boundedGodelUnaryConstructor_membershipBounded j _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelUnaryGraph_membershipBounded j _ _)))))))

section RowSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem evaluationRow_fin (N e D f c y : V) :
    InternalGodelEvaluationRow N e D f c y ↔
      (∃ i ∈ N, c = internalGodelVar i ∧ y = e ‘ i) ∨
      (∃ j : Fin 5, ∃ p ∈ D, ∃ q ∈ D,
        c = internalGodelBinary (j.val : V) p q ∧
          y = godelBinaryOperation j (f ‘ p) (f ‘ q)) ∨
      (∃ j : Fin 5, ∃ p ∈ D, c = internalGodelUnary (j.val : V) p ∧
        y = godelUnaryOperation j (f ‘ p)) := by
  constructor
  · rintro (hv | ⟨o,ho,p,hp,q,hq,hc,hy⟩ | ⟨o,ho,p,hp,hc,hy⟩)
    · exact Or.inl hv
    · obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact Or.inr (Or.inl ⟨j,p,hp,q,hq,hc,by simpa only [internalGodelBinaryValue_fin] using hy⟩)
    · obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact Or.inr (Or.inr ⟨j,p,hp,hc,by simpa only [internalGodelUnaryValue_fin] using hy⟩)
  · rintro (hv | ⟨j,p,hp,q,hq,hc,hy⟩ | ⟨j,p,hp,hc,hy⟩)
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨(j.val : V),(mem_natCast_iff_exists_fin 5 _).mpr ⟨j,rfl⟩,
        p,hp,q,hq,hc,by simpa only [internalGodelBinaryValue_fin] using hy⟩)
    · exact Or.inr (Or.inr ⟨(j.val : V),(mem_natCast_iff_exists_fin 5 _).mpr ⟨j,rfl⟩,
        p,hp,hc,by simpa only [internalGodelUnaryValue_fin] using hy⟩)

theorem eval_boundedInternalGodelEvaluationRow
    (y c N e D f B : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V)
    (hf : f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε) :
    Semiformula.Evalm V w ε (boundedInternalGodelEvaluationRow y c N e D f B) ↔
      InternalGodelEvaluationRow (N.valm V w ε) (e.valm V w ε) (D.valm V w ε)
        (f.valm V w ε) (c.valm V w ε) (y.valm V w ε) := by
  have hLift2 (a b : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).valm V (a :> b :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 2 ![a,b] w ε t
  have hLift3 (a b d : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).valm V (a :> b :> d :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 3 ![a,b,d] w ε t
  have hLift4 (a b d r : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).valm V (a :> b :> d :> r :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 4 ![a,b,d,r] w ε t
  have hRaw : Semiformula.Evalm V w ε (boundedInternalGodelEvaluationRow y c N e D f B) ↔
      (∃ i ∈ N.valm V w ε, c.valm V w ε = internalGodelVar i ∧ y.valm V w ε = (e.valm V w ε) ‘ i) ∨
      (∃ j : Fin 5, ∃ p ∈ D.valm V w ε, ∃ q ∈ D.valm V w ε,
        ∃ a ∈ B.valm V w ε, ∃ b ∈ B.valm V w ε,
          c.valm V w ε = internalGodelBinary (j.val : V) p q ∧
          ⟨p,a⟩ₖ ∈ f.valm V w ε ∧ ⟨q,b⟩ₖ ∈ f.valm V w ε ∧
          y.valm V w ε = godelBinaryOperation j a b) ∨
      (∃ j : Fin 5, ∃ p ∈ D.valm V w ε, ∃ a ∈ B.valm V w ε,
        c.valm V w ε = internalGodelUnary (j.val : V) p ∧
          ⟨p,a⟩ₖ ∈ f.valm V w ε ∧ y.valm V w ε = godelUnaryOperation j a) := by
    simp only [boundedInternalGodelEvaluationRow,LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_and,Matrix.disj_hom_prop,eval_membershipBex,
      eval_boundedGodelVarConstructor,eval_boundedValueGraph_iff,
      eval_boundedGodelBinaryConstructor,eval_boundedGodelUnaryConstructor,
      eval_boundedPairMemGraph_iff,eval_boundedGodelBinaryGraph,eval_boundedGodelUnaryGraph,
      hLift2,hLift3,hLift4,Semiterm.val_bShift,Semiterm.val_bvar]
    rfl
  rw [hRaw,evaluationRow_fin]
  constructor
  · rintro (hv | ⟨j,p,hp,q,hq,a,_ha,b,_hb,hc,hpa,hqb,hy⟩ |
      ⟨j,p,hp,a,_ha,hc,hpa,hy⟩)
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨j,p,hp,q,hq,hc,by
        rwa [value_eq_of_kpair_mem hf hpa,value_eq_of_kpair_mem hf hqb]⟩)
    · exact Or.inr (Or.inr ⟨j,p,hp,hc,by rwa [value_eq_of_kpair_mem hf hpa]⟩)
  · letI := IsFunction.of_mem hf
    rintro (hv | ⟨j,p,hp,q,hq,hc,hy⟩ | ⟨j,p,hp,hc,hy⟩)
    · exact Or.inl hv
    · obtain ⟨a,ha,hpa⟩ := exists_of_mem_function hf p hp
      obtain ⟨b,hb,hqb⟩ := exists_of_mem_function hf q hq
      exact Or.inr (Or.inl ⟨j,p,hp,q,hq,a,ha,b,hb,hc,hpa,hqb,by
        simpa only [value_eq_of_kpair_mem hf hpa,value_eq_of_kpair_mem hf hqb] using hy⟩)
    · obtain ⟨a,ha,hpa⟩ := exists_of_mem_function hf p hp
      exact Or.inr (Or.inr ⟨j,p,hp,a,ha,hc,hpa,by
        simpa only [value_eq_of_kpair_mem hf hpa] using hy⟩)

end RowSemantics

def boundedInternalGodelEvaluationCertificate (N e D B f : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedNaturalGraph N ⋏ (boundedFunctionGraph f D B ⋏
    membershipBall D (membershipBall (Rew.bShift B)
      (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ➝
        boundedInternalGodelEvaluationRow #0 #1 (boundedLiftTerm 2 N)
          (boundedLiftTerm 2 e) (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B))))

theorem boundedInternalGodelEvaluationCertificate_membershipBounded
    (N e D B f : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelEvaluationCertificate N e D B f) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _) (.ball D (.ball _
      ((boundedPairMemGraph_membershipBounded _ _ _).imp
        (boundedInternalGodelEvaluationRow_membershipBounded _ _ _ _ _ _ _)))))

def boundedInternalGodelEvaluationWitness (y e N c D B f : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![c,D] ⋏
    (boundedInternalGodelEvaluationCertificate N e D B f ⋏ boundedPairMemGraph f c y)

theorem boundedInternalGodelEvaluationWitness_membershipBounded
    (y e N c D B f : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelEvaluationWitness y e N c D B f) :=
  .and (.rel _ _) (.and (boundedInternalGodelEvaluationCertificate_membershipBounded _ _ _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- The same fixed existential bounded-matrix graph is used in the
universe and in every local transitive carrier. Its inputs are output,
raw environment, native arity, and native expression code. -/
def internalGodelEvaluationFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (∃⁰ (∃⁰ (boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0)))

section CertificateSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelEvaluationCertificate
    (N e D B f : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelEvaluationCertificate N e D B f) ↔
      f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε ∧
        IsInternalGodelEvaluationGraph (N.valm V w ε) (e.valm V w ε) (f.valm V w ε) := by
  have hLift (c y : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).valm V (y :> c :> w) ε = t.valm V w ε :=
    eval_boundedLiftTerm 2 ![y,c] w ε t
  have hRow (c y : V) (hf : f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε) :
      Semiformula.Evalm V (y :> c :> w) ε
        (boundedInternalGodelEvaluationRow #0 #1 (boundedLiftTerm 2 N)
          (boundedLiftTerm 2 e) (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)) ↔
        InternalGodelEvaluationRow (N.valm V w ε) (e.valm V w ε) (D.valm V w ε)
          (f.valm V w ε) c y := by
    have hf' : (boundedLiftTerm 2 f).valm V (y :> c :> w) ε ∈
        (boundedLiftTerm 2 B).valm V (y :> c :> w) ε ^
          (boundedLiftTerm 2 D).valm V (y :> c :> w) ε := by simpa only [hLift] using hf
    simpa only [hLift,Semiterm.val_bvar,Matrix.cons_val_zero,Matrix.cons_val_one] using
      eval_boundedInternalGodelEvaluationRow #0 #1 (boundedLiftTerm 2 N)
        (boundedLiftTerm 2 e) (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)
        (y :> c :> w) ε hf'
  simp only [boundedInternalGodelEvaluationCertificate,LogicalConnective.HomClass.map_and,
    eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,eval_membershipBall,
    LogicalConnective.HomClass.map_imply,eval_boundedPairMemGraph_iff,hLift,
    Semiterm.val_bShift,Semiterm.val_bvar]
  constructor
  · rintro ⟨hN,hf,hRows⟩
    refine ⟨hf,hN,IsFunction.of_mem hf,?_⟩
    intro c hc
    have hcD : c ∈ D.valm V w ε := (domain_eq_of_mem_function hf) ▸ hc
    obtain ⟨y,hy,hcy⟩ := exists_of_mem_function hf c hcD
    have h := (hRow c y hf).mp (hRows c hcD y hy hcy)
    simpa only [domain_eq_of_mem_function hf,value_eq_of_kpair_mem hf hcy] using h
  · rintro ⟨hf,hN,_hFunction,hRows⟩
    refine ⟨hN,hf,?_⟩
    intro c hc y _hy hcy
    change ⟨c,y⟩ₖ ∈ f.valm V w ε at hcy
    apply (hRow c y hf).mpr
    have hcDom : c ∈ domain (f.valm V w ε) := (domain_eq_of_mem_function hf).symm ▸ hc
    have h := hRows c hcDom
    rw [domain_eq_of_mem_function hf,value_eq_of_kpair_mem hf hcy] at h
    exact h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelEvaluationWitness
    (y e N c D B f : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V w ε (boundedInternalGodelEvaluationWitness y e N c D B f) ↔
      c.valm V w ε ∈ D.valm V w ε ∧
        f.valm V w ε ∈ B.valm V w ε ^ D.valm V w ε ∧
        IsInternalGodelEvaluationGraph (N.valm V w ε) (e.valm V w ε) (f.valm V w ε) ∧
        ⟨c.valm V w ε,y.valm V w ε⟩ₖ ∈ f.valm V w ε := by
  rw [boundedInternalGodelEvaluationWitness,LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_and,eval_boundedInternalGodelEvaluationCertificate,
    eval_boundedPairMemGraph_iff]
  change (_ ∧ (_ ∧ _) ∧ _) ↔ _
  tauto

theorem boundedInternalGodelEvaluationWitness_sound
    (y e N c D B f : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V)
    (h : Semiformula.Evalm V w ε (boundedInternalGodelEvaluationWitness y e N c D B f)) :
    IsInternalGodelExpression (N.valm V w ε) (c.valm V w ε) ∧
      y.valm V w ε = internalGodelEval (e.valm V w ε) (c.valm V w ε) := by
  obtain ⟨_hc,_hf,hGraph,hPair⟩ := (eval_boundedInternalGodelEvaluationWitness y e N c D B f w ε).mp h
  exact hGraph.pair_correct hPair

theorem eval_internalGodelEvaluationFormula (w : Fin 4 → V) (ε : Empty → V) :
    Semiformula.Evalm V w ε internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  simp only [internalGodelEvaluationFormula,Semiformula.eval_ex,
    eval_boundedInternalGodelEvaluationWitness,Semiterm.val_bvar]
  change (∃ D B f : V, w 3 ∈ D ∧ f ∈ B ^ D ∧
    IsInternalGodelEvaluationGraph (w 2) (w 1) f ∧ ⟨w 3,w 0⟩ₖ ∈ f) ↔ _
  constructor
  · rintro ⟨D,B,f,_hc,_hf,hGraph,hPair⟩
    exact hGraph.pair_correct hPair
  · rintro ⟨hc,hY⟩
    let D := internalGodelEvaluationSupport (w 2) (w 3)
    let f := classFunctionRestriction (internalGodelEval (w 1)) (by definability) D
    have hPair : ⟨w 3,w 0⟩ₖ ∈ f := kpair_mem_classFunctionRestriction.mpr
      ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank _,hc⟩,hY⟩
    refine ⟨domain f,range f,f,mem_domain_of_kpair_mem hPair,
      IsFunction.mem_function f,internalGodelEvaluationSupport_graph hc (w 1),hPair⟩

/-- The fixed existential checker is locally adequate in any transitive
operation-closed set containing zero. Only finite computation graphs
are collected; the local set is not assumed to be a model of ZF. -/
theorem evalInSet_internalGodelEvaluationFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 4 → V) (hw : ∀ i, w i ∈ M)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ M) :
    evalInSet M w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  have hMatrix (D B f : V) (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> w) Empty.elim
        (boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0) ↔
        Semiformula.Evalm V (f :> B :> D :> w) Empty.elim
          (boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0) := by
    apply (boundedInternalGodelEvaluationWitness_membershipBounded _ _ _ _ _ _ _).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ _
    · intro i
      exact Fin.cases hf (fun j ↦ Fin.cases hB (fun k ↦ Fin.cases hD (fun l ↦ hw l) k) j) i
    · intro i
      exact Empty.elim i
  simp only [internalGodelEvaluationFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨D,hD,B,hB,f,hf,hCheck⟩
    exact boundedInternalGodelEvaluationWitness_sound #3 #4 #5 #6 #2 #1 #0
      (f :> B :> D :> w) Empty.elim ((hMatrix D B f hD hB hf).mp hCheck)
  · rintro ⟨hc,hY⟩
    obtain ⟨f,hf,_hfFin,hGraph,hPair⟩ := hc.exists_finite_evaluationGraph_mem hM hEmpty hInputs
    letI := hGraph.2.1
    have hD : domain f ∈ M := hM.domain hf
    have hB : range f ∈ M := by simpa only [domain_inverse] using hM.domain (hM.inverse hf)
    refine ⟨domain f,hD,range f,hB,f,hf,(hMatrix _ _ f hD hB hf).mpr ?_⟩
    apply (eval_boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0
      (f :> range f :> domain f :> w) Empty.elim).mpr
    refine ⟨mem_domain_of_kpair_mem hPair,IsFunction.mem_function f,hGraph,?_⟩
    change ⟨w 3,w 0⟩ₖ ∈ f
    rw [hY]
    exact hPair

end CertificateSemantics

end LO.FirstOrder.SetTheory
