module

public import Foundation.FirstOrder.SetTheory.InternalSetComponentBodyCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetHigherRowEnumerationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteBodyCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Compose an explicit component-body certificate with an explicit row
certificate. The body and both local supports are retained literally.
Arguments are output,X,n,input,continuation,outer support. -/
def boundedInternalSetComponentRowsWitness (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (φ.subst ![#2,#4,#5,#7,#1] ⋏ ρ.subst ![#3,#4,#5,#6,#2,#0])))

theorem boundedInternalSetComponentRowsWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (boundedInternalSetComponentRowsWitness φ ρ) :=
  .bex #5 (.bex #6 (.bex #7 (.and (hφ.subst _) (hρ.subst _))))

/-- The unary input route checks the actual total lookup at zero before
passing that term to the row certificate. No function-typing guard is
used for raw soundness. Both child supports remain independent capsules. -/
def boundedInternalSetUnaryComponentRowsWitness (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (boundedNumeralGraph 0 #4 ⋏ boundedValueGraph #3 #8 #4 ⋏
      φ.subst ![#2,#6,#7,#9,#1] ⋏ ρ.subst ![#5,#6,#7,#3,#2,#0])))))

theorem boundedInternalSetUnaryComponentRowsWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (boundedInternalSetUnaryComponentRowsWitness φ ρ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (.and (hφ.subst _) (hρ.subst _))))))))

variable {V : Type*} [SetStructure V]

theorem eval_boundedInternalSetComponentRowsWitness_iff
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetComponentRowsWitness φ ρ) ↔
      ∃ q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        (V ⊧/![q,e 1,e 2,e 4,WB] φ) ∧
        V ⊧/![e 0,e 1,e 2,e 3,q,WR] ρ := by
  have hBody (a : Fin 9 → V) :
      V ⊧/a (φ.subst ![#2,#4,#5,#7,#1]) ↔ V ⊧/![a 2,a 4,a 5,a 7,a 1] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#2,#4,#5,#7,#1] i : Semiterm ℒₛₑₜ Empty 9).valm V a Empty.elim) =
        ![a 2,a 4,a 5,a 7,a 1] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  have hRows (a : Fin 9 → V) :
      V ⊧/a (ρ.subst ![#3,#4,#5,#6,#2,#0]) ↔ V ⊧/![a 3,a 4,a 5,a 6,a 2,a 0] ρ := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#3,#4,#5,#6,#2,#0] i : Semiterm ℒₛₑₜ Empty 9).valm V a Empty.elim) =
        ![a 3,a 4,a 5,a 6,a 2,a 0] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetComponentRowsWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,hBody,hRows]

theorem boundedInternalSetComponentRowsWitness_mono_support
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetComponentRowsWitness φ ρ)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetComponentRowsWitness φ ρ) := by
  have hData := (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y,X,n,t,p,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,hq,WB,hWB,WR,hWR,hBody,hRows⟩ := hData
  apply (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y,X,n,t,p,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q,hCD _ hq,WB,hCD _ hWB,WR,hCD _ hWR,hBody,hRows⟩

theorem boundedInternalSetComponentRowsWitness_sound
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    {body : V → V → V → V} {rows : V → V → V → V → V}
    (hBody : ∀ {q X n p C : V}, (V ⊧/![q,X,n,p,C] φ) → q = body X n p)
    (hRows : ∀ {y X n t p C : V}, (V ⊧/![y,X,n,t,p,C] ρ) → y = rows X n t p)
    {y X n t p C : V} (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetComponentRowsWitness φ ρ)) :
    y = rows X n t (body X n p) := by
  have hData := (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y,X,n,t,p,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,_hq,WB,_hWB,WR,_hWR,hB,hR⟩ := hData
  exact (hRows hR).trans (congrArg (rows X n t) (hBody hB))

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetUnaryComponentRowsWitness_iff
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetUnaryComponentRowsWitness φ ρ) ↔
      ∃ z ∈ e 5, ∃ u ∈ e 5, ∃ q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        z = (0 : V) ∧ u = (e 3) ‘ z ∧
        (V ⊧/![q,e 1,e 2,e 4,WB] φ) ∧ V ⊧/![e 0,e 1,e 2,u,q,WR] ρ := by
  have hBody (a : Fin 11 → V) :
      V ⊧/a (φ.subst ![#2,#6,#7,#9,#1]) ↔ V ⊧/![a 2,a 6,a 7,a 9,a 1] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#2,#6,#7,#9,#1] i : Semiterm ℒₛₑₜ Empty 11).valm V a Empty.elim) =
        ![a 2,a 6,a 7,a 9,a 1] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  have hRows (a : Fin 11 → V) :
      V ⊧/a (ρ.subst ![#5,#6,#7,#3,#2,#0]) ↔ V ⊧/![a 5,a 6,a 7,a 3,a 2,a 0] ρ := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#5,#6,#7,#3,#2,#0] i : Semiterm ℒₛₑₜ Empty 11).valm V a Empty.elim) =
        ![a 5,a 6,a 7,a 3,a 2,a 0] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetUnaryComponentRowsWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
    hBody,hRows,cast_zero_def]

theorem boundedInternalSetUnaryComponentRowsWitness_mono_support
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetUnaryComponentRowsWitness φ ρ)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetUnaryComponentRowsWitness φ ρ) := by
  have hData := (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y,X,n,t,p,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨z,hz,u,hu,q,hq,WB,hWB,WR,hWR,hRest⟩ := hData
  apply (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y,X,n,t,p,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨z,hCD _ hz,u,hCD _ hu,q,hCD _ hq,WB,hCD _ hWB,WR,hCD _ hWR,hRest⟩

theorem boundedInternalSetUnaryComponentRowsWitness_sound
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    {body : V → V → V → V} {rows : V → V → V → V → V}
    (hBody : ∀ {q X n p C : V}, (V ⊧/![q,X,n,p,C] φ) → q = body X n p)
    (hRows : ∀ {y X n t p C : V}, (V ⊧/![y,X,n,t,p,C] ρ) → y = rows X n t p)
    {y X n t p C : V} (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetUnaryComponentRowsWitness φ ρ)) :
    y = rows X n (t ‘ (0 : V)) (body X n p) := by
  have hData := (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y,X,n,t,p,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨z,_hz,u,_hu,q,_hq,WB,_hWB,WR,_hWR,hzEq,huEq,hB,hR⟩ := hData
  have hu : u = t ‘ (0 : V) := huEq.trans (congrArg (fun a ↦ t ‘ a) hzEq)
  exact (hRows hR).trans (congrArg₂ (rows X n) hu (hBody hB))

attribute [local irreducible] boundedInternalSetComponentRowsWitness
  boundedInternalSetUnaryComponentRowsWitness

local notation "φKPairBody" =>
  boundedInternalSetBinaryBodyWitness
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
    (boundedInternalSetRepeatFirstBodyWitness
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)

local notation "φCycleBody" =>
  boundedInternalSetBodyReindexWitness (![2,0,1] : Fin 3 → ℕ) boundedInternalGodelTripleBodyWitness

local notation "φSwapBody" =>
  boundedInternalSetBodyReindexWitness (![0,2,1] : Fin 3 → ℕ) boundedInternalGodelTripleBodyWitness

private theorem relational_kpair_membershipBounded : IsMembershipBounded φKPairBody := by
  have hD := boundedInternalSetDeterministicBodyWitness_membershipBounded
    boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  exact boundedInternalSetBinaryBodyWitness_membershipBounded hD
    (boundedInternalSetRepeatFirstBodyWitness_membershipBounded hD) hD

/-- ProductRows already supplies [x,y], so the output body is the
ordinary pair body. No second swap is inserted. -/
def boundedInternalGodelProdEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetComponentRowsWitness
    (boundedInternalSetComponentBodyWitness 2 φKPairBody)
    boundedInternalGodelProductRowsEnumerationWitness

theorem boundedInternalGodelProdEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelProdEnumerationWitness :=
  boundedInternalSetComponentRowsWitness_membershipBounded
    (boundedInternalSetComponentBodyWitness_membershipBounded 2 relational_kpair_membershipBounded)
    boundedInternalGodelProductRowsEnumerationWitness_membershipBounded

/-- Inverse checks one actual input lookup and reverses the pair once,
in the supplied swapped-pair output body. -/
def boundedInternalGodelInverseEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetUnaryComponentRowsWitness
    (boundedInternalSetComponentBodyWitness 2
      (boundedInternalSetBodyReindexWitness (![1,0] : Fin 2 → ℕ) φKPairBody))
    boundedInternalSetPairRowsEnumerationWitness

theorem boundedInternalGodelInverseEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelInverseEnumerationWitness :=
  boundedInternalSetUnaryComponentRowsWitness_membershipBounded
    (boundedInternalSetComponentBodyWitness_membershipBounded 2
      (boundedInternalSetBodyReindexWitness_membershipBounded _ relational_kpair_membershipBounded))
    boundedInternalSetPairRowsEnumerationWitness_membershipBounded

/-- TripleRows already erases its intermediate pair slot by [0,1,3].
These bodies consume [x,y,z] directly, preserving left nesting. -/
def boundedInternalGodelTriplePermutationEnumerationWitness (cycle : Bool) :
    Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetUnaryComponentRowsWitness
    (boundedInternalSetComponentBodyWitness 3 (if cycle then φCycleBody else φSwapBody))
    boundedInternalSetTripleRowsEnumerationWitness

theorem boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded (cycle : Bool) :
    IsMembershipBounded (boundedInternalGodelTriplePermutationEnumerationWitness cycle) := by
  apply boundedInternalSetUnaryComponentRowsWitness_membershipBounded
  · apply boundedInternalSetComponentBodyWitness_membershipBounded 3
    cases cycle
    · exact boundedInternalSetBodyReindexWitness_membershipBounded _
        boundedInternalGodelTripleBodyWitness_membershipBounded
    · exact boundedInternalSetBodyReindexWitness_membershipBounded _
        boundedInternalGodelTripleBodyWitness_membershipBounded
  · exact boundedInternalSetTripleRowsEnumerationWitness_membershipBounded

def boundedInternalGodelTripleCycleEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalGodelTriplePermutationEnumerationWitness true

def boundedInternalGodelTripleSwapEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalGodelTriplePermutationEnumerationWitness false

theorem boundedInternalGodelTripleCycleEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelTripleCycleEnumerationWitness :=
  boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded true

theorem boundedInternalGodelTripleSwapEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelTripleSwapEnumerationWitness :=
  boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded false

variable [V ⊧ₘ* 𝗭𝗙]

private theorem relational_finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

private theorem relational_component_rows_complete
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6)
    {y X n t p q WB WR : V}
    (hq : q ∈ cumulativeHierarchy (ω : V))
    (hWB : WB ∈ cumulativeHierarchy (ω : V)) (hWR : WR ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V))
    (hBody : V ⊧/![q,X,n,p,WB] φ) (hRows : V ⊧/![y,X,n,t,q,WR] ρ) :
    y ∈ cumulativeHierarchy (ω : V) ∧ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,X,n,t,p,C] (boundedInternalSetComponentRowsWitness φ ρ) := by
  let a : Fin 3 → V := ![q,WB,WR]
  have ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq,hWB,hWR,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 3) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨hy,C,relational_finite_hf a ha,
    (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y,X,n,t,p,C]).mpr
      ⟨q,hMem 0,WB,hMem 1,WR,hMem 2,hBody,hRows⟩⟩

private theorem relational_unary_component_rows_complete
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6)
    {y X n t p u q WB WR : V} (huEq : u = t ‘ (0 : V))
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hq : q ∈ cumulativeHierarchy (ω : V))
    (hWB : WB ∈ cumulativeHierarchy (ω : V)) (hWR : WR ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V))
    (hBody : V ⊧/![q,X,n,p,WB] φ) (hRows : V ⊧/![y,X,n,u,q,WR] ρ) :
    y ∈ cumulativeHierarchy (ω : V) ∧ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,X,n,t,p,C] (boundedInternalSetUnaryComponentRowsWitness φ ρ) := by
  let a : Fin 5 → V := ![0,u,q,WB,WR]
  have ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω,
      hu,hq,hWB,hWR,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨hy,C,relational_finite_hf a ha,
    (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y,X,n,t,p,C]).mpr
      ⟨0,hMem 0,u,hMem 1,q,hMem 2,WB,hMem 3,WR,hMem 4,rfl,huEq,hBody,hRows⟩⟩

private theorem relational_tail_mem_omega {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) : n ∈ (ω : V) :=
  IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem relational_zero_term {X n t : V} (ht : t ∈ internalSetTerms X n ^ (1 : V)) :
    IsInternalSetTerm X n (t ‘ (0 : V)) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function ht _
    (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))

private theorem relational_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun _ hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _ hX _ hx

private theorem relational_triple_body_production (cycle : Bool) :
    IsInternalSetBoundedSourceProduction (3 : V) (internalGodelTriplePermutationBody cycle)
      (if cycle then φCycleBody else φSwapBody) := by
  cases cycle
  · exact internalGodelTripleSwapBody_production
  · exact internalGodelTripleCycleBody_production

private theorem relational_triple_component_bounded (cycle : Bool) {X n p : V}
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext 3 n)
      (internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle) X n p) := by
  cases cycle
  · exact internalSetComponentBody_bounded internalGodelTripleSwapBody_deterministic hn hp
  · exact internalSetComponentBody_bounded internalGodelTripleCycleBody_deterministic hn hp

/-- Finite input arity permits this stronger convenience statement:
the original input map need not separately be assumed HF. Source bodies
remain membership-bounded; no full-source promotion is asserted. -/
theorem internalGodelProdEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelProdEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelProdEnumeration X n t p,X,n,t,p,C]
          boundedInternalGodelProdEnumerationWitness := by
  have hn := relational_tail_mem_omega hp
  obtain ⟨hq,WB,hWB,hBody⟩ := internalSetComponentBody_complete 2
    internalGodelKPairBody_production hX hn hp
  have hGrammar := internalSetComponentBody_bounded internalGodelKPairBody_deterministic hn hp
  obtain ⟨hy,WR,hWR,hRows⟩ := internalGodelProductRowsEnumeration_complete hX ht hGrammar.formula
  exact relational_component_rows_complete _ _ hq hWB hWR hy hBody hRows

theorem internalGodelInverseEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelInverseEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelInverseEnumeration X n t p,X,n,t,p,C]
          boundedInternalGodelInverseEnumerationWitness := by
  have hn := relational_tail_mem_omega hp
  have hu := relational_zero_term ht
  obtain ⟨hq,WB,hWB,hBody⟩ := internalSetComponentBody_complete 2
    internalGodelSwappedPairBody_production hX hn hp
  have hGrammar := internalSetComponentBody_bounded internalGodelSwappedPairBody_deterministic hn hp
  obtain ⟨hy,WR,hWR,hRows⟩ := internalSetPairRowsEnumeration_complete hX hu hGrammar.formula
  exact relational_unary_component_rows_complete _ _ rfl
    (hu.mem_cumulativeHierarchy_omega_of_free_codes (relational_names_hf hX)) hq hWB hWR hy hBody hRows

theorem internalGodelTriplePermutationEnumeration_complete (cycle : Bool) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTriplePermutationEnumeration cycle X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTriplePermutationEnumeration cycle X n t p,X,n,t,p,C]
          (boundedInternalGodelTriplePermutationEnumerationWitness cycle) := by
  have hn := relational_tail_mem_omega hp
  have hu := relational_zero_term ht
  obtain ⟨hq,WB,hWB,hBody⟩ := internalSetComponentBody_complete 3
    (relational_triple_body_production cycle) hX hn hp
  have hGrammar := relational_triple_component_bounded cycle hn hp
  obtain ⟨hy,WR,hWR,hRows⟩ := internalSetTripleRowsEnumeration_complete hX hu hGrammar.formula
  exact relational_unary_component_rows_complete _ _ rfl
    (hu.mem_cumulativeHierarchy_omega_of_free_codes (relational_names_hf hX)) hq hWB hWR hy hBody hRows

theorem internalGodelTripleCycleEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTripleCycleEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTripleCycleEnumeration X n t p,X,n,t,p,C]
          boundedInternalGodelTripleCycleEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_complete true hX ht hp

theorem internalGodelTripleSwapEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTripleSwapEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTripleSwapEnumeration X n t p,X,n,t,p,C]
          boundedInternalGodelTripleSwapEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_complete false hX ht hp

/-- The syntax producer and the earlier deterministic semantics refer
to the same named enumerator. This contract only covers bounded sources. -/
theorem internalGodelProdEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelProdEnumeration
      boundedInternalGodelProdEnumerationWitness := by
  refine ⟨boundedInternalGodelProdEnumerationWitness_membershipBounded,?_,?_,?_⟩
  · intro y X n t p C h
    exact boundedInternalSetComponentRowsWitness_sound
      (boundedInternalSetComponentBodyWitness_sound 2 internalGodelKPairBody_production)
      boundedInternalGodelProductRowsEnumerationWitness_sound h
  · intro y X n t p C D hCD h
    exact boundedInternalSetComponentRowsWitness_mono_support _ _ hCD h
  · intro X n t p hX ht _htHF hp
    exact internalGodelProdEnumeration_complete hX ht hp

theorem internalGodelInverseEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (1 : V) internalGodelInverseEnumeration
      boundedInternalGodelInverseEnumerationWitness := by
  refine ⟨boundedInternalGodelInverseEnumerationWitness_membershipBounded,?_,?_,?_⟩
  · intro y X n t p C h
    exact boundedInternalSetUnaryComponentRowsWitness_sound
      (boundedInternalSetComponentBodyWitness_sound 2 internalGodelSwappedPairBody_production)
      boundedInternalSetPairRowsEnumerationWitness_sound h
  · intro y X n t p C D hCD h
    exact boundedInternalSetUnaryComponentRowsWitness_mono_support _ _ hCD h
  · intro X n t p hX ht _htHF hp
    exact internalGodelInverseEnumeration_complete hX ht hp

theorem internalGodelTriplePermutationEnumeration_boundedSourceProduction (cycle : Bool) :
    IsInternalSetBoundedSourceProduction (1 : V) (internalGodelTriplePermutationEnumeration cycle)
      (boundedInternalGodelTriplePermutationEnumerationWitness cycle) := by
  refine ⟨boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded cycle,?_,?_,?_⟩
  · intro y X n t p C h
    exact boundedInternalSetUnaryComponentRowsWitness_sound
      (boundedInternalSetComponentBodyWitness_sound 3 (relational_triple_body_production cycle))
      boundedInternalSetTripleRowsEnumerationWitness_sound h
  · intro y X n t p C D hCD h
    exact boundedInternalSetUnaryComponentRowsWitness_mono_support _ _ hCD h
  · intro X n t p hX ht _htHF hp
    exact internalGodelTriplePermutationEnumeration_complete cycle hX ht hp

theorem internalGodelTripleCycleEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (1 : V) internalGodelTripleCycleEnumeration
      boundedInternalGodelTripleCycleEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_boundedSourceProduction true

theorem internalGodelTripleSwapEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (1 : V) internalGodelTripleSwapEnumeration
      boundedInternalGodelTripleSwapEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_boundedSourceProduction false

end LO.FirstOrder.SetTheory
