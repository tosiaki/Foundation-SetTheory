module

public import Foundation.FirstOrder.SetTheory.InternalGodelComponentEnumerators
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedBodyProduction
public import Foundation.FirstOrder.SetTheory.InternalSetBodyLiftCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenameBounded
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The unchanged identity component map is a closed finite literal.
The support coordinate is unused, including at external arity zero. -/
def boundedInternalSetComponentArgumentMapWitness (r : ℕ) : Semisentence ℒₛₑₜ 2 :=
  boundedSetCodeExprFiniteSetGraph
    (internalSetClosedBoundRenamingEntryExpr (id : Fin r → Fin r)) #0

theorem boundedInternalSetComponentArgumentMapWitness_membershipBounded (r : ℕ) :
    IsMembershipBounded (boundedInternalSetComponentArgumentMapWitness r) :=
  boundedSetCodeExprFiniteSetGraph_membershipBounded _ _

/-- Arguments y,X,n,p,C. The five bounded auxiliaries are the actual
fresh context, constant component map, lifted continuation, and the two
unchanged local certificate supports. No body is selected semantically. -/
def boundedInternalSetComponentBodyWitness (r : ℕ)
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8
      (boundedInternalSetFixedContextGraph r #4 #7 ⋏
        (boundedInternalSetComponentArgumentMapWitness r).subst ![#3,#9] ⋏
        (boundedInternalSetBodyLiftWitness r).subst ![#2,#6,#7,#8,#1] ⋏
        φ.subst ![#5,#6,#4,#3,#2,#0])))))

theorem boundedInternalSetComponentBodyWitness_membershipBounded (r : ℕ)
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetComponentBodyWitness r φ) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (.and (boundedInternalSetFixedContextGraph_membershipBounded r #4 #7)
      (.and ((boundedInternalSetComponentArgumentMapWitness_membershipBounded r).subst ![#3,#9])
        (.and ((boundedInternalSetBodyLiftWitness_membershipBounded r).subst ![#2,#6,#7,#8,#1])
          (hφ.subst ![#5,#6,#4,#3,#2,#0]))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetComponentArgumentMapWitness_iff (r : ℕ) (e : Fin 2 → V) :
    V ⊧/e (boundedInternalSetComponentArgumentMapWitness r) ↔
      e 0 = internalSetComponentArgumentMap r := by
  have hRows :
      (fun i : Fin r ↦
        (internalSetClosedBoundRenamingEntryExpr (id : Fin r → Fin r) i).value (V := V)) =
      (fun i : Fin r ↦ (⟨(i.val : V),internalSetBvar (i.val : V)⟩ₖ : V)) := by
    funext i
    simp only [internalSetClosedBoundRenamingEntryExpr,SetCodeExpr.value,SetCodeExpr.value_nat,
      internalSetBvar]
    rfl
  unfold boundedInternalSetComponentArgumentMapWitness
  rw [eval_boundedSetCodeExprFiniteSetGraph_iff,hRows]
  rfl

theorem boundedInternalSetComponentArgumentMapWitness_sound (r : ℕ) {b C : V}
    (h : V ⊧/![b,C] (boundedInternalSetComponentArgumentMapWitness r)) :
    b = internalSetComponentArgumentMap r :=
  (eval_boundedInternalSetComponentArgumentMapWitness_iff r ![b,C]).mp h

theorem boundedInternalSetComponentArgumentMapWitness_mono_support (r : ℕ) {b C D : V}
    (_hCD : C ⊆ D)
    (h : V ⊧/![b,C] (boundedInternalSetComponentArgumentMapWitness r)) :
    V ⊧/![b,D] (boundedInternalSetComponentArgumentMapWitness r) :=
  (eval_boundedInternalSetComponentArgumentMapWitness_iff r ![b,D]).mpr
    ((eval_boundedInternalSetComponentArgumentMapWitness_iff r ![b,C]).mp h)

theorem boundedInternalSetComponentArgumentMapWitness_complete (r : ℕ) (C : V) :
    V ⊧/![internalSetComponentArgumentMap r,C]
      (boundedInternalSetComponentArgumentMapWitness r) :=
  (eval_boundedInternalSetComponentArgumentMapWitness_iff r _).mpr rfl

theorem eval_boundedInternalSetComponentBodyWitness_iff (r : ℕ)
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetComponentBodyWitness r φ) ↔
      ∃ N ∈ e 4, ∃ b ∈ e 4, ∃ L ∈ e 4, ∃ WL ∈ e 4, ∃ WB ∈ e 4,
        N = internalSetNativeContext r (e 2) ∧
          b = internalSetComponentArgumentMap r ∧
          (V ⊧/![L,e 1,e 2,e 3,WL] (boundedInternalSetBodyLiftWitness r)) ∧
          V ⊧/![e 0,e 1,N,b,L,WB] φ := by
  have hMap (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetComponentArgumentMapWitness r).subst ![#3,#9]) ↔
      V ⊧/![ρ 3,ρ 9] (boundedInternalSetComponentArgumentMapWitness r) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#3,#9] i : Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) =
        ![ρ 3,ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hLift (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness r).subst ![#2,#6,#7,#8,#1]) ↔
      V ⊧/![ρ 2,ρ 6,ρ 7,ρ 8,ρ 1] (boundedInternalSetBodyLiftWitness r) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#2,#6,#7,#8,#1] i :
        Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) = ![ρ 2,ρ 6,ρ 7,ρ 8,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hBody (ρ : Fin 10 → V) :
      V ⊧/ρ (φ.subst ![#5,#6,#4,#3,#2,#0]) ↔
      V ⊧/![ρ 5,ρ 6,ρ 4,ρ 3,ρ 2,ρ 0] φ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#6,#4,#3,#2,#0] i :
        Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) = ![ρ 5,ρ 6,ρ 4,ρ 3,ρ 2,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetComponentBodyWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedInternalSetFixedContextGraph_iff,hMap,hLift,hBody,
    eval_boundedInternalSetComponentArgumentMapWitness_iff,Semiterm.val_bvar,Matrix.cons_val]

attribute [local irreducible] boundedInternalSetComponentBodyWitness

/-- Outer support transport leaves both actual child certificates
unchanged. No body producer, formula guard, or child monotonicity is used. -/
theorem boundedInternalSetComponentBodyWitness_mono_support (r : ℕ)
    (φ : Semisentence ℒₛₑₜ 6) {y X n p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,p,C] (boundedInternalSetComponentBodyWitness r φ)) :
    V ⊧/![y,X,n,p,D] (boundedInternalSetComponentBodyWitness r φ) := by
  obtain ⟨N,hN,b,hb,L,hL,WL,hWL,WB,hWB,hRest⟩ :=
    (eval_boundedInternalSetComponentBodyWitness_iff r φ ![y,X,n,p,C]).mp h
  exact (eval_boundedInternalSetComponentBodyWitness_iff r φ ![y,X,n,p,D]).mpr
    ⟨N,hCD _ hN,b,hCD _ hb,L,hCD _ hL,WL,hCD _ hWL,WB,hCD _ hWB,hRest⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetComponentArgumentMap_mem_cumulativeHierarchy_omega (r : ℕ) :
    (internalSetComponentArgumentMap r : V) ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega
    (fun i : Fin r ↦ internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) i.val)))

theorem exists_hf_boundedInternalSetComponentArgumentMapWitness (r : ℕ) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetComponentArgumentMap r,C]
        (boundedInternalSetComponentArgumentMapWitness r) :=
  ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
    boundedInternalSetComponentArgumentMapWitness_complete r ∅⟩

theorem boundedInternalSetComponentBodyWitness_sound (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {y X n p C : V}
    (h : V ⊧/![y,X,n,p,C] (boundedInternalSetComponentBodyWitness r φ)) :
    y = internalSetComponentBody r B X n p := by
  obtain ⟨N,_hN,b,_hb,L,_hL,WL,_hWL,WB,_hWB,heN,heb,hLift,hBody⟩ :=
    (eval_boundedInternalSetComponentBodyWitness_iff r φ ![y,X,n,p,C]).mp h
  have heL := (boundedInternalSetBodyLiftWitness_sound r hLift).2.2.2
  have heY := hP.sound hBody
  rw [heN,heb,heL] at heY
  exact heY

/-- This is bounded-source production only. The constant actual map has
an independent HF bound; no source or output is bounded merely because a
certificate support is HF. No semantic F or definability of B is assumed. -/
theorem internalSetComponentBody_complete (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetComponentBody r B X n p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetComponentBody r B X n p,X,n,p,C]
          (boundedInternalSetComponentBodyWitness r φ) := by
  let N := internalSetNativeContext r n
  let b : V := internalSetComponentArgumentMap r
  let L := internalSetBoundedBodyLift r X n p
  have hN := mem_cumulativeHierarchy_omega_of_mem_omega
    (internalSetNativeContext_mem_omega hn r)
  have hb := internalSetComponentArgumentMap_mem_cumulativeHierarchy_omega (V := V) r
  have hL := internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega r hX hn hp.formula
  have hbTyped := internalSetComponentArgumentMap_mem_function (X := X) r hn
  have hLBounded := internalSetBoundedBodyLift_bounded hn hp r
  obtain ⟨hy,WB,hWB,hAcceptB⟩ := hP.complete hX hbTyped hb hLBounded
  obtain ⟨WL,hWL,hAcceptL⟩ := exists_hf_boundedInternalSetBodyLiftWitness r hX hn hp.formula
  let values : Fin 5 → V := ![N,b,L,WL,WB]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN,hb,hL,hWL,hWB,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact hValues i)
  have hMem (i : Fin 5) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨hy,C,hC,(eval_boundedInternalSetComponentBodyWitness_iff r φ
      ![internalSetComponentBody r B X n p,X,n,p,C]).mpr
    ⟨N,hMem 0,b,hMem 1,L,hMem 2,WL,hMem 3,WB,hMem 4,rfl,rfl,hAcceptL,hAcceptB⟩⟩

theorem exists_hf_boundedInternalSetComponentBodyWitness (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetComponentBody r B X n p,X,n,p,C]
        (boundedInternalSetComponentBodyWitness r φ) :=
  (internalSetComponentBody_complete r hP hX hn hp).2

theorem internalSetComponentBody_eq_iff_hf_bounded_certificate (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalSetComponentBody r B X n p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,p,C] (boundedInternalSetComponentBodyWitness r φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetComponentBodyWitness r hP hX hn hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetComponentBodyWitness_sound r hP h

end LO.FirstOrder.SetTheory
