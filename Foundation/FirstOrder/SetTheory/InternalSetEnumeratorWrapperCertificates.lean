module

public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorProductionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.InternalSetNegationContainerBounded
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedConstructorCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal universal-enumeration production, in order y,X,n,t,p,C.
Both native negations and the given enumerator are checked explicitly. -/
def boundedInternalSetEnumeratorBallWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6
    (boundedInternalSetNegContainerWitness.subst ![#1,#6,#7] ⋏
      φ.subst ![#0,#3,#4,#5,#1,#7] ⋏
      boundedInternalSetNegContainerWitness.subst ![#2,#0,#7]))

theorem boundedInternalSetEnumeratorBallWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetEnumeratorBallWitness φ) :=
  .bex #5 (.bex #6 (.and (boundedInternalSetNegContainerWitness_membershipBounded.subst _)
    (.and (hφ.subst _) (boundedInternalSetNegContainerWitness_membershipBounded.subst _))))

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_boundedInternalSetEnumeratorBallWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorBallWitness φ) ↔
      ∃ q ∈ e 5, ∃ r ∈ e 5,
        (V ⊧/![q,e 4,e 5] boundedInternalSetNegContainerWitness) ∧
        (V ⊧/![r,e 1,e 2,e 3,q,e 5] φ) ∧
        (V ⊧/![e 0,r,e 5] boundedInternalSetNegContainerWitness) := by
  have hInner (ρ : Fin 8 → V) :
      V ⊧/ρ (boundedInternalSetNegContainerWitness.subst ![#1,#6,#7]) ↔
        V ⊧/![ρ 1,ρ 6,ρ 7] boundedInternalSetNegContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#6,#7] i : Semiterm ℒₛₑₜ Empty 8).valm V ρ Empty.elim) =
        ![ρ 1,ρ 6,ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hCall (ρ : Fin 8 → V) :
      V ⊧/ρ (φ.subst ![#0,#3,#4,#5,#1,#7]) ↔
        V ⊧/![ρ 0,ρ 3,ρ 4,ρ 5,ρ 1,ρ 7] φ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#3,#4,#5,#1,#7] i :
        Semiterm ℒₛₑₜ Empty 8).valm V ρ Empty.elim) = ![ρ 0,ρ 3,ρ 4,ρ 5,ρ 1,ρ 7] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hOuter (ρ : Fin 8 → V) :
      V ⊧/ρ (boundedInternalSetNegContainerWitness.subst ![#2,#0,#7]) ↔
        V ⊧/![ρ 2,ρ 0,ρ 7] boundedInternalSetNegContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#2,#0,#7] i : Semiterm ℒₛₑₜ Empty 8).valm V ρ Empty.elim) =
        ![ρ 2,ρ 0,ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorBallWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,hInner,hCall,hOuter]

attribute [local irreducible] boundedInternalSetEnumeratorBallWitness

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorBallWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ)
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetEnumeratorBallWitness φ)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetEnumeratorBallWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,hq,r,hr,hInner,hCall,hOuter⟩ := hData
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ ![y,X,n,t,p,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q,hCD _ hq,r,hCD _ hr,
    boundedInternalSetNegContainerWitness_mono_support hCD hInner,
    hP.mono hCD hCall,boundedInternalSetNegContainerWitness_mono_support hCD hOuter⟩

theorem boundedInternalSetEnumeratorBallWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetEnumeratorBallWitness φ)) :
    y = internalSetEnumeratorBall E X n t p := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,_hq,r,_hr,hInner,hCall,hOuter⟩ := hData
  have hq := (boundedInternalSetNegContainerWitness_sound hInner).2
  have hr := hP.sound hCall
  have hy := (boundedInternalSetNegContainerWitness_sound hOuter).2
  simpa only [internalSetEnumeratorBall,hq,hr] using hy

private theorem wrapper_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

private theorem wrapper_finite_hf {m : ℕ} (v : Fin m → V)
    (hv : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv i)

/-- The production contract is closed under the actual native Ball
wrapper, including full native source formulas and arbitrary native arity. -/
theorem internalSetEnumeratorBall_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorBall E X n t p,X,n,t,p,C]
          (boundedInternalSetEnumeratorBallWitness φ) := by
  let q := internalSetNeg p
  let r := E X n t q
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes (wrapper_names_hf hX)
  have hq : q ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hpHF
  obtain ⟨hr,CE,hCE,hCall⟩ := hP.complete hX ht hp.neg
  have hy : internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
    internalSetNeg_mem_cumulativeHierarchy_omega hr
  obtain ⟨CI,hCI,hInner⟩ := exists_hf_boundedInternalSetNegContainerWitness hpHF
  obtain ⟨CO,hCO,hOuter⟩ := exists_hf_boundedInternalSetNegContainerWitness hr
  let values : Fin 2 → V := ![q,r]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq,hr,fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  let C := ((CI ∪ CE) ∪ CO) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCI hCE) hCO)
      (wrapper_finite_hf values hValues)
  have hCIC : CI ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))))
  have hCEC : CE ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))))
  have hCOC : CO ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 2) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  refine ⟨hy,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ
    ![internalSetEnumeratorBall E X n t p,X,n,t,p,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q,hMem 0,r,hMem 1,boundedInternalSetNegContainerWitness_mono_support hCIC hInner,
    hP.mono hCEC hCall,boundedInternalSetNegContainerWitness_mono_support hCOC hOuter⟩

theorem internalSetEnumeratorBall_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorBall_complete hP hX ht hp).1

theorem exists_hf_boundedInternalSetEnumeratorBallWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorBall E X n t p,X,n,t,p,C]
        (boundedInternalSetEnumeratorBallWitness φ) :=
  (internalSetEnumeratorBall_complete hP hX ht hp).2

theorem internalSetEnumeratorBall_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalSetEnumeratorBall E X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] (boundedInternalSetEnumeratorBallWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorBallWitness hP hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetEnumeratorBallWitness_sound hP h

theorem IsInternalSetEnumeratorProduction.ball (hP : IsInternalSetEnumeratorProduction k E φ) :
    IsInternalSetEnumeratorProduction k (internalSetEnumeratorBall E)
      (boundedInternalSetEnumeratorBallWitness φ) := by
  refine ⟨boundedInternalSetEnumeratorBallWitness_membershipBounded hP.bounded,
    fun h ↦ boundedInternalSetEnumeratorBallWitness_sound hP h,
    fun hCD h ↦ boundedInternalSetEnumeratorBallWitness_mono_support hP hCD h,?_⟩
  intro X n t p hX ht hp
  exact internalSetEnumeratorBall_complete hP hX ht hp

/-- Literal membership production, in order y,X,n,z,t,C. The equality
body is constructed, never selected from a semantic existence claim. -/
def boundedInternalSetEnumeratorMemWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (boundedNumeralGraph 0 #3 ⋏
      boundedTaggedKPairGraph 0 #2 #3 ⋏
      boundedInternalSetTermShiftContainerWitness.subst ![#1,#7,#9] ⋏
      boundedInternalSetRelGraph #0 #3 #1 #2 ⋏
      φ.subst ![#4,#5,#6,#8,#0,#9]))))

theorem boundedInternalSetEnumeratorMemWitness_membershipBounded
    {ψ : Semisentence ℒₛₑₜ 6} (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedInternalSetEnumeratorMemWitness ψ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
          (.and (boundedInternalSetRelGraph_membershipBounded _ _ _ _) (hψ.subst _))))))))

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetEnumeratorMemWitness_iff
    (ψ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorMemWitness ψ) ↔
      ∃ i ∈ e 5, ∃ b ∈ e 5, ∃ w ∈ e 5, ∃ p ∈ e 5,
        i = (0 : V) ∧ b = internalSetBvar i ∧
        (V ⊧/![w,e 3,e 5] boundedInternalSetTermShiftContainerWitness) ∧
        p = internalSetRel i w b ∧ (V ⊧/![e 0,e 1,e 2,e 4,p,e 5] ψ) := by
  have hShift (ρ : Fin 10 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#1,#7,#9]) ↔
        V ⊧/![ρ 1,ρ 7,ρ 9] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#7,#9] i : Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) =
        ![ρ 1,ρ 7,ρ 9] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hCall (ρ : Fin 10 → V) :
      V ⊧/ρ (ψ.subst ![#4,#5,#6,#8,#0,#9]) ↔
        V ⊧/![ρ 4,ρ 5,ρ 6,ρ 8,ρ 0,ρ 9] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#4,#5,#6,#8,#0,#9] i :
        Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) = ![ρ 4,ρ 5,ρ 6,ρ 8,ρ 0,ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorMemWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedInternalSetRelGraph_iff,
    internalSetBvar,cast_zero_def,hShift,hCall]

attribute [local irreducible] boundedInternalSetEnumeratorMemWitness

theorem boundedInternalSetEnumeratorMemWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorMemWitness φ)) :
    V ⊧/![y,X,n,z,t,D] (boundedInternalSetEnumeratorMemWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,hi,b,hb,w,hw,p,hp,h0,hbEq,hShift,hpEq,hCall⟩ := hData
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ ![y,X,n,z,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i,hCD _ hi,b,hCD _ hb,w,hCD _ hw,p,hCD _ hp,h0,hbEq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hShift,hpEq,hP.mono hCD hCall⟩

theorem boundedInternalSetEnumeratorMemWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorMemWitness φ)) :
    y = internalSetEnumeratorMem E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,_hi,b,_hb,w,_hw,p,_hp,rfl,rfl,hShift,rfl,hCall⟩ := hData
  have hw := boundedInternalSetTermShiftContainerWitness_sound hShift
  simpa only [internalSetEnumeratorMem,hw] using hP.sound hCall

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem wrapper_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

/-- The actual shifted equality body is well formed in succ n; no
semantic enumerator-correctness or definability hypothesis is needed. -/
theorem internalSetEnumeratorMem_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorMem E X n z t,X,n,z,t,C]
          (boundedInternalSetEnumeratorMemWitness φ) := by
  let b := internalSetBvar (0 : V)
  let w := internalSetTermShift z
  let p := internalSetRel (0 : V) w b
  have hBody : IsInternalSetFormula X (succ n) p :=
    (IsInternalBoundedFormula.rel (by simp) hz.shift (wrapper_bound_zero hz.1)).formula
  obtain ⟨hy,CE,hCE,hCall⟩ := hP.complete hX ht hBody
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes (wrapper_names_hf hX)
  have hw : w ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega hzHF
  have hp : p ∈ cumulativeHierarchy (ω : V) := internalSetRel_mem_cumulativeHierarchy_omega h0 hw hb
  obtain ⟨CS,hCS,hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  let values : Fin 4 → V := ![0,b,w,p]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0,hb,hw,hp,fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  let C := (CS ∪ CE) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCE)
      (wrapper_finite_hf values hValues)
  have hCSC : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCEC : CE ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 4) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  refine ⟨hy,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ
    ![internalSetEnumeratorMem E X n z t,X,n,z,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨0,hMem 0,b,hMem 1,w,hMem 2,p,hMem 3,rfl,rfl,
    boundedInternalSetTermShiftContainerWitness_mono_support hCSC hShift,rfl,hP.mono hCEC hCall⟩

theorem internalSetEnumeratorMem_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorMem_complete hP hX hz ht).1

theorem exists_hf_boundedInternalSetEnumeratorMemWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorMem E X n z t,X,n,z,t,C]
        (boundedInternalSetEnumeratorMemWitness φ) :=
  (internalSetEnumeratorMem_complete hP hX hz ht).2

theorem internalSetEnumeratorMem_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorMem E X n z t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorMemWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorMemWitness hP hX hz ht
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetEnumeratorMemWitness_sound hP h

end LO.FirstOrder.SetTheory
