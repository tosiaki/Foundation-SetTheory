module

public import Foundation.FirstOrder.SetTheory.InternalGodelSuppliedBodies
public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedHistoryConsumers
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal fixed-label body certificates. The inherited producer is
used only with bounded source completeness, including for the five
primitives which do not have a full-source enumerator producer. -/
def boundedInternalGodelSuppliedBinaryBodyFixedWitness (i : Fin 5) :
    Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetDeterministicBodyWitness
    (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i)

def boundedInternalGodelSuppliedUnaryBodyFixedWitness (i : Fin 5) :
    Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetDeterministicBodyWitness
    (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i)

theorem boundedInternalGodelSuppliedBinaryBodyFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedBinaryBodyFixedWitness i) :=
  boundedInternalSetDeterministicBodyWitness_membershipBounded
    (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded i)

theorem boundedInternalGodelSuppliedUnaryBodyFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedUnaryBodyFixedWitness i) :=
  boundedInternalSetDeterministicBodyWitness_membershipBounded
    (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded i)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem primitiveBody_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

section Generic
variable {k : V} {E : V → V → V → V → V}
variable [ℒₛₑₜ-function₄[V] E] {φ : Semisentence ℒₛₑₜ 6}

private theorem primitiveBody_sound (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetDeterministicBodyWitness φ)) :
    y = internalSetDeterministicBodyElimination E X n t p := by
  obtain ⟨Y,_hY,one,_hOne,hole,_hHole,source,_hSource,nt,_hnt,tail,_hTail,
    seed,_hSeed,zero,_hZero,WI,_hWI,WG,_hWG,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hInst,hGuard⟩ :=
    (eval_boundedInternalSetDeterministicBodyWitness_iff φ ![y,X,n,t,p,W]).mp h
  have hSource := (boundedInternalSetBodyInstantiationWitness_sound hInst).2.2.2
  have hOutput := (boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource hP hGuard).2.2
  rw [hSource] at hOutput
  exact hOutput

private theorem primitiveBody_complete
    {F : V → V} (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetDeterministicBodyElimination E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetDeterministicBodyElimination E X n t p,X,n,t,p,W]
          (boundedInternalSetDeterministicBodyWitness φ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hY : insert X X ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hX hX
  have hHole : IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn,by simp⟩
  have hpY : IsInternalBoundedFormula (insert X X) (succ n) p :=
    hp.mono_free (fun i hi ↦ by simp [hi])
  let source := internalSetDeterministicBodySource X n p
  let nt := ⟨n,t⟩ₖ
  let tail := ⟨X,nt⟩ₖ
  let seed := internalSetGuardedEliminationSeed X X n t
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hnt : nt ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF htHF
  have hTail : tail ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hnt
  have hSeed : seed ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hTail
  have hSource : source ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hY hHole hpY.formula
  obtain ⟨WI,hWI,hInst⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hY hHole hpY.formula
  have hSourceTyped : IsInternalBoundedFormula (insert X X)
      (internalSetGuardedEliminationContextAt seed (0 : V)) source := by
    simpa only [internalSetGuardedEliminationContextAt_zero,seed,internalSetGuardedEliminationSeed,
      kpair.π₁_kpair,kpair.π₂_kpair] using internalSetDeterministicBodySource_bounded hp
  have hTail' : kpair.π₂ seed ∈ cumulativeHierarchy (ω : V) := by
    simpa only [seed,internalSetGuardedEliminationSeed,kpair.π₂_kpair] using hTail
  obtain ⟨WG,hWG,hGuard⟩ :=
    internalSetGuardedHistoryOutput_complete_of_boundedSource hP hE hn ht hTail' hSource zero_mem_ω hSourceTyped
  let values : Fin 10 → V := ![insert X X,(1 : V),internalSetFvar X,source,nt,tail,seed,(0 : V),WI,WG]
  have hOne : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hHoleHF := internalSetFvar_mem_cumulativeHierarchy_omega hX
  have hZero : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hY,hOne,hHoleHF,hSource,hnt,hTail,hSeed,hZero,hWI,hWG,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 10) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hOut := (internalSetDeterministicBodyElimination_bounded hE ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX)
  refine ⟨hOut,W,primitiveBody_finite_hf values hValues,?_⟩
  apply (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mpr
  exact ⟨insert X X,hMem 0,(1 : V),hMem 1,internalSetFvar X,hMem 2,source,hMem 3,
    nt,hMem 4,tail,hMem 5,seed,hMem 6,(0 : V),hMem 7,WI,hMem 8,WG,hMem 9,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,hInst,hGuard⟩


/-- Systematic one-way weak-source body adapter. It uses the unchanged
literal body matrix and never upgrades bounded-source production to
full-source production. No definability of F is required. -/
theorem internalGodelPrimitiveBody_production {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) :
    IsInternalSetBoundedSourceProduction k (internalSetDeterministicBodyElimination E)
      (boundedInternalSetDeterministicBodyWitness φ) := by
  refine ⟨boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded,
    fun h ↦ primitiveBody_sound hP h,
    fun hCD h ↦ boundedInternalSetDeterministicBodyWitness_mono_support hCD h,?_⟩
  intro X n t p hX ht htHF hp
  exact primitiveBody_complete hP hE hX ht htHF hp

end Generic

theorem internalGodelSuppliedBinaryBody_fixedProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (2 : V) (internalGodelSuppliedBinaryBody (i.val : V))
      (boundedInternalGodelSuppliedBinaryBodyFixedWitness i) := by
  have hEq : internalGodelSuppliedBinaryBody (i.val : V) =
      internalSetDeterministicBodyElimination (internalGodelSuppliedBinaryEnumeratorFixed i) := by
    funext X n t p
    exact internalGodelSuppliedBinaryBody_eq_fixed i X n t p
  rw [hEq]
  exact internalGodelPrimitiveBody_production
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i)
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i)

theorem internalGodelSuppliedUnaryBody_fixedProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (1 : V) (internalGodelSuppliedUnaryBody (i.val : V))
      (boundedInternalGodelSuppliedUnaryBodyFixedWitness i) := by
  have hEq : internalGodelSuppliedUnaryBody (i.val : V) =
      internalSetDeterministicBodyElimination (internalGodelSuppliedUnaryEnumeratorFixed i) := by
    funext X n t p
    exact internalGodelSuppliedUnaryBody_eq_fixed i X n t p
  rw [hEq]
  exact internalGodelPrimitiveBody_production
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i)
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i)

private def primitiveBodyUniformWitness (φ : Fin 5 → Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((φ i).subst ![#0,#2,#3,#4,#5,#6])

private theorem primitiveBodyUniformWitness_bounded (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (primitiveBodyUniformWitness φ) := by
  have hDisj {m l : ℕ} (ψ : Fin m → Semisentence ℒₛₑₜ l)
      (hψ : ∀ i, IsMembershipBounded (ψ i)) : IsMembershipBounded (Matrix.disj ψ) := by
    induction m with
    | zero => exact .falsum
    | succ m ih => exact .or (hψ 0) (ih (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ))
  exact hDisj _ (fun i ↦ .and (boundedNumeralGraph_membershipBounded _ _)
    ((hφ i).subst _))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem primitiveBodyUniformWitness_eval
    (φ : Fin 5 → Semisentence ℒₛₑₜ 6) (e : Fin 7 → V) :
    V ⊧/e (primitiveBodyUniformWitness φ) ↔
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
  simp only [primitiveBodyUniformWitness,Matrix.disj_hom_prop,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff,Semiterm.val_bvar,hSub]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem primitiveBodyUniformView_mono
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

/-- Uniform native-opcode body matrix in order y,o,X,n,t,p,C.
It checks literal syntax production, not semantic equivalence. -/
def boundedInternalGodelSuppliedBinaryBodyWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedBinaryBodyFixedWitness i).subst ![#0,#2,#3,#4,#5,#6])

def boundedInternalGodelSuppliedUnaryBodyWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedUnaryBodyFixedWitness i).subst ![#0,#2,#3,#4,#5,#6])

theorem boundedInternalGodelSuppliedBinaryBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedBinaryBodyWitness :=
  primitiveBodyUniformWitness_bounded boundedInternalGodelSuppliedBinaryBodyFixedWitness
    boundedInternalGodelSuppliedBinaryBodyFixedWitness_membershipBounded

theorem boundedInternalGodelSuppliedUnaryBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedUnaryBodyWitness :=
  primitiveBodyUniformWitness_bounded boundedInternalGodelSuppliedUnaryBodyFixedWitness
    boundedInternalGodelSuppliedUnaryBodyFixedWitness_membershipBounded

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedBinaryBodyWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6] (boundedInternalGodelSuppliedBinaryBodyFixedWitness i) :=
  primitiveBodyUniformWitness_eval boundedInternalGodelSuppliedBinaryBodyFixedWitness e

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedUnaryBodyWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5,e 6] (boundedInternalGodelSuppliedUnaryBodyFixedWitness i) :=
  primitiveBodyUniformWitness_eval boundedInternalGodelSuppliedUnaryBodyFixedWitness e

theorem boundedInternalGodelSuppliedBinaryBodyWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedBinaryBodyWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedBinaryBody o X n t p := by
  obtain ⟨i,rfl,h⟩ :=
    (eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff ![y,o,X,n,t,p,C]).mp h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,
    (internalGodelSuppliedBinaryBody_fixedProduction (V := V) i).sound h⟩

theorem boundedInternalGodelSuppliedUnaryBodyWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedUnaryBodyWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedUnaryBody o X n t p := by
  obtain ⟨i,rfl,h⟩ :=
    (eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff ![y,o,X,n,t,p,C]).mp h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,
    (internalGodelSuppliedUnaryBody_fixedProduction (V := V) i).sound h⟩

theorem boundedInternalGodelSuppliedBinaryBodyWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedBinaryBodyWitness) :
    V ⊧/![y,o,X,n,t,p,D] boundedInternalGodelSuppliedBinaryBodyWitness := by
  refine primitiveBodyUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedBinaryBodyFixedWitness boundedInternalGodelSuppliedBinaryBodyWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedBinaryBody_fixedProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

theorem boundedInternalGodelSuppliedUnaryBodyWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedUnaryBodyWitness) :
    V ⊧/![y,o,X,n,t,p,D] boundedInternalGodelSuppliedUnaryBodyWitness := by
  refine primitiveBodyUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedUnaryBodyFixedWitness boundedInternalGodelSuppliedUnaryBodyWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedUnaryBody_fixedProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

/-- Finite native primitive arity supplies actual mapHF; no assertion
that an arbitrary typed map at an infinite arity is HF is used. -/
theorem internalGodelSuppliedBinaryBody_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedBinaryBody o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedBinaryBody o X n t p,o,X,n,t,p,C]
          boundedInternalGodelSuppliedBinaryBodyWitness := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  have htHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 2) ht
  obtain ⟨hy,C,hC,h⟩ := (internalGodelSuppliedBinaryBody_fixedProduction (V := V) i).complete hX ht htHF hp
  exact ⟨hy,C,hC,(eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff
    ![internalGodelSuppliedBinaryBody (i.val : V) X n t p,(i.val : V),X,n,t,p,C]).mpr ⟨i,rfl,h⟩⟩

theorem internalGodelSuppliedUnaryBody_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedUnaryBody o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedUnaryBody o X n t p,o,X,n,t,p,C]
          boundedInternalGodelSuppliedUnaryBodyWitness := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  have htHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 1) ht
  obtain ⟨hy,C,hC,h⟩ := (internalGodelSuppliedUnaryBody_fixedProduction (V := V) i).complete hX ht htHF hp
  exact ⟨hy,C,hC,(eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff
    ![internalGodelSuppliedUnaryBody (i.val : V) X n t p,(i.val : V),X,n,t,p,C]).mpr ⟨i,rfl,h⟩⟩

theorem internalGodelSuppliedBinaryBody_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedBinaryBody o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedBinaryBodyWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedBinaryBody_complete ho hX ht hp).2
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalGodelSuppliedBinaryBodyWitness_sound h).2

theorem internalGodelSuppliedUnaryBody_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedUnaryBody o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,o,X,n,t,p,C] boundedInternalGodelSuppliedUnaryBodyWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedUnaryBody_complete ho hX ht hp).2
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalGodelSuppliedUnaryBodyWitness_sound h).2

end LO.FirstOrder.SetTheory

