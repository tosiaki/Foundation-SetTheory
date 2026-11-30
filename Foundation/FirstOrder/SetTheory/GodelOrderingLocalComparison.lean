module

public import Foundation.FirstOrder.SetTheory.GodelOrderingFiniteCertificates
public import Foundation.FirstOrder.SetTheory.ConstructibleOrderingLocalClosure
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalGeneration
public import Foundation.FirstOrder.SetTheory.LevyUniformFunctionClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- Five named finite comparison witnesses followed by the four original
arguments; the finite-state certificate supplies its own intrinsic index guard. -/
def localGodelOrderingHullComparisonBodyFormula : Semisentence ℒₛₑₜ 9 :=
  boundedKPairGraph #4 #8 #7 ⋏ (boundedNumeralGraph 0 #0 ⋏
    (godelOrderingFiniteStateFormula.subst ![#2,#0,#4,#3] ⋏
      (boundedPi2Graph #1 #2 ⋏ boundedPairMemGraph #1 #5 #6)))

/-- Pair comparison has a native finite-round certificate. Arguments are
(x,y,old-order,old-carrier); the named seed is carrier-first. Neither the
whole omega history nor its union relation is a witness. -/
def localGodelOrderingHullComparisonFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ (∃⁰ localGodelOrderingHullComparisonBodyFormula))))

theorem godelOrderingFiniteStateFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 godelOrderingFiniteStateFormula := by
  have hBound : IsMembershipBounded
      ((boundedFiniteIterationWitness boundedGodelOrderingFiniteStep).subst
        (![#3,#4,#5,#6,#2,#1,#0] : Fin 7 → Semiterm ℒₛₑₜ Empty 7)) :=
    (boundedFiniteIterationWitness_membershipBounded
      boundedGodelOrderingFiniteStep_membershipBounded).subst _
  exact (IsLevyFormula.of_bounded 𝚷 hBound).sigma.exs.exs

theorem localGodelOrderingHullComparisonFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 localGodelOrderingHullComparisonFormula := by
  have hBound {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (h : IsMembershipBounded φ) :
      IsLevyFormula.{0,v} 𝚺 1 φ := (IsLevyFormula.of_bounded 𝚺 h).of_zero
  exact ((hBound (boundedKPairGraph_membershipBounded _ _ _)).and
    ((hBound (boundedNumeralGraph_membershipBounded 0 _)).and
      ((godelOrderingFiniteStateFormula_sigmaOne.rew (Rew.subst ![#2,#0,#4,#3])).and
        ((hBound (boundedPi2Graph_membershipBounded _ _)).and
          (hBound (boundedPairMemGraph_membershipBounded _ _ _)))))).exs.exs.exs.exs.exs

variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Exact ambient finite-state semantics, with an arbitrary deliberately
unused parameter. Every natural index is native, not externally decoded. -/
theorem eval_godelOrderingFiniteStateFormula (R S y n Y : V) :
    V ⊧/![y,Y,⟨S,R⟩ₖ,n] godelOrderingFiniteStateFormula ↔
      n ∈ (ω : V) ∧ y = godelOrderingState R S n := by
  rw [godelOrderingFiniteStateFormula,eval_finiteIterationCertificateGraph_iff]
  constructor
  · rintro ⟨h,K,U,hAccept⟩
    exact boundedFiniteIterationWitness_sound boundedGodelOrderingFiniteStep
      (fun _ p ↦ godelOrderingStateStep p) Y
      (fun _ _ _ _ h ↦ boundedGodelOrderingFiniteStep_sound _ h)
      (godelOrderingState R S) (by definability) (godelOrderingState_zero R S)
      (fun i hi ↦ godelOrderingState_succ R S hi) hAccept
  · rintro ⟨hn,rfl⟩
    obtain ⟨h,K,U,hAccept⟩ := exists_boundedFiniteIterationWitness boundedGodelOrderingFiniteStep
      Y (godelOrderingState R S) (by definability) (fun i _hi ↦
        ⟨finiteVectorSet (godelOrderingFiniteStepWitnesses (godelOrderingState R S i)),
          by simpa only [godelOrderingState_succ R S _hi] using
            godelOrderingFiniteStepWitnesses_accept (godelOrderingState R S i) Y⟩) hn
    exact ⟨h,K,U,by simpa only [godelOrderingState_zero] using hAccept⟩

/-- The actual raw hull relation is the union of its native finite-round
relations. A well-order hypothesis is not needed for this equality. -/
theorem kpair_mem_godelOrderingHullOrder_iff {R S x y : V} :
    ⟨x,y⟩ₖ ∈ godelOrderingHullOrder R S ↔
      ∃ n ∈ (ω : V), ⟨x,y⟩ₖ ∈ kpair.π₂ (godelOrderingState R S n) := by
  rw [godelOrderingHullOrder,mem_wellOrderFamilyRelation]
  constructor
  · rintro ⟨X,T,hXT,hPair⟩
    obtain ⟨n,hn,_hX,rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
    exact ⟨n,hn,hPair⟩
  · rintro ⟨n,hn,hPair⟩
    exact ⟨_,_,kpair_mem_godelOrderingHullFamily.mpr ⟨n,hn,rfl,rfl⟩,hPair⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem comparisonBody_eval (e : Fin 9 → V) :
    V ⊧/e localGodelOrderingHullComparisonBodyFormula ↔
      e 4 = ⟨e 8,e 7⟩ₖ ∧ e 0 = (0 : V) ∧
        (V ⊧/![e 2,e 0,e 4,e 3] godelOrderingFiniteStateFormula) ∧
          e 1 = kpair.π₂ (e 2) ∧ ⟨e 5,e 6⟩ₖ ∈ e 1 := by
  have hFinite : V ⊧/e (godelOrderingFiniteStateFormula.subst ![#2,#0,#4,#3]) ↔
      V ⊧/![e 2,e 0,e 4,e 3] godelOrderingFiniteStateFormula := by
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ V ⊧/w godelOrderingFiniteStateFormula)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)))) i
  simp only [localGodelOrderingHullComparisonBodyFormula,LogicalConnective.HomClass.map_and,
    eval_boundedKPairGraph_iff,eval_boundedNumeralGraph_iff,hFinite,
    eval_boundedPi2Graph_iff,eval_boundedPairMemGraph_iff,Semiterm.val_bvar]
  simp only [LogicalConnective.Prop.and_eq,cast_zero_def,zero_def]

/-- The fixed finite-round formula defines the existing whole-hull pair
relation, without collecting that whole relation as a local witness. -/
theorem eval_localGodelOrderingHullComparisonFormula (e : Fin 4 → V) :
    V ⊧/e localGodelOrderingHullComparisonFormula ↔
      ⟨e 0,e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) := by
  simp only [localGodelOrderingHullComparisonFormula,Semiformula.eval_ex,comparisonBody_eval]
  change (∃ seed n p q z : V, seed = ⟨e 3,e 2⟩ₖ ∧ z = 0 ∧
    (V ⊧/![p,z,seed,n] godelOrderingFiniteStateFormula) ∧ q = kpair.π₂ p ∧
      ⟨e 0,e 1⟩ₖ ∈ q) ↔ _
  rw [kpair_mem_godelOrderingHullOrder_iff]
  constructor
  · rintro ⟨seed,n,p,q,z,rfl,rfl,hFinite,rfl,hPair⟩
    obtain ⟨hn,rfl⟩ := (eval_godelOrderingFiniteStateFormula (e 2) (e 3) p n 0).mp hFinite
    exact ⟨n,hn,hPair⟩
  · rintro ⟨n,hn,hPair⟩
    exact ⟨⟨e 3,e 2⟩ₖ,n,godelOrderingState (e 2) (e 3) n,
      kpair.π₂ (godelOrderingState (e 2) (e 3) n),0,rfl,rfl,
      (eval_godelOrderingFiniteStateFormula _ _ _ _ _).mpr ⟨hn,rfl⟩,rfl,hPair⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem comparisonBody_local {M : V} (hTrans : IsTransitive M)
    (e : Fin 9 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localGodelOrderingHullComparisonBodyFormula ↔
      e 4 = ⟨e 8,e 7⟩ₖ ∧ e 0 = (0 : V) ∧
        evalInSet M ![e 2,e 0,e 4,e 3] Empty.elim godelOrderingFiniteStateFormula ∧
          e 1 = kpair.π₂ (e 2) ∧ ⟨e 5,e 6⟩ₖ ∈ e 1 := by
  have hb {φ : Semisentence ℒₛₑₜ 9} (hφ : IsMembershipBounded φ) :
      evalInSet M e Empty.elim φ ↔ V ⊧/e φ :=
    hφ.evalInSet_iff (fun A hA b hb ↦ hTrans.transitive A hA b hb)
      e Empty.elim he (fun i ↦ nomatch i)
  have hPair := hb (boundedKPairGraph_membershipBounded (#4 : Semiterm ℒₛₑₜ Empty 9) #8 #7)
  have hZero := hb (boundedNumeralGraph_membershipBounded 0 (#0 : Semiterm ℒₛₑₜ Empty 9))
  have hPi := hb (boundedPi2Graph_membershipBounded (#1 : Semiterm ℒₛₑₜ Empty 9) #2)
  have hMem := hb (boundedPairMemGraph_membershipBounded (#1 : Semiterm ℒₛₑₜ Empty 9) #5 #6)
  have hFinite : evalInSet M e Empty.elim
      (godelOrderingFiniteStateFormula.subst ![#2,#0,#4,#3]) ↔
      evalInSet M ![e 2,e 0,e 4,e 3] Empty.elim godelOrderingFiniteStateFormula := by
    rw [evalInSet_closed_subst M _ _ e he]
    apply iff_of_eq
    apply congrArg (fun w ↦ evalInSet M w Empty.elim godelOrderingFiniteStateFormula)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)))) i
  simp only [localGodelOrderingHullComparisonBodyFormula,evalInSet_and_iff,hPair,hZero,hFinite,hPi,hMem,
    eval_boundedKPairGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedPi2Graph_iff,eval_boundedPairMemGraph_iff,Semiterm.val_bvar]
  simp only [cast_zero_def,zero_def]

/-- Local soundness uses transitivity and named inputs only. No closure,
omega-set witness, local ZF instance or whole-hull witness is required. -/
theorem evalInSet_localGodelOrderingHullComparisonFormula_sound {M : V}
    (hTrans : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (h : evalInSet M e Empty.elim localGodelOrderingHullComparisonFormula) :
    ⟨e 0,e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) := by
  simp only [localGodelOrderingHullComparisonFormula,evalInSet_exs_iff] at h
  obtain ⟨seed,hSeed,n,hn,p,hp,q,hq,z,hz,hBody⟩ := h
  have hEnv : ∀ i, (z :> q :> p :> n :> seed :> e) i ∈ M :=
    Fin.cases hz (Fin.cases hq (Fin.cases hp (Fin.cases hn (Fin.cases hSeed he))))
  obtain ⟨hSeedEq,hZero,hFinite,hPi,hPair⟩ := (comparisonBody_local hTrans _ hEnv).mp hBody
  change seed = ⟨e 3,e 2⟩ₖ at hSeedEq
  change z = 0 at hZero
  change q = kpair.π₂ p at hPi
  change ⟨e 0,e 1⟩ₖ ∈ q at hPair
  have hFiniteGlobal := evalInSet_finiteIterationCertificateGraph_upward
    (fun A hA b hb ↦ hTrans.transitive A hA b hb)
    boundedGodelOrderingFiniteStep_membershipBounded ![p,z,seed,n]
    (Fin.cases hp (Fin.cases hz (Fin.cases hSeed (Fin.cases hn (fun i ↦ Fin.elim0 i))))) hFinite
  change V ⊧/![p,z,seed,n] godelOrderingFiniteStateFormula at hFiniteGlobal
  rw [hSeedEq,hZero] at hFiniteGlobal
  obtain ⟨hnω,hpEq⟩ := (eval_godelOrderingFiniteStateFormula (e 2) (e 3) p n 0).mp hFiniteGlobal
  apply kpair_mem_godelOrderingHullOrder_iff.mpr
  exact ⟨n,hnω,by simpa only [hPi,hpEq] using hPair⟩

/-- Every locally needed finite trace and primitive witness is available
under the displayed setwise closure premise. The whole union order need
not itself be a member of M. -/
theorem evalInSet_localGodelOrderingHullComparisonFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localGodelOrderingHullComparisonFormula ↔
      ⟨e 0,e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) := by
  constructor
  · exact evalInSet_localGodelOrderingHullComparisonFormula_sound hTrans e he
  · intro hPair
    obtain ⟨n,hn,hPair⟩ := kpair_mem_godelOrderingHullOrder_iff.mp hPair
    have hSeed := hM.kpair (he 3) (he 2)
    have hnM := hM.naturals_subset hEmpty n hn
    have hp := godelOrderingState_mem_of_stepClosed hM hEmpty (he 2) (he 3) hNext n hn
    have hq := hM.localPi2 hp
    have hz : (0 : V) ∈ M := by simpa only [zero_def] using hEmpty
    have hFinite := (evalInSet_godelOrderingFiniteStateFormula hTrans hM hEmpty
      (he 2) (he 3) hp hnM hNext).mpr ⟨hn,rfl⟩
    simp only [localGodelOrderingHullComparisonFormula,evalInSet_exs_iff]
    refine ⟨⟨e 3,e 2⟩ₖ,hSeed,n,hnM,godelOrderingState (e 2) (e 3) n,hp,
      kpair.π₂ (godelOrderingState (e 2) (e 3) n),hq,0,hz,?_⟩
    have hEnv : ∀ i, (0 :> kpair.π₂ (godelOrderingState (e 2) (e 3) n) :>
        godelOrderingState (e 2) (e 3) n :> n :> ⟨e 3,e 2⟩ₖ :> e) i ∈ M :=
      Fin.cases hz (Fin.cases hq (Fin.cases hp (Fin.cases hnM (Fin.cases hSeed he))))
    exact (comparisonBody_local hTrans _ hEnv).mpr ⟨rfl,rfl,hFinite,rfl,hPair⟩

private theorem comparison_limit_empty {δ : V} (hδ : IsLimitOrdinal δ) :
    (∅ : V) ∈ constructibleHierarchy δ :=
  mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

theorem godelOrderingState_mem_constructibleHierarchy_limit {δ R S n : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) (hn : n ∈ (ω : V)) :
    godelOrderingState R S n ∈ constructibleHierarchy δ :=
  godelOrderingState_mem_of_stepClosed (constructibleHierarchy_limit_godelClosed hδ)
    (comparison_limit_empty hδ) hR hS
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) n hn

theorem evalInSet_godelOrderingFiniteStateFormula_constructibleHierarchy_limit {δ R S y n : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) (hy : y ∈ constructibleHierarchy δ)
    (hn : n ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![y,0,⟨S,R⟩ₖ,n] Empty.elim godelOrderingFiniteStateFormula ↔
      n ∈ (ω : V) ∧ y = godelOrderingState R S n :=
  evalInSet_godelOrderingFiniteStateFormula (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ) (comparison_limit_empty hδ) hR hS hy hn
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX)

/-- Pairwise local correctness holds in every native nonzero limit L
stage, including L_omega, without assuming that stage models ZF. -/
theorem evalInSet_localGodelOrderingHullComparisonFormula_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) (e : Fin 4 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localGodelOrderingHullComparisonFormula ↔
      ⟨e 0,e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) :=
  evalInSet_localGodelOrderingHullComparisonFormula (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ) (comparison_limit_empty hδ)
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he

end LO.FirstOrder.SetTheory
