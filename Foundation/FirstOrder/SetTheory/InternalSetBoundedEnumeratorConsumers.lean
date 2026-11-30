module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedBodyProduction
public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorGraphCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetPairEnumerationCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/- These consumers reuse the existing literal matrices. Only their completeness
   contract is weakened to the actual bounded source calls. Syntax production,
   output grammar, and ambient semantic correctness remain separate. -/
attribute [local irreducible] boundedInternalSetEnumeratorBallWitness
  boundedInternalSetEnumeratorMemWitness boundedInternalSetEnumeratorGraphWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

private theorem consumer_names_hf {X : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) : X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem consumer_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

theorem boundedInternalSetEnumeratorBallWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ)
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


theorem boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] (boundedInternalSetEnumeratorBallWitness φ)) :
    y = internalSetEnumeratorBall E X n t p := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,_hq,r,_hr,hInner,hCall,hOuter⟩ := hData
  have hq := (boundedInternalSetNegContainerWitness_sound hInner).2
  have hr := hP.sound hCall
  have hy := (boundedInternalSetNegContainerWitness_sound hOuter).2
  simpa only [internalSetEnumeratorBall,hq,hr] using hy


theorem internalSetEnumeratorBall_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorBall E X n t p,X,n,t,p,C]
          (boundedInternalSetEnumeratorBallWitness φ) := by
  let q := internalSetNeg p
  let r := E X n t q
  have hpHF := hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (consumer_names_hf hX)
  have hq : q ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hpHF
  obtain ⟨hr,CE,hCE,hCall⟩ := hP.complete hX ht htHF hp.neg
  have hy : internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
    internalSetNeg_mem_cumulativeHierarchy_omega hr
  obtain ⟨CI,hCI,hInner⟩ := exists_hf_boundedInternalSetNegContainerWitness hpHF
  obtain ⟨CO,hCO,hOuter⟩ := exists_hf_boundedInternalSetNegContainerWitness hr
  let values : Fin 2 → V := ![q,r]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq,hr,fun i ↦ Fin.elim0 i⟩
  let supports : Fin 3 → V := ![CI,CE,CO]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCI,hCE,hCO,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hC,hMem,hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hy,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ
    ![internalSetEnumeratorBall E X n t p,X,n,t,p,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q,hMem 0,r,hMem 1,boundedInternalSetNegContainerWitness_mono_support (hSub 0) hInner,
    hP.mono (hSub 1) hCall,boundedInternalSetNegContainerWitness_mono_support (hSub 2) hOuter⟩


theorem internalSetEnumeratorBall_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorBall_complete_of_boundedSource hP hX ht htHF hp).1


theorem exists_hf_boundedInternalSetEnumeratorBallWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorBall E X n t p,X,n,t,p,C]
        (boundedInternalSetEnumeratorBallWitness φ) :=
  (internalSetEnumeratorBall_complete_of_boundedSource hP hX ht htHF hp).2


theorem internalSetEnumeratorBall_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalSetEnumeratorBall E X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] (boundedInternalSetEnumeratorBallWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorBallWitness_of_boundedSource hP hX ht htHF hp
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource hP h


theorem internalSetEnumeratorBall_boundedSourceProduction (hP : IsInternalSetBoundedSourceProduction k E φ) :
    IsInternalSetBoundedSourceProduction k (internalSetEnumeratorBall E)
      (boundedInternalSetEnumeratorBallWitness φ) := by
  refine ⟨boundedInternalSetEnumeratorBallWitness_membershipBounded hP.bounded,
    fun h ↦ boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource hP h,
    fun hCD h ↦ boundedInternalSetEnumeratorBallWitness_mono_support_of_boundedSource hP hCD h,?_⟩
  intro X n t p hX ht htHF hp
  exact internalSetEnumeratorBall_complete_of_boundedSource hP hX ht htHF hp


theorem boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C D : V}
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


theorem boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorMemWitness φ)) :
    y = internalSetEnumeratorMem E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i,_hi,b,_hb,w,_hw,p,_hp,rfl,rfl,hShift,rfl,hCall⟩ := hData
  have hw := boundedInternalSetTermShiftContainerWitness_sound hShift
  simpa only [internalSetEnumeratorMem,hw] using hP.sound hCall


theorem internalSetEnumeratorMem_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorMem E X n z t,X,n,z,t,C]
          (boundedInternalSetEnumeratorMemWitness φ) := by
  let b := internalSetBvar (0 : V)
  let w := internalSetTermShift z
  let p := internalSetRel (0 : V) w b
  have hBody : IsInternalBoundedFormula X (succ n) p :=
    .rel (by simp) hz.shift (consumer_bound_zero hz.1)
  obtain ⟨hy,CE,hCE,hCall⟩ := hP.complete hX ht htHF hBody
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes (consumer_names_hf hX)
  have hw : w ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega hzHF
  have hp : p ∈ cumulativeHierarchy (ω : V) := internalSetRel_mem_cumulativeHierarchy_omega h0 hw hb
  obtain ⟨CS,hCS,hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  let values : Fin 4 → V := ![0,b,w,p]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0,hb,hw,hp,fun i ↦ Fin.elim0 i⟩
  let supports : Fin 2 → V := ![CS,CE]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS,hCE,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hC,hMem,hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hy,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ
    ![internalSetEnumeratorMem E X n z t,X,n,z,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨0,hMem 0,b,hMem 1,w,hMem 2,p,hMem 3,rfl,rfl,
    boundedInternalSetTermShiftContainerWitness_mono_support (hSub 0) hShift,rfl,hP.mono (hSub 1) hCall⟩


theorem internalSetEnumeratorMem_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorMem_complete_of_boundedSource hP hX hz ht htHF).1


theorem exists_hf_boundedInternalSetEnumeratorMemWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorMem E X n z t,X,n,z,t,C]
        (boundedInternalSetEnumeratorMemWitness φ) :=
  (internalSetEnumeratorMem_complete_of_boundedSource hP hX hz ht htHF).2


theorem internalSetEnumeratorMem_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetEnumeratorMem E X n z t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorMemWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorMemWitness_of_boundedSource hP hX hz ht htHF
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource hP h


theorem boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    y = internalSetEnumeratorGraph E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,_hN,z0,_hz0,b,_hb,s,_hs,q,_hq,A,_hA,sz,_hsz,o,_ho,r,_hr,v,_hv,w,_hw,
      rfl,rfl,rfl,hS,hM,hA,hZS,rfl,rfl,hV,hW,hy⟩ := hData
  have hs := boundedInternalSetShiftMapContainerWitness_sound hS
  have hq := boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource hP hM
  have hA := boundedInternalSetMembershipBallWitness_sound hA
  have hsz := boundedInternalSetTermShiftContainerWitness_sound hZS
  have hv := hP.sound hV
  have hw := (boundedInternalSetNegContainerWitness_sound hW).2
  simpa only [internalSetEnumeratorGraph,hs,hq,hA,hsz,hv,hw] using hy


theorem boundedInternalSetEnumeratorGraphWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    V ⊧/![y,X,n,z,t,D] (boundedInternalSetEnumeratorGraphWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,hN,z0,hz0,b,hb,s,hs,q,hq,A,hA,sz,hsz,o,ho,r,hr,v,hv,w,hw,
      hNEq,h0,hbEq,hS,hM,hAeq,hZS,h1,hrEq,hV,hW,hy⟩ := hData
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _ ![y,X,n,z,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hCD _ hN,z0,hCD _ hz0,b,hCD _ hb,s,hCD _ hs,q,hCD _ hq,A,hCD _ hA,
    sz,hCD _ hsz,o,hCD _ ho,r,hCD _ hr,v,hCD _ hv,w,hCD _ hw,hNEq,h0,hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hS,
    boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource hP hCD hM,
    boundedInternalSetMembershipBallWitness_mono_support hCD hAeq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hZS,h1,hrEq,hP.mono hCD hV,
    boundedInternalSetNegContainerWitness_mono_support hCD hW,hy⟩


theorem internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]
          (boundedInternalSetEnumeratorGraphWitness φ) := by
  let N := succ n
  let b := internalSetBvar (0 : V)
  let s := internalSetShiftMap X n t
  let q := internalSetEnumeratorMem E X N b s
  let A := internalSetMembershipBall z q
  let sz := internalSetTermShift z
  let r := internalSetNRel (1 : V) b sz
  let v := E X n t r
  let w := internalSetNeg v
  have hNames := consumer_names_hf hX
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hz.1
  have hNω : N ∈ (ω : V) := ω_succ_closed hz.1
  have hN : N ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega hNω
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have hbTerm : IsInternalSetTerm X N b := consumer_bound_zero hz.1
  have hb : b ∈ cumulativeHierarchy (ω : V) := hbTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hszTerm : IsInternalSetTerm X N sz := hz.shift
  have hsz : sz ∈ cumulativeHierarchy (ω : V) := hszTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hsTyped : s ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hq,CM,hCM,hM⟩ := internalSetEnumeratorMem_complete_of_boundedSource hP hX hbTerm hsTyped hs
  have hA : A ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBall_mem_cumulativeHierarchy_omega hzHF hq
  have hrTerm : IsInternalBoundedFormula X N r :=
    .nrel (by simp) hbTerm hszTerm
  have hr : r ∈ cumulativeHierarchy (ω : V) := hrTerm.formula.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨hv,CE,hCE,hE⟩ := hP.complete hX ht htHF hrTerm
  have hw : w ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hv
  have hOutput : internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hA hw
  obtain ⟨CS,hCS,hS⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨CA,hCA,hBall⟩ := exists_hf_boundedInternalSetMembershipBallWitness hzHF hq
  obtain ⟨CZ,hCZ,hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  obtain ⟨CW,hCW,hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hv
  let supports : Fin 6 → V := ![CS,CM,CA,CZ,CE,CW]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS,hCM,hCA,hCZ,hCE,hCW,fun i ↦ Fin.elim0 i⟩
  let values : Fin 11 → V := ![N,0,b,s,q,A,sz,1,r,v,w]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN,h0,hb,hs,hq,hA,hsz,h1,hr,hv,hw,fun i ↦ Fin.elim0 i⟩
  obtain ⟨C,hC,hMem,hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hOutput,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _
    ![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hMem 0,0,hMem 1,b,hMem 2,s,hMem 3,q,hMem 4,A,hMem 5,
    sz,hMem 6,1,hMem 7,r,hMem 8,v,hMem 9,w,hMem 10,rfl,rfl,rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hS,
    boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource hP (hSub 1) hM,
    boundedInternalSetMembershipBallWitness_mono_support (hSub 2) hBall,
    boundedInternalSetTermShiftContainerWitness_mono_support (hSub 3) hShift,rfl,rfl,
    hP.mono (hSub 4) hE,boundedInternalSetNegContainerWitness_mono_support (hSub 5) hNeg,rfl⟩


theorem internalSetEnumeratorGraph_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]
          (boundedInternalSetEnumeratorGraphWitness φ) :=
  internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource hP hX hz ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)


theorem internalSetEnumeratorGraph_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorGraph_complete_of_boundedSource hP hk hX hz ht).1


theorem exists_hf_boundedInternalSetEnumeratorGraphWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]
        (boundedInternalSetEnumeratorGraphWitness φ) :=
  (internalSetEnumeratorGraph_complete_of_boundedSource hP hk hX hz ht).2


theorem internalSetEnumeratorGraph_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorGraph E X n z t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorGraphWitness_of_boundedSource hP hk hX hz ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP h


theorem boundedInternalSetEnumeratorGraphWitness_output_bounded_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP h]
  exact hE.graph_bounded hz ht


theorem eval_internalSetEnumeratorGraph_of_production_certificate_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C M ε v : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v y ↔
      internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t) := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP h]
  exact hE.graph_eval hz ht hM hC hε hv

end LO.FirstOrder.SetTheory
