module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundLiftBounded
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Flat composition in the order y,Y,s,m,tail,b,f,n,g,v,maps,
Db,Tb,hb,zb,ab,Nb,Ub,Df,Tf,Uf. Every call is a literal bounded matrix. -/
def boundedInternalSetSubstStateStepCore : Semisentence ℒₛₑₜ 21 :=
  boundedPi1Graph #3 #2 ⋏
    boundedPi2Graph #4 #2 ⋏
    boundedPi1Graph #5 #4 ⋏
    boundedPi2Graph #6 #4 ⋏
    boundedInsertGraph #7 #3 #3 ⋏
    boundedInternalSetBoundLiftWitness.subst ![#8,#1,#3,#5,#11,#12,#7,#13,#14,#15,#16,#17] ⋏
    boundedInternalSetShiftMapWitness.subst ![#9,#1,#3,#6,#18,#19,#7,#20] ⋏
    boundedKPairGraph #10 #8 #9 ⋏
    boundedKPairGraph #0 #7 #10

theorem boundedInternalSetSubstStateStepCore_membershipBounded : IsMembershipBounded boundedInternalSetSubstStateStepCore :=
  (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedInsertGraph_membershipBounded _ _ _) (.and (boundedInternalSetBoundLiftWitness_membershipBounded.subst _) (.and (boundedInternalSetShiftMapWitness_membershipBounded.subst _) (.and (boundedKPairGraph_membershipBounded _ _ _) (boundedKPairGraph_membershipBounded _ _ _)))))))))

/-- A bounded composition certificate for the unchanged total state step.
Arguments are y,Y,s,C. The common container C bounds all eighteen local
auxiliaries; C is not required to be HF, transitive, or a tuple. -/
def boundedInternalSetSubstStateStepWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16 (membershipBex #17 (membershipBex #18 (membershipBex #19 (membershipBex #20 (boundedInternalSetSubstStateStepCore.subst ![#18,#19,#20,#17,#16,#15,#14,#13,#12,#11,#10,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0]))))))))))))))))))

theorem boundedInternalSetSubstStateStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStateStepWitness :=
  (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.bex #17 (.bex #18 (.bex #19 (.bex #20 (boundedInternalSetSubstStateStepCore_membershipBounded.subst _)))))))))))))))))))

/-- Only the matrix is membership-bounded, not the leading existential. -/
def internalSetSubstStateStepCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ boundedInternalSetSubstStateStepWitness.subst ![#1,#2,#3,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons {ξ : Type*} {n k : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] := by
  funext i
  exact Fin.elim0 i

private theorem eval_core (e : Fin 21 → V) :
    V ⊧/e boundedInternalSetSubstStateStepCore ↔
      e 3 = kpair.π₁ (e 2) ∧ e 4 = kpair.π₂ (e 2) ∧
        e 5 = kpair.π₁ (e 4) ∧ e 6 = kpair.π₂ (e 4) ∧ e 7 = succ (e 3) ∧
          (V ⊧/![e 8,e 1,e 3,e 5,e 11,e 12,e 7,e 13,e 14,e 15,e 16,e 17]
            boundedInternalSetBoundLiftWitness) ∧
          (V ⊧/![e 9,e 1,e 3,e 6,e 18,e 19,e 7,e 20]
            boundedInternalSetShiftMapWitness) ∧
          e 10 = ⟨e 8,e 9⟩ₖ ∧ e 0 = ⟨e 7,e 10⟩ₖ := by
  simp [boundedInternalSetSubstStateStepCore,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_boundedInsertGraph_iff,eval_boundedKPairGraph_iff,SetTheory.succ]

private theorem eval_core_values (y Y s m tail b f n g v maps Db Tb hb zb ab Nb Ub Df Tf Uf : V) :
    V ⊧/![y,Y,s,m,tail,b,f,n,g,v,maps,Db,Tb,hb,zb,ab,Nb,Ub,Df,Tf,Uf] boundedInternalSetSubstStateStepCore ↔
      m = kpair.π₁ s ∧ tail = kpair.π₂ s ∧ b = kpair.π₁ tail ∧ f = kpair.π₂ tail ∧
        n = succ m ∧
        (V ⊧/![g,Y,m,b,Db,Tb,n,hb,zb,ab,Nb,Ub] boundedInternalSetBoundLiftWitness) ∧
        (V ⊧/![v,Y,m,f,Df,Tf,n,Uf] boundedInternalSetShiftMapWitness) ∧
        maps = ⟨g,v⟩ₖ ∧ y = ⟨n,maps⟩ₖ := by
  simpa using eval_core ![y,Y,s,m,tail,b,f,n,g,v,maps,Db,Tb,hb,zb,ab,Nb,Ub,Df,Tf,Uf]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_witness (y Y s C : V) :
    V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness ↔
      ∃ m ∈ C, ∃ tail ∈ C, ∃ b ∈ C, ∃ f ∈ C, ∃ n ∈ C, ∃ g ∈ C, ∃ v ∈ C, ∃ maps ∈ C, ∃ Db ∈ C, ∃ Tb ∈ C, ∃ hb ∈ C, ∃ zb ∈ C, ∃ ab ∈ C, ∃ Nb ∈ C, ∃ Ub ∈ C, ∃ Df ∈ C, ∃ Tf ∈ C, ∃ Uf ∈ C,
        V ⊧/![y,Y,s,m,tail,b,f,n,g,v,maps,Db,Tb,hb,zb,ab,Nb,Ub,Df,Tf,Uf] boundedInternalSetSubstStateStepCore := by
  simp [boundedInternalSetSubstStateStepWitness,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem witness_of_core {y Y s C : V} (a : Fin 18 → V)
    (hC : ∀ i, a i ∈ C)
    (hCore : V ⊧/![y,Y,s,a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15,a 16,a 17] boundedInternalSetSubstStateStepCore) :
    V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness :=
  (eval_witness y Y s C).mpr
    ⟨a 0,hC 0,a 1,hC 1,a 2,hC 2,a 3,hC 3,a 4,hC 4,a 5,hC 5,a 6,hC 6,a 7,hC 7,a 8,hC 8,a 9,hC 9,a 10,hC 10,a 11,hC 11,a 12,hC 12,a 13,hC 13,a 14,hC 14,a 15,hC 15,a 16,hC 16,a 17,hC 17,hCore⟩

theorem boundedInternalSetSubstStateStepWitness_sound {y Y s C : V}
    (h : V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness) :
    y = internalSetSubstStateStep Y s := by
  obtain ⟨m,_hm,tail,_htail,b,_hb,f,_hf,n,_hn,g,_hg,v,_hv,maps,_hmaps,Db,_hDb,Tb,_hTb,hb,_hhb,zb,_hzb,ab,_hab,Nb,_hNb,Ub,_hUb,Df,_hDf,Tf,_hTf,Uf,_hUf,hCore⟩ := (eval_witness y Y s C).mp h
  obtain ⟨hm,ht,hb,hf,hn,hBL,hSM,hmaps,hy⟩ :=
    (eval_core_values y Y s m tail b f n g v maps Db Tb hb zb ab Nb Ub Df Tf Uf).mp hCore
  have hg := boundedInternalSetBoundLiftWitness_sound hBL
  have hv := boundedInternalSetShiftMapWitness_sound hSM
  simpa only [hm,ht,hb,hf,hn,hg,hv,hmaps,internalSetSubstStateStep] using hy

variable [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem exists_container_of_core {y Y s : V} (a : Fin 18 → V)
    (hCore : V ⊧/![y,Y,s,a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15,a 16,a 17] boundedInternalSetSubstStateStepCore) :
    ∃ C, V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness := by
  let C := quoteInternalFiniteSet a Finset.univ
  exact ⟨C,witness_of_core a
    (fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩) hCore⟩

private theorem exists_hf_container_of_core {y Y s : V} (a : Fin 18 → V)
    (hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V))
    (hCore : V ⊧/![y,Y,s,a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15,a 16,a 17] boundedInternalSetSubstStateStepCore) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness := by
  let C := quoteInternalFiniteSet a Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  exact ⟨C,hC,witness_of_core a
    (fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩) hCore⟩

theorem exists_boundedInternalSetSubstStateStepWitness (Y s : V) :
    ∃ C, V ⊧/![internalSetSubstStateStep Y s,Y,s,C]
      boundedInternalSetSubstStateStepWitness := by
  let m := kpair.π₁ s
  let tail := kpair.π₂ s
  let b := kpair.π₁ tail
  let f := kpair.π₂ tail
  let g := internalSetBoundLift Y m b
  let v := internalSetShiftMap Y m f
  obtain ⟨Db,Tb,nb,hb,zb,ab,Nb,Ub,hBL⟩ := exists_boundedInternalSetBoundLiftWitness Y m b
  obtain ⟨Df,Tf,nf,Uf,hSM⟩ := exists_boundedInternalSetShiftMapWitness Y m f
  have hnB : nb = succ m := by
    simpa using ((eval_boundedInternalSetBoundLiftWitness_iff _).mp hBL).2.1
  have hnF : nf = succ m := by
    simpa using ((eval_boundedInternalSetShiftMapWitness_iff _).mp hSM).2.1
  subst nb nf
  let a : Fin 18 → V := ![m,tail,b,f,succ m,g,v,⟨g,v⟩ₖ,Db,Tb,hb,zb,ab,Nb,Ub,Df,Tf,Uf]
  apply exists_container_of_core a
  apply (eval_core_values (internalSetSubstStateStep Y s) Y s m tail b f (succ m) g v
    ⟨g,v⟩ₖ Db Tb hb zb ab Nb Ub Df Tf Uf).mpr
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  · exact hBL
  · exact hSM

theorem exists_hf_boundedInternalSetSubstStateStepWitness {Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstStateStep Y s,Y,s,C]
        boundedInternalSetSubstStateStepWitness := by
  let m := kpair.π₁ s
  let tail := kpair.π₂ s
  let b := kpair.π₁ tail
  let f := kpair.π₂ tail
  let g := internalSetBoundLift Y m b
  let v := internalSetShiftMap Y m f
  have hm := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs
  have ht := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht
  have hf := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  obtain ⟨Db,hDb,Tb,hTb,nb,_hnb,hb',hhb,zb,hzb,ab,hab,Nb,hNb,Ub,hUb,hBL⟩ :=
    exists_hf_boundedInternalSetBoundLiftWitness hY hm hb
  obtain ⟨Df,hDf,Tf,hTf,nf,_hnf,Uf,hUf,hSM⟩ :=
    exists_hf_boundedInternalSetShiftMapWitness hY hm hf
  have hnB : nb = succ m := by
    simpa using ((eval_boundedInternalSetBoundLiftWitness_iff _).mp hBL).2.1
  have hnF : nf = succ m := by
    simpa using ((eval_boundedInternalSetShiftMapWitness_iff _).mp hSM).2.1
  subst nb nf
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm
  have hg := internalSetBoundLift_mem_cumulativeHierarchy_omega hY hm hb
  have hv := internalSetShiftMap_mem_cumulativeHierarchy_omega hY hm hf
  have hp := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hg hv
  let a : Fin 18 → V := ![m,tail,b,f,succ m,g,v,⟨g,v⟩ₖ,Db,Tb,hb',zb,ab,Nb,Ub,Df,Tf,Uf]
  apply exists_hf_container_of_core a
  · simpa [a,Fin.forall_fin_succ] using
      (show a 0 ∈ cumulativeHierarchy (ω : V) ∧ a 1 ∈ cumulativeHierarchy (ω : V) ∧ a 2 ∈ cumulativeHierarchy (ω : V) ∧ a 3 ∈ cumulativeHierarchy (ω : V) ∧ a 4 ∈ cumulativeHierarchy (ω : V) ∧ a 5 ∈ cumulativeHierarchy (ω : V) ∧ a 6 ∈ cumulativeHierarchy (ω : V) ∧ a 7 ∈ cumulativeHierarchy (ω : V) ∧ a 8 ∈ cumulativeHierarchy (ω : V) ∧ a 9 ∈ cumulativeHierarchy (ω : V) ∧ a 10 ∈ cumulativeHierarchy (ω : V) ∧ a 11 ∈ cumulativeHierarchy (ω : V) ∧ a 12 ∈ cumulativeHierarchy (ω : V) ∧ a 13 ∈ cumulativeHierarchy (ω : V) ∧ a 14 ∈ cumulativeHierarchy (ω : V) ∧ a 15 ∈ cumulativeHierarchy (ω : V) ∧ a 16 ∈ cumulativeHierarchy (ω : V) ∧ a 17 ∈ cumulativeHierarchy (ω : V) ∧ True from
        ⟨hm,ht,hb,hf,hn,hg,hv,hp,hDb,hTb,hhb,hzb,hab,hNb,hUb,hDf,hTf,hUf,True.intro⟩)
  · apply (eval_core_values (internalSetSubstStateStep Y s) Y s m tail b f (succ m) g v
      ⟨g,v⟩ₖ Db Tb hb' zb ab Nb Ub Df Tf Uf).mpr
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
    · exact hBL
    · exact hSM

theorem internalSetSubstStateStep_eq_iff_bounded_certificate (Y s y : V) :
    y = internalSetSubstStateStep Y s ↔
      ∃ C, V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetSubstStateStepWitness Y s
  · rintro ⟨C,h⟩
    exact boundedInternalSetSubstStateStepWitness_sound h

theorem internalSetSubstStateStep_eq_iff_hf_bounded_certificate {Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetSubstStateStep Y s ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetSubstStateStepWitness hY hs
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalSetSubstStateStepWitness_sound h

theorem eval_internalSetSubstStateStep_dfn_iff_bounded_certificate {y Y s : V} :
    V ⊧/![y,Y,s] internalSetSubstStateStep.dfn ↔
      ∃ C, V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness := by
  simpa using internalSetSubstStateStep_eq_iff_bounded_certificate Y s y

theorem eval_internalSetSubstStateStep_dfn_iff_hf_bounded_certificate {y Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,Y,s] internalSetSubstStateStep.dfn ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,Y,s,C] boundedInternalSetSubstStateStepWitness := by
  simpa using internalSetSubstStateStep_eq_iff_hf_bounded_certificate hY hs y

@[simp] theorem eval_internalSetSubstStateStepCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetSubstStateStepCertificateGraph ↔
      e 0 = internalSetSubstStateStep (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetSubstStateStepCertificateGraph ↔
      ∃ C, V ⊧/![e 0,e 1,e 2,C] boundedInternalSetSubstStateStepWitness := by
    simp [internalSetSubstStateStepCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact (internalSetSubstStateStep_eq_iff_bounded_certificate _ _ _).symm

instance internalSetSubstStateStepCertificateGraph.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstStateStep via internalSetSubstStateStepCertificateGraph :=
  ⟨eval_internalSetSubstStateStepCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory
