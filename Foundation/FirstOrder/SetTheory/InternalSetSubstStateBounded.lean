module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstStateStepBounded
public import Foundation.FirstOrder.SetTheory.FiniteIterationCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Packed finite-state certificate, in the order
y,s,k,Y,m,b,f,t,u,r,a,h,K,U. Raw projections of the packed seed are
repacked exactly as in the existing guarded state relation. -/
def boundedInternalSetSubstStateWitness : Semisentence ℒₛₑₜ 14 :=
  boundedPi1Graph #3 #1 ⋏
    (boundedPi2Graph #7 #1 ⋏
      (boundedPi1Graph #4 #7 ⋏
        (boundedPi2Graph #8 #7 ⋏
          (boundedPi1Graph #5 #8 ⋏
            (boundedPi2Graph #6 #8 ⋏
              (boundedKPairGraph #9 #5 #6 ⋏
                (boundedKPairGraph #10 #4 #9 ⋏
                  (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness).subst
                    ![#0,#3,#10,#2,#11,#12,#13])))))))

theorem boundedInternalSetSubstStateWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStateWitness :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedPi1Graph_membershipBounded _ _)
            (.and (boundedPi2Graph_membershipBounded _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  ((boundedFiniteIterationWitness_membershipBounded
                    boundedInternalSetSubstStateStepWitness_membershipBounded).subst _))))))))

/-- Eleven unrestricted auxiliary sets followed by a literal bounded
matrix. The represented state relation retains its native-natural guard. -/
def internalSetSubstStateCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    boundedInternalSetSubstStateWitness.subst
      ![#11,#12,#13,#10,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin l → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

@[simp] theorem eval_boundedInternalSetSubstStateWitness_iff (e : Fin 14 → V) :
    V ⊧/e boundedInternalSetSubstStateWitness ↔
      e 3 = kpair.π₁ (e 1) ∧ e 7 = kpair.π₂ (e 1) ∧
        e 4 = kpair.π₁ (e 7) ∧ e 8 = kpair.π₂ (e 7) ∧
          e 5 = kpair.π₁ (e 8) ∧ e 6 = kpair.π₂ (e 8) ∧
            e 9 = ⟨e 5,e 6⟩ₖ ∧ e 10 = ⟨e 4,e 9⟩ₖ ∧
              V ⊧/![e 0,e 3,e 10,e 2,e 11,e 12,e 13]
                (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) := by
  simp [boundedInternalSetSubstStateWitness,eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff,eval_boundedKPairGraph_iff,Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem state_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstState Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstState)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

theorem boundedInternalSetSubstStateWitness_sound {y s k Y m b f t u r a h K U : V}
    (hAccept : V ⊧/![y,s,k,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness) :
    IsInternalSetSubstStateValue y s k := by
  have hSem : Y = kpair.π₁ s ∧ t = kpair.π₂ s ∧
      m = kpair.π₁ t ∧ u = kpair.π₂ t ∧ b = kpair.π₁ u ∧ f = kpair.π₂ u ∧
        r = ⟨b,f⟩ₖ ∧ a = ⟨m,r⟩ₖ ∧
          V ⊧/![y,Y,a,k,h,K,U]
            (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) :=
    (eval_boundedInternalSetSubstStateWitness_iff _).mp hAccept
  obtain ⟨hY,ht,hm,hu,hb,hf,hr,ha,hIter⟩ := hSem
  have hSound := boundedFiniteIterationWitness_sound boundedInternalSetSubstStateStepWitness
    internalSetSubstStateStep Y
    (fun _ _ _ _ hStep ↦ boundedInternalSetSubstStateStepWitness_sound hStep)
    (internalSetSubstState Y m b f) (state_definable Y m b f)
    (by simpa only [internalSetSubstState_zero,hr] using ha.symm)
    (fun i hi ↦ internalSetSubstState_succ Y m b f hi) hIter
  simpa only [IsInternalSetSubstStateValue,hY,ht,hm,hu,hb,hf] using hSound

private theorem exists_state_trace (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    ∃ h K U, V ⊧/![internalSetSubstState Y m b f k,Y,⟨m,⟨b,f⟩ₖ⟩ₖ,k,h,K,U]
      (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) := by
  have hSteps : ∀ i ∈ (ω : V), ∃ c,
      V ⊧/![internalSetSubstState Y m b f (succ i),Y,internalSetSubstState Y m b f i,c]
        boundedInternalSetSubstStateStepWitness := by
    intro i hi
    simpa only [internalSetSubstState_succ Y m b f hi] using
      exists_boundedInternalSetSubstStateStepWitness Y (internalSetSubstState Y m b f i)
  simpa only [internalSetSubstState_zero] using
    exists_boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness Y
      (internalSetSubstState Y m b f) (state_definable Y m b f) hSteps hk

theorem exists_boundedInternalSetSubstStateWitness {s k : V} (hk : k ∈ (ω : V)) :
    ∃ Y m b f t u r a h K U,
      V ⊧/![internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
        (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k,
        s,k,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness := by
  let Y := kpair.π₁ s
  let t := kpair.π₂ s
  let m := kpair.π₁ t
  let u := kpair.π₂ t
  let b := kpair.π₁ u
  let f := kpair.π₂ u
  obtain ⟨h,K,U,hIter⟩ := exists_state_trace Y m b f hk
  exact ⟨Y,m,b,f,t,u,⟨b,f⟩ₖ,⟨m,⟨b,f⟩ₖ⟩ₖ,h,K,U,
    (eval_boundedInternalSetSubstStateWitness_iff _).mpr
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hIter⟩⟩

private theorem exists_hf_state_trace {Y m b f : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) {k : V} (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetSubstState Y m b f k,Y,⟨m,⟨b,f⟩ₖ⟩ₖ,k,h,K,U]
          (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) := by
  have hValues : ∀ i ∈ (ω : V), internalSetSubstState Y m b f i ∈ cumulativeHierarchy (ω : V) :=
    fun _ hi ↦ internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hi
  have hSteps : ∀ i ∈ (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstState Y m b f (succ i),Y,internalSetSubstState Y m b f i,c]
        boundedInternalSetSubstStateStepWitness := by
    intro i hi
    simpa only [internalSetSubstState_succ Y m b f hi] using
      exists_hf_boundedInternalSetSubstStateStepWitness hY (hValues i hi)
  simpa only [internalSetSubstState_zero] using
    exists_hf_boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness Y
      (internalSetSubstState Y m b f) (state_definable Y m b f) hValues hSteps hk

theorem exists_hf_boundedInternalSetSubstStateWitness {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ Y ∈ cumulativeHierarchy (ω : V), ∃ m ∈ cumulativeHierarchy (ω : V),
      ∃ b ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ t ∈ cumulativeHierarchy (ω : V), ∃ u ∈ cumulativeHierarchy (ω : V),
          ∃ r ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
            ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
              ∃ U ∈ cumulativeHierarchy (ω : V),
                V ⊧/![internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
                  (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k,
                  s,k,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness := by
  have hY := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs
  have ht := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hm := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht
  have hu := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hu
  have hf := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hu
  have hr := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have ha := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hm hr
  obtain ⟨h,hh,K,hK,U,hU,hIter⟩ := exists_hf_state_trace hY hm hb hf hk
  exact ⟨_,hY,_,hm,_,hb,_,hf,_,ht,_,hu,_,hr,_,ha,h,hh,K,hK,U,hU,
    (eval_boundedInternalSetSubstStateWitness_iff _).mpr
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hIter⟩⟩

theorem isInternalSetSubstStateValue_iff_bounded_certificate (y s k : V) :
    IsInternalSetSubstStateValue y s k ↔
      ∃ Y m b f t u r a h K U, V ⊧/![y,s,k,Y,m,b,f,t,u,r,a,h,K,U]
        boundedInternalSetSubstStateWitness := by
  constructor
  · rintro ⟨hk,rfl⟩
    exact exists_boundedInternalSetSubstStateWitness hk
  · rintro ⟨Y,m,b,f,t,u,r,a,h,K,U,hAccept⟩
    exact boundedInternalSetSubstStateWitness_sound hAccept

theorem isInternalSetSubstStateValue_iff_hf_bounded_certificate {s : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (y k : V) :
    IsInternalSetSubstStateValue y s k ↔
      ∃ Y ∈ cumulativeHierarchy (ω : V), ∃ m ∈ cumulativeHierarchy (ω : V),
        ∃ b ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ t ∈ cumulativeHierarchy (ω : V), ∃ u ∈ cumulativeHierarchy (ω : V),
            ∃ r ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
              ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
                ∃ U ∈ cumulativeHierarchy (ω : V),
                  V ⊧/![y,s,k,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness := by
  constructor
  · rintro ⟨hk,rfl⟩
    exact exists_hf_boundedInternalSetSubstStateWitness hs hk
  · rintro ⟨Y,_hY,m,_hm,b,_hb,f,_hf,t,_ht,u,_hu,r,_hr,a,_ha,h,_hh,K,_hK,U,_hU,hAccept⟩
    exact boundedInternalSetSubstStateWitness_sound hAccept

theorem eval_isInternalSetSubstStateValue_dfn_iff_bounded_certificate {y s k : V} :
    V ⊧/![y,s,k] IsInternalSetSubstStateValue.dfn ↔
      ∃ Y m b f t u r a h K U, V ⊧/![y,s,k,Y,m,b,f,t,u,r,a,h,K,U]
        boundedInternalSetSubstStateWitness := by
  simpa using isInternalSetSubstStateValue_iff_bounded_certificate y s k

@[simp] theorem eval_internalSetSubstStateCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetSubstStateCertificateGraph ↔ IsInternalSetSubstStateValue (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetSubstStateCertificateGraph ↔
      ∃ Y m b f t u r a h K U, V ⊧/![e 0,e 1,e 2,Y,m,b,f,t,u,r,a,h,K,U]
        boundedInternalSetSubstStateWitness := by
    simp [internalSetSubstStateCertificateGraph]
  rw [hEval]
  exact (isInternalSetSubstStateValue_iff_bounded_certificate _ _ _).symm

instance internalSetSubstStateCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstStateValue via internalSetSubstStateCertificateGraph :=
  ⟨eval_internalSetSubstStateCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory
