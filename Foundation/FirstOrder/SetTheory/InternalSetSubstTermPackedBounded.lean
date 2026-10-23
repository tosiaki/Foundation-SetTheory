module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstStateBounded
public import Foundation.FirstOrder.SetTheory.InternalSetTermValueBounded
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Simultaneous guarded bound/free-map selector. Arguments are b,f,s,k,C.
The common container bounds the state, its tail, and all eleven state
auxiliaries. No transitivity, grammar or HF property of C is assumed. -/
def boundedInternalSetSubstMapsWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16 (boundedInternalSetSubstStateWitness.subst ![#12,#15,#16,#10,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0] ⋏
      (boundedPi2Graph #11 #12 ⋏ (boundedPi1Graph #13 #11 ⋏ boundedPi2Graph #14 #11)))))))))))))))

theorem boundedInternalSetSubstMapsWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstMapsWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.and (boundedInternalSetSubstStateWitness_membershipBounded.subst _) (.and (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _) (boundedPi2Graph_membershipBounded _ _))))))))))))))))

/-- Guarded simultaneous selector graph. Only its matrix is bounded. -/
def internalSetSubstMapsCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ boundedInternalSetSubstMapsWitness.subst ![#1,#2,#3,#4,#0]

/-- A common-container bounded certificate for the unchanged packed term
substitution, in the order y,s,k,t,C. The raw term need not be valid. -/
def boundedInternalSetSubstTermPackedWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetSubstMapsWitness.subst ![#3,#2,#5,#6,#8] ⋏
      boundedInternalSetTermSubstWitness.subst ![#4,#3,#2,#7,#1,#0]))))

theorem boundedInternalSetSubstTermPackedWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstTermPackedWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedInternalSetSubstMapsWitness_membershipBounded.subst _)
      (boundedInternalSetTermSubstWitness_membershipBounded.subst _)))))

/-- One unrestricted container followed by a literal bounded matrix.
This graph retains the native-natural guard of the old relation. -/
def internalSetSubstTermPackedCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ boundedInternalSetSubstTermPackedWitness.subst ![#1,#2,#3,#4,#0]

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

private theorem eval_mapsWitness (B F s k C : V) :
    V ⊧/![B,F,s,k,C] boundedInternalSetSubstMapsWitness ↔
      ∃ v ∈ C, ∃ q ∈ C, ∃ Y ∈ C, ∃ m ∈ C, ∃ b ∈ C, ∃ f ∈ C,
        ∃ t ∈ C, ∃ u ∈ C, ∃ r ∈ C, ∃ a ∈ C, ∃ h ∈ C, ∃ K ∈ C, ∃ U ∈ C,
          (V ⊧/![v,s,k,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness) ∧
            q = kpair.π₂ v ∧ B = kpair.π₁ q ∧ F = kpair.π₂ q := by
  simp [boundedInternalSetSubstMapsWitness,eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff,Matrix.constant_eq_singleton]

theorem boundedInternalSetSubstMapsWitness_mono {B F s k C D : V}
    (hCD : C ⊆ D) (hAccept : V ⊧/![B,F,s,k,C] boundedInternalSetSubstMapsWitness) :
    V ⊧/![B,F,s,k,D] boundedInternalSetSubstMapsWitness := by
  obtain ⟨v,hv,q,hq,Y,hY,m,hm,b,hb,f,hf,t,ht,u,hu,r,hr,a,ha,h,hh,K,hK,U,hU,hBody⟩ :=
    (eval_mapsWitness B F s k C).mp hAccept
  exact (eval_mapsWitness B F s k D).mpr
    ⟨v,hCD _ hv,q,hCD _ hq,Y,hCD _ hY,m,hCD _ hm,b,hCD _ hb,f,hCD _ hf,
      t,hCD _ ht,u,hCD _ hu,r,hCD _ hr,a,hCD _ ha,h,hCD _ hh,K,hCD _ hK,U,hCD _ hU,hBody⟩

theorem eval_boundedInternalSetSubstTermPackedWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstTermPackedWitness ↔
      ∃ B ∈ e 4, ∃ F ∈ e 4, ∃ a ∈ e 4, ∃ c ∈ e 4,
        (V ⊧/![B,F,e 1,e 2,e 4] boundedInternalSetSubstMapsWitness) ∧
          V ⊧/![e 0,B,F,e 3,a,c] boundedInternalSetTermSubstWitness := by
  simp [boundedInternalSetSubstTermPackedWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetSubstTermPackedWitness_mono {y s k t C D : V}
    (hCD : C ⊆ D) (hAccept : V ⊧/![y,s,k,t,C] boundedInternalSetSubstTermPackedWitness) :
    V ⊧/![y,s,k,t,D] boundedInternalSetSubstTermPackedWitness := by
  obtain ⟨B,hB,F,hF,a,ha,c,hc,hMaps,hTerm⟩ :=
    (eval_boundedInternalSetSubstTermPackedWitness_iff _).mp hAccept
  exact (eval_boundedInternalSetSubstTermPackedWitness_iff _).mpr
    ⟨B,hCD _ hB,F,hCD _ hF,a,hCD _ ha,c,hCD _ hc,
      boundedInternalSetSubstMapsWitness_mono hCD hMaps,hTerm⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetSubstMapsWitness_sound {B F s k C : V}
    (hAccept : V ⊧/![B,F,s,k,C] boundedInternalSetSubstMapsWitness) :
    k ∈ (ω : V) ∧ B = internalSetSubstBoundPackedAt s k ∧ F = internalSetSubstFreePackedAt s k := by
  obtain ⟨v,_hv,q,_hq,Y,_hY,m,_hm,b,_hb,f,_hf,t,_ht,u,_hu,r,_hr,a,_ha,h,_hh,K,_hK,U,_hU,
    hState,hq,hB,hF⟩ := (eval_mapsWitness B F s k C).mp hAccept
  have hValue := boundedInternalSetSubstStateWitness_sound hState
  refine ⟨hValue.1,?_,?_⟩
  · simpa only [hq,hValue.2,internalSetSubstBoundPackedAt,internalSetSubstBoundAt] using hB
  · simpa only [hq,hValue.2,internalSetSubstFreePackedAt,internalSetSubstFreeAt] using hF

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem mapsWitness_of_state {B F s k v q Y m b f t u r a h K U C : V}
    (values : Fin 13 → V)
    (hValues : values = ![v,q,Y,m,b,f,t,u,r,a,h,K,U])
    (hMem : ∀ i, values i ∈ C)
    (hState : V ⊧/![v,s,k,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness)
    (hq : q = kpair.π₂ v) (hB : B = kpair.π₁ q) (hF : F = kpair.π₂ q) :
    V ⊧/![B,F,s,k,C] boundedInternalSetSubstMapsWitness := by
  subst values
  exact (eval_mapsWitness B F s k C).mpr
    ⟨v,hMem 0,q,hMem 1,Y,hMem 2,m,hMem 3,b,hMem 4,f,hMem 5,t,hMem 6,u,hMem 7,
      r,hMem 8,a,hMem 9,h,hMem 10,K,hMem 11,U,hMem 12,hState,hq,hB,hF⟩

theorem exists_boundedInternalSetSubstMapsWitness {s k : V} (hk : k ∈ (ω : V)) :
    ∃ C, V ⊧/![internalSetSubstBoundPackedAt s k,internalSetSubstFreePackedAt s k,s,k,C]
      boundedInternalSetSubstMapsWitness := by
  obtain ⟨Y,m,b,f,t,u,r,a,h,K,U,hState⟩ := exists_boundedInternalSetSubstStateWitness (s := s) hk
  let v := internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k
  let values : Fin 13 → V := ![v,kpair.π₂ v,Y,m,b,f,t,u,r,a,h,K,U]
  let C := quoteInternalFiniteSet values Finset.univ
  refine ⟨C,mapsWitness_of_state values rfl ?_ hState rfl rfl rfl⟩
  intro i
  exact mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem exists_hf_boundedInternalSetSubstMapsWitness {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstBoundPackedAt s k,internalSetSubstFreePackedAt s k,s,k,C]
        boundedInternalSetSubstMapsWitness := by
  obtain ⟨Y,hY,m,hm,b,hb,f,hf,t,ht,u,hu,r,hr,a,ha,h,hh,K,hK,U,hU,hState⟩ :=
    exists_hf_boundedInternalSetSubstStateWitness hs hk
  let v := internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k
  have htSeed := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have huSeed := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy htSeed
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    internalSetSubstState_mem_cumulativeHierarchy_omega
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs)
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy htSeed)
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy huSeed)
      (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy huSeed) hk
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  let values : Fin 13 → V := ![v,kpair.π₂ v,Y,m,b,f,t,u,r,a,h,K,U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [values,Fin.forall_fin_succ]
    exact ⟨hv,hq,hY,hm,hb,hf,ht,hu,hr,ha,hh,hK,hU,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  refine ⟨C,hC,mapsWitness_of_state values rfl ?_ hState rfl rfl rfl⟩
  intro i
  exact mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem internalSetSubstMaps_eq_iff_bounded_certificate (B F s k : V) :
    (k ∈ (ω : V) ∧ B = internalSetSubstBoundPackedAt s k ∧ F = internalSetSubstFreePackedAt s k) ↔
      ∃ C, V ⊧/![B,F,s,k,C] boundedInternalSetSubstMapsWitness := by
  constructor
  · rintro ⟨hk,rfl,rfl⟩
    exact exists_boundedInternalSetSubstMapsWitness hk
  · rintro ⟨C,hAccept⟩
    exact boundedInternalSetSubstMapsWitness_sound hAccept

@[simp] theorem eval_internalSetSubstMapsCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstMapsCertificateGraph ↔
      e 3 ∈ (ω : V) ∧ e 0 = internalSetSubstBoundPackedAt (e 2) (e 3) ∧
        e 1 = internalSetSubstFreePackedAt (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetSubstMapsCertificateGraph ↔
      ∃ C, V ⊧/![e 0,e 1,e 2,e 3,C] boundedInternalSetSubstMapsWitness := by
    simp [internalSetSubstMapsCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact (internalSetSubstMaps_eq_iff_bounded_certificate _ _ _ _).symm

instance internalSetSubstMapsCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] (fun B F s k ↦ k ∈ (ω : V) ∧
      B = internalSetSubstBoundPackedAt s k ∧ F = internalSetSubstFreePackedAt s k)
      via internalSetSubstMapsCertificateGraph :=
  ⟨eval_internalSetSubstMapsCertificateGraph_iff⟩

theorem boundedInternalSetSubstTermPackedWitness_sound {y s k t C : V}
    (hAccept : V ⊧/![y,s,k,t,C] boundedInternalSetSubstTermPackedWitness) :
    IsInternalSetSubstTermPackedAtValue y s k t := by
  obtain ⟨B,_hB,F,_hF,a,_ha,c,_hc,hMaps,hTerm⟩ :=
    (eval_boundedInternalSetSubstTermPackedWitness_iff _).mp hAccept
  obtain ⟨hk,hB,hF⟩ := boundedInternalSetSubstMapsWitness_sound hMaps
  have hTermValue : a = kpair.π₁ t ∧ c = kpair.π₂ t ∧ y = internalSetTermSubst B F t :=
    (eval_boundedInternalSetTermSubstWitness_iff _).mp hTerm
  exact ⟨hk,by simpa only [hB,hF,internalSetSubstTermPackedAt] using hTermValue.2.2⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem termWitness_of_maps {s k t C : V}
    (hMaps : V ⊧/![internalSetSubstBoundPackedAt s k,internalSetSubstFreePackedAt s k,s,k,C]
      boundedInternalSetSubstMapsWitness) :
    let D := insert (internalSetSubstBoundPackedAt s k)
      (insert (internalSetSubstFreePackedAt s k) (insert (kpair.π₁ t) (insert (kpair.π₂ t) C)))
    V ⊧/![internalSetSubstTermPackedAt s k t,s,k,t,D] boundedInternalSetSubstTermPackedWitness := by
  let D := insert (internalSetSubstBoundPackedAt s k)
    (insert (internalSetSubstFreePackedAt s k) (insert (kpair.π₁ t) (insert (kpair.π₂ t) C)))
  have hCD : C ⊆ D := fun x hx ↦ by simp [D,hx]
  apply (eval_boundedInternalSetSubstTermPackedWitness_iff _).mpr
  refine ⟨internalSetSubstBoundPackedAt s k,by simp,
    internalSetSubstFreePackedAt s k,by simp,kpair.π₁ t,by simp,kpair.π₂ t,by simp,
    boundedInternalSetSubstMapsWitness_mono hCD hMaps,?_⟩
  exact (eval_boundedInternalSetTermSubstWitness_iff _).mpr ⟨rfl,rfl,rfl⟩

theorem exists_boundedInternalSetSubstTermPackedWitness (s t : V) {k : V} (hk : k ∈ (ω : V)) :
    ∃ C, V ⊧/![internalSetSubstTermPackedAt s k t,s,k,t,C]
      boundedInternalSetSubstTermPackedWitness := by
  obtain ⟨C,hMaps⟩ := exists_boundedInternalSetSubstMapsWitness (s := s) hk
  exact ⟨_,termWitness_of_maps (t := t) hMaps⟩

theorem exists_hf_boundedInternalSetSubstTermPackedWitness {s t k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstTermPackedAt s k t,s,k,t,C] boundedInternalSetSubstTermPackedWitness := by
  obtain ⟨C,hC,hMaps⟩ := exists_hf_boundedInternalSetSubstMapsWitness hs hk
  have hD : insert (internalSetSubstBoundPackedAt s k)
      (insert (internalSetSubstFreePackedAt s k) (insert (kpair.π₁ t) (insert (kpair.π₂ t) C)))
      ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (internalSetSubstBoundPackedAt_mem_cumulativeHierarchy_omega hs hk)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalSetSubstFreePackedAt_mem_cumulativeHierarchy_omega hs hk)
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
          (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht)
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
            (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht) hC)))
  exact ⟨_,hD,termWitness_of_maps hMaps⟩

theorem isInternalSetSubstTermPackedAtValue_iff_bounded_certificate (y s k t : V) :
    IsInternalSetSubstTermPackedAtValue y s k t ↔
      ∃ C, V ⊧/![y,s,k,t,C] boundedInternalSetSubstTermPackedWitness := by
  constructor
  · rintro ⟨hk,rfl⟩
    exact exists_boundedInternalSetSubstTermPackedWitness s t hk
  · rintro ⟨C,hAccept⟩
    exact boundedInternalSetSubstTermPackedWitness_sound hAccept

theorem isInternalSetSubstTermPackedAtValue_iff_hf_bounded_certificate {s t : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ cumulativeHierarchy (ω : V)) (y k : V) :
    IsInternalSetSubstTermPackedAtValue y s k t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,s,k,t,C] boundedInternalSetSubstTermPackedWitness := by
  constructor
  · rintro ⟨hk,rfl⟩
    exact exists_hf_boundedInternalSetSubstTermPackedWitness hs ht hk
  · rintro ⟨C,_hC,hAccept⟩
    exact boundedInternalSetSubstTermPackedWitness_sound hAccept

theorem eval_isInternalSetSubstTermPackedAtValue_dfn_iff_bounded_certificate {y s k t : V} :
    V ⊧/![y,s,k,t] IsInternalSetSubstTermPackedAtValue.dfn ↔
      ∃ C, V ⊧/![y,s,k,t,C] boundedInternalSetSubstTermPackedWitness := by
  simpa using isInternalSetSubstTermPackedAtValue_iff_bounded_certificate y s k t

@[simp] theorem eval_internalSetSubstTermPackedCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstTermPackedCertificateGraph ↔
      IsInternalSetSubstTermPackedAtValue (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetSubstTermPackedCertificateGraph ↔
      ∃ C, V ⊧/![e 0,e 1,e 2,e 3,C] boundedInternalSetSubstTermPackedWitness := by
    simp [internalSetSubstTermPackedCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact (isInternalSetSubstTermPackedAtValue_iff_bounded_certificate _ _ _ _).symm

instance internalSetSubstTermPackedCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] IsInternalSetSubstTermPackedAtValue via internalSetSubstTermPackedCertificateGraph :=
  ⟨eval_internalSetSubstTermPackedCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory

