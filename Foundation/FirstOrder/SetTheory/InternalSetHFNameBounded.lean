module

public import Foundation.FirstOrder.SetTheory.InternalSetNameSupportBounded
public import Foundation.FirstOrder.SetTheory.InternalSetPairRecursion
public import Foundation.FirstOrder.SetTheory.BoundedHFAuxRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal local insertion-name computation. Arguments are y,p,f,A,C.
A bounds the actual dependency domain; C bounds only local certificates.
The empty default uses intrinsic pair recognition, never missing support. -/
def boundedInternalSetHFNameStepWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedKPairGraph #5 #3 #2 ⋏
      Semiformula.rel Language.Set.Rel.mem ![#3,#7] ⋏
      Semiformula.rel Language.Set.Rel.mem ![#2,#7] ⋏
      boundedValueGraph #1 #6 #3 ⋏ boundedValueGraph #0 #6 #2 ⋏
      (boundedInternalSetBinaryNameWitness isInsert).subst ![#4,#1,#0,#8])))) ⋎
    (∼boundedIsKPairGraph #1 ⋏ boundedInternalSetEmptyName.subst ![#0])

theorem boundedInternalSetHFNameStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetHFNameStepWitness :=
  .or (.bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (.rel _ _) (.and (.rel _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            ((boundedInternalSetBinaryNameWitness_membershipBounded isInsert).subst _))))))))))
    (.and (boundedIsKPairGraph_membershipBounded _).neg
      (boundedInternalSetEmptyName_membershipBounded.subst _))

/-- Full HF-name verifier with a separate common local-auxiliary support.
Arguments are y,p,U,A,B,f,c,D,E,g,C. -/
def boundedInternalSetHFNameWitness : Semisentence ℒₛₑₜ 11 :=
  boundedHFAuxRecursionWitness boundedInternalSetHFNameStepWitness

theorem boundedInternalSetHFNameWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetHFNameWitness :=
  boundedHFAuxRecursionWitness_membershipBounded
    boundedInternalSetHFNameStepWitness_membershipBounded

/-- The graph retains an explicit HF-input guard; only the checking
matrix, not its existential prefix, is membership-bounded. -/
def internalSetHFNameCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  hfAuxRecursionCertificateGraph boundedInternalSetHFNameStepWitness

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

theorem eval_boundedInternalSetHFNameStepWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetHFNameStepWitness ↔
      (∃ q ∈ e 4, ∃ r ∈ e 4, ∃ a ∈ e 4, ∃ b ∈ e 4,
        e 1 = ⟨q,r⟩ₖ ∧ q ∈ e 3 ∧ r ∈ e 3 ∧ a = (e 2) ‘ q ∧ b = (e 2) ‘ r ∧
          V ⊧/![e 0,a,b,e 4] (boundedInternalSetBinaryNameWitness isInsert)) ∨
      (¬ IsKPair (e 1) ∧ e 0 = internalSetEmptyName) := by
  simp [boundedInternalSetHFNameStepWitness,eval_boundedKPairGraph_iff,
    eval_boundedValueGraph_iff,eval_boundedIsKPairGraph_iff,
    Matrix.constant_eq_singleton,-Defined.eval_iff]
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetHFNameStepWitness_mono_support {y p f A C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,p,f,A,C] boundedInternalSetHFNameStepWitness) :
    V ⊧/![y,p,f,A,D] boundedInternalSetHFNameStepWitness := by
  rw [eval_boundedInternalSetHFNameStepWitness_iff] at h ⊢
  rcases h with h | h
  · obtain ⟨q,hq,r,hr,a,ha,b,hb,hp,hqA,hrA,haEq,hbEq,hName⟩ := h
    exact Or.inl ⟨q,hCD _ hq,r,hCD _ hr,a,hCD _ ha,b,hCD _ hb,hp,hqA,hrA,
      haEq,hbEq,boundedInternalSetBinaryNameWitness_mono_support hCD hName⟩
  · exact Or.inr h

/-- Soundness needs no functionhood, HF or closure premise: the local
matrix checks actual total raw values and actual child-domain membership. -/
theorem boundedInternalSetHFNameStepWitness_sound {y p f A C : V}
    (h : V ⊧/![y,p,f,A,C] boundedInternalSetHFNameStepWitness) :
    y = internalSetHFNameStep p f ∧ ∀ q, internalSetPairChild q p → q ∈ A := by
  classical
  rcases (eval_boundedInternalSetHFNameStepWitness_iff _).mp h with h | h
  · obtain ⟨q,_hq,r,_hr,a,_ha,b,_hb,hp,hqA,hrA,haEq,hbEq,hName⟩ := h
    obtain ⟨_haHF,_hbHF,hy⟩ := boundedInternalSetBinaryNameWitness_sound hName
    change p = ⟨q,r⟩ₖ at hp
    change a = f ‘ q at haEq
    change b = f ‘ r at hbEq
    change y = internalSetInsertName a b at hy
    subst p
    refine ⟨?_,?_⟩
    · simpa only [internalSetHFNameStep,isKPair_kpair,if_true,kpair.π₁_kpair,
        kpair.π₂_kpair,haEq,hbEq] using hy
    · intro z hz
      rcases internalSetPairChild_kpair_iff.mp hz with rfl | rfl
      · exact hqA
      · exact hrA
  · obtain ⟨hp,hy⟩ := h
    change ¬ IsKPair p at hp
    change y = internalSetEmptyName at hy
    refine ⟨?_,?_⟩
    · simpa only [internalSetHFNameStep,hp,if_false] using hy
    · intro q hq
      exact False.elim (not_internalSetPairChild_of_not_pair hp hq)

/-- Only actual child reads must be HF. In particular the supplied raw
history may be infinite; no full old rank-recursion history is bounded. -/
theorem exists_hf_boundedInternalSetHFNameStepWitness_of_reads {p f A : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ q, internalSetPairChild q p → q ∈ A)
    (hReadHF : ∀ q, internalSetPairChild q p → f ‘ q ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetHFNameStep p f,p,f,A,C] boundedInternalSetHFNameStepWitness := by
  classical
  by_cases hpPair : IsKPair p
  · obtain ⟨q,r,rfl⟩ := hpPair
    have hqHF : q ∈ cumulativeHierarchy (ω : V) := by
      simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
    have hrHF : r ∈ cumulativeHierarchy (ω : V) := by
      simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
    have haHF := hReadHF q (internalSetPairChild_kpair_left q r)
    have hbHF := hReadHF r (internalSetPairChild_kpair_right q r)
    obtain ⟨E,hE,hName⟩ := exists_hf_boundedInternalSetBinaryNameWitness isInsert haHF hbHF
    let C := insert q (insert r (insert (f ‘ q) (insert (f ‘ r) E)))
    have hC : C ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hqHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hrHF
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy haHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hbHF hE)))
    have hEC : E ⊆ C := by intro z hz; simp [C,hz]
    refine ⟨C,hC,(eval_boundedInternalSetHFNameStepWitness_iff _).mpr (Or.inl ?_)⟩
    refine ⟨q,by simp [C],r,by simp [C],f ‘ q,by simp [C],f ‘ r,by simp [C],
      rfl,hClosed q (internalSetPairChild_kpair_left q r),
      hClosed r (internalSetPairChild_kpair_right q r),rfl,rfl,?_⟩
    simpa only [internalSetHFNameStep,isKPair_kpair,if_true,kpair.π₁_kpair,kpair.π₂_kpair]
      using boundedInternalSetBinaryNameWitness_mono_support hEC hName
  · refine ⟨∅,?_,(eval_boundedInternalSetHFNameStepWitness_iff _).mpr (Or.inr ?_)⟩
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    · exact ⟨hpPair,by simp [internalSetHFNameStep,hpPair]⟩

theorem exists_hf_boundedInternalSetHFNameStepWitness {p f A : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ q, internalSetPairChild q p → q ∈ A) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetHFNameStep p f,p,f,A,C] boundedInternalSetHFNameStepWitness :=
  exists_hf_boundedInternalSetHFNameStepWitness_of_reads hp hClosed
    (fun q _hq ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy hf q)

theorem boundedInternalSetHFNameWitness_sound {y p U A B f c D E g C : V}
    (h : V ⊧/![y,p,U,A,B,f,c,D,E,g,C] boundedInternalSetHFNameWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetHFName p :=
  boundedHFAuxRecursionWitness_sound boundedInternalSetHFNameStepWitness
    internalSetPairChild internalSetHFNameStep internalSetHFNameStep.definable
    (fun _ _ _ hChild ↦ internalSetPairChild_rank_lt hChild)
    internalSetHFNameStep_isPredecessorLocal
    (fun _ _ _ _ _ hStep ↦ boundedInternalSetHFNameStepWitness_sound hStep) h

/-- Every native HF input, not merely externally quoted syntax, admits
HF witnesses for the bounded name-computation matrix. -/
theorem exists_hf_boundedInternalSetHFNameWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            ∃ C ∈ cumulativeHierarchy (ω : V),
              V ⊧/![internalSetHFName p,p,U,A,B,f,c,D,E,g,C]
                boundedInternalSetHFNameWitness := by
  apply exists_hf_boundedHFAuxRecursionWitness boundedInternalSetHFNameStepWitness
    internalSetPairChild internalSetHFNameStep internalSetHFNameStep.definable
    (fun _ _ _ hChild ↦ internalSetPairChild_rank_lt hChild)
    internalSetHFNameStep_isPredecessorLocal
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x)
    (fun _ _ _ _ _ _ hCD hStep ↦
      boundedInternalSetHFNameStepWitness_mono_support hCD hStep) ?_ hp
  intro A B f p y hfHF hf hLocal hpA _hyB hpy
  have hpDom : p ∈ domain f := mem_domain_of_kpair_mem hpy
  have hDom : domain f = A := domain_eq_of_mem_function hf
  have hyEq : y = internalSetHFNameStep p f :=
    (value_eq_of_kpair_mem hf hpy).symm.trans
      (value_eq_of_kpair_mem hf (hLocal.2.2 p hpDom))
  have hClosed : ∀ q, internalSetPairChild q p → q ∈ A := by
    intro q hqp
    exact hDom ▸ hLocal.2.1 p hpDom q hqp
  have hpHF : p ∈ cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
      (domain f) (IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF) p hpDom
  simpa only [hyEq] using exists_hf_boundedInternalSetHFNameStepWitness hpHF hfHF hClosed

theorem internalSetHFName_eq_iff_hf_bounded_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFName p ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              ∃ C ∈ cumulativeHierarchy (ω : V),
                V ⊧/![y,p,U,A,B,f,c,D,E,g,C] boundedInternalSetHFNameWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetHFNameWitness hp
  · rintro ⟨U,_hU,A,_hA,B,_hB,f,_hf,c,_hc,D,_hD,E,_hE,g,_hg,C,_hC,h⟩
    exact (boundedInternalSetHFNameWitness_sound h).2

theorem eval_internalSetHFName_dfn_iff_hf_bounded_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetHFName.dfn ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              ∃ C ∈ cumulativeHierarchy (ω : V),
                V ⊧/![y,p,U,A,B,f,c,D,E,g,C] boundedInternalSetHFNameWitness := by
  simpa using internalSetHFName_eq_iff_hf_bounded_certificate hp y

@[simp] theorem eval_internalSetHFNameCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetHFNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetHFName (e 1) := by
  rw [internalSetHFNameCertificateGraph,eval_hfAuxRecursionCertificateGraph_iff]
  constructor
  · rintro ⟨U,A,B,f,c,D,E,g,C,h⟩
    exact boundedInternalSetHFNameWitness_sound h
  · rintro ⟨hp,hy⟩
    obtain ⟨U,_hU,A,_hA,B,_hB,f,_hf,c,_hc,D,_hD,E,_hE,g,_hg,C,_hC,h⟩ :=
      exists_hf_boundedInternalSetHFNameWitness hp
    exact ⟨U,A,B,f,c,D,E,g,C,hy.symm ▸ h⟩

instance internalSetHFNameCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetHFName p) via internalSetHFNameCertificateGraph :=
  ⟨eval_internalSetHFNameCertificateGraph_iff⟩

theorem eval_internalSetHFNameCertificateGraph_iff_original {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetHFNameCertificateGraph ↔ V ⊧/![y,p] internalSetHFName.dfn := by
  simp [hp]

end LO.FirstOrder.SetTheory

