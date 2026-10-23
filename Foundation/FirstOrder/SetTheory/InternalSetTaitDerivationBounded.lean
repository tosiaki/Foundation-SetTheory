module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRuleBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSequentSequenceBounded
public import Foundation.FirstOrder.SetTheory.InternalSetProofPrefixBounded
public import Foundation.FirstOrder.SetTheory.NativeFiniteCertificateBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A native proof layout parametrized by its rule matrix. The native domain, exact range,
strict prefix ranges and all inference certificates share one membership
bound. The axiom set T is an arbitrary explicit parameter, not bounded by W. -/
def boundedInternalSetTaitDerivationWitnessWithRule (rule : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3
    ((boundedInternalSetSequentSequenceWitness.subst ![#3,#1,#0,#4]) ⋏
      membershipBall #1 (membershipBex #1
        (boundedPairMemGraph #5 #1 #0 ⋏
          membershipBex #6
            (boundedInternalSetProofPrefixGraph #0 #6 #2 ⋏
              rule.subst ![#5,#0,#1,#7])))))

theorem boundedInternalSetTaitDerivationWitnessWithRule_membershipBounded
    (rule : Semisentence ℒₛₑₜ 4) (hRule : IsMembershipBounded rule) :
    IsMembershipBounded (boundedInternalSetTaitDerivationWitnessWithRule rule) :=
  .bex #2 (.bex #3
    (.and (boundedInternalSetSequentSequenceWitness_membershipBounded.subst _)
      (.ball #1 (.bex #1
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.bex #6 (.and (boundedInternalSetProofPrefixGraph_membershipBounded _ _ _)
            (hRule.subst _))))))))

/-- The concrete ten-rule native Tait checker uses the reusable proof layout. -/
def boundedInternalSetTaitDerivationWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetTaitDerivationWitnessWithRule boundedInternalSetTaitRuleWitness

theorem boundedInternalSetTaitDerivationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitDerivationWitness :=
  boundedInternalSetTaitDerivationWitnessWithRule_membershipBounded _
    boundedInternalSetTaitRuleWitness_membershipBounded

/-- Only the shared container is unrestricted. Its matrix is literally
membership-bounded, including all internally nonstandard proof lines. -/
def internalSetTaitDerivationCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetTaitDerivationWitness.subst ![#1,#2,#0]

/-- Occurrence in a proof range is checked directly from actual pair rows. -/
def internalSetTaitProvabilityCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ((boundedInternalSetTaitDerivationWitness.subst ![#2,#1,#0]) ⋏
    boundedRangeMemGraph #3 #1)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetTaitDerivationWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTaitDerivationWitness ↔
      ∃ n ∈ e 2, ∃ H ∈ e 2,
        (V ⊧/![e 1,n,H,e 2] boundedInternalSetSequentSequenceWitness) ∧
          ∀ i ∈ n, ∃ Γ ∈ H, ⟨i,Γ⟩ₖ ∈ e 1 ∧
            ∃ P ∈ e 2, P = internalSetProofPrefix (e 1) i ∧
              V ⊧/![e 0,P,Γ,e 2] boundedInternalSetTaitRuleWitness := by
  simp [-Defined.eval_iff,boundedInternalSetTaitDerivationWitness,
    boundedInternalSetTaitDerivationWitnessWithRule,
    eval_boundedInternalSetProofPrefixGraph_iff,internalSetProofPrefix,
    Matrix.constant_eq_singleton]

theorem boundedInternalSetTaitDerivationWitness_mono_support {T d W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![T,d,W] boundedInternalSetTaitDerivationWitness) :
    V ⊧/![T,d,D] boundedInternalSetTaitDerivationWitness := by
  obtain ⟨n,hn,H,hH,hSeq,hEach⟩ := (eval_boundedInternalSetTaitDerivationWitness_iff _).mp h
  apply (eval_boundedInternalSetTaitDerivationWitness_iff _).mpr
  refine ⟨n,hWD _ hn,H,hWD _ hH,
    boundedInternalSetSequentSequenceWitness_mono_support hWD hSeq,?_⟩
  intro i hi
  obtain ⟨Γ,hΓ,hRow,P,hP,hEq,hRule⟩ := hEach i hi
  exact ⟨Γ,hΓ,hRow,P,hWD _ hP,hEq,
    boundedInternalSetTaitRuleWitness_mono_support hWD hRule⟩

theorem boundedInternalSetTaitDerivationWitness_sound {T d W : V}
    (h : V ⊧/![T,d,W] boundedInternalSetTaitDerivationWitness) :
    IsInternalSetTaitDerivation T d := by
  obtain ⟨n,_hn,H,_hH,hSeq,hEach⟩ := (eval_boundedInternalSetTaitDerivationWitness_iff _).mp h
  obtain ⟨hn,hf,_hRange,_hLabels⟩ := (eval_boundedInternalSetSequentSequenceWitness_iff _).mp hSeq
  have hDom : domain d = n := domain_eq_of_mem_function hf
  refine ⟨IsFunction.of_mem hf,hDom.symm ▸ hn,?_⟩
  intro i hi
  obtain ⟨Γ,_hΓ,hRow,P,_hP,hEq,hRule⟩ := hEach i (hDom ▸ hi)
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hf hRow
  have hPrefix : P = internalSetProofPrefix d i := by simpa using hEq
  rw [hValue,← hPrefix]
  exact boundedInternalSetTaitRuleWitness_sound hRule

private def taitDerivationStepAccepted (T d i W : V) : Prop :=
  internalSetProofPrefix d i ∈ W ∧
    V ⊧/![T,internalSetProofPrefix d i,d ‘ i,W] boundedInternalSetTaitRuleWitness

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem taitDerivationStepAccepted_definable (T d : V) :
    ℒₛₑₜ-relation[V] (taitDerivationStepAccepted T d) := by
  have hEval : Defined (fun e : Fin 4 → V ↦ V ⊧/e boundedInternalSetTaitRuleWitness)
      boundedInternalSetTaitRuleWitness := ⟨fun _ ↦ Iff.rfl⟩
  have hRule : Language.Definable ℒₛₑₜ (fun e : Fin 2 → V ↦
      V ⊧/![T,internalSetProofPrefix d (e 0),d ‘ (e 0),e 1]
        boundedInternalSetTaitRuleWitness) :=
    Language.Definable.substitution hEval.to_definable
      (by
        simp only [Fin.forall_fin_succ]
        exact ⟨by definability,by definability,by definability,by definability,
          fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.and (by definability) hRule

private theorem taitDerivationStepAccepted_mono {T d i W D : V}
    (hWD : W ⊆ D) (h : taitDerivationStepAccepted T d i W) :
    taitDerivationStepAccepted T d i D :=
  ⟨hWD _ h.1,boundedInternalSetTaitRuleWitness_mono_support hWD h.2⟩

/-- Native finite collection of the rule certificates suffices. The
theory itself may be infinite, non-HF, and unrelated to the support. -/
theorem exists_hf_boundedInternalSetTaitDerivationWitness {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,d,W] boundedInternalSetTaitDerivationWitness := by
  obtain ⟨S,hS,hSeq⟩ := hd.sequentSequence.exists_hf_bounded_certificate
  have hTotal : ∀ i ∈ domain d, ∃ W ∈ cumulativeHierarchy (ω : V),
      taitDerivationStepAccepted T d i W := by
    intro i hi
    obtain ⟨C,hC,hRule⟩ := exists_hf_boundedInternalSetTaitRuleWitness (hd.step hi)
    let W := insert (internalSetProofPrefix d i) C
    have hCW : C ⊆ W := fun x hx ↦ mem_insert.mpr (.inr hx)
    exact ⟨W,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (internalSetProofPrefix_mem_cumulativeHierarchy_omega hd.mem_cumulativeHierarchy_omega i) hC,
      mem_insert.mpr (.inl rfl),boundedInternalSetTaitRuleWitness_mono_support hCW hRule⟩
  obtain ⟨W,hW,hSW,hEach⟩ := exists_hf_common_support_extending
    (taitDerivationStepAccepted T d) (taitDerivationStepAccepted_definable T d)
    (IsFinite.of_mem_ω hd.domain_mem_omega) hS
    (fun _i _hi _C _E hCE hAccept ↦ taitDerivationStepAccepted_mono hCE hAccept) hTotal
  have hSeqW := boundedInternalSetSequentSequenceContainerWitness_mono_support hSW hSeq
  obtain ⟨n,hn,H,hH,hBody⟩ := (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mp hSeqW
  have hFun := ((eval_boundedInternalSetSequentSequenceWitness_iff _).mp hBody).2.1
  have hDom : domain d = n := domain_eq_of_mem_function hFun
  refine ⟨W,hW,(eval_boundedInternalSetTaitDerivationWitness_iff _).mpr ⟨n,hn,H,hH,hBody,?_⟩⟩
  intro i hi
  have hiDom : i ∈ domain d := hDom.symm ▸ hi
  obtain ⟨Γ,hRow,_hUnique⟩ := exists_unique_of_mem_function hFun i hi
  have hΓ : Γ ∈ H := (kpair_mem_iff.mp (subset_prod_of_mem_function hFun _ hRow)).2
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hFun hRow
  have hStep := hEach i hiDom
  exact ⟨Γ,hΓ,hRow,internalSetProofPrefix d i,hStep.1,rfl,hValue ▸ hStep.2⟩

/-- Both the actual native proof graph and its bounded-verification
container are HF. This is certificate existence, not internal proof production. -/
theorem InternalSetTaitProvable.exists_hf_bounded_certificate {T Γ : V}
    (h : InternalSetTaitProvable T Γ) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      (V ⊧/![T,d,W] boundedInternalSetTaitDerivationWitness) ∧ Γ ∈ range d := by
  obtain ⟨d,hd,hOccurs⟩ := h
  obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetTaitDerivationWitness hd
  exact ⟨d,hd.mem_cumulativeHierarchy_omega,W,hW,hAccept,hOccurs⟩

theorem isInternalSetTaitDerivation_iff_hf_bounded_certificate {T d : V} :
    IsInternalSetTaitDerivation T d ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,d,W] boundedInternalSetTaitDerivationWitness :=
  ⟨exists_hf_boundedInternalSetTaitDerivationWitness,
    fun ⟨_W,_hW,h⟩ ↦ boundedInternalSetTaitDerivationWitness_sound h⟩

@[simp] theorem eval_internalSetTaitDerivationCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetTaitDerivationCertificateGraph ↔
      IsInternalSetTaitDerivation (e 0) (e 1) := by
  have hRaw : V ⊧/e internalSetTaitDerivationCertificateGraph ↔
      ∃ W,V ⊧/![e 0,e 1,W] boundedInternalSetTaitDerivationWitness := by
    simp [-Defined.eval_iff,internalSetTaitDerivationCertificateGraph,Matrix.constant_eq_singleton]
  rw [hRaw]
  exact ⟨fun ⟨_W,h⟩ ↦ boundedInternalSetTaitDerivationWitness_sound h,
    fun hd ↦ let ⟨W,_hW,h⟩ := exists_hf_boundedInternalSetTaitDerivationWitness hd; ⟨W,h⟩⟩

instance internalSetTaitDerivationCertificateGraph.defined :
    ℒₛₑₜ-relation[V] IsInternalSetTaitDerivation via internalSetTaitDerivationCertificateGraph :=
  ⟨eval_internalSetTaitDerivationCertificateGraph_iff⟩

theorem eval_internalSetTaitDerivationCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetTaitDerivationCertificateGraph ↔ V ⊧/e IsInternalSetTaitDerivation.dfn := by
  rw [eval_internalSetTaitDerivationCertificateGraph_iff,Defined.eval_iff]

@[simp] theorem eval_internalSetTaitProvabilityCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetTaitProvabilityCertificateGraph ↔
      InternalSetTaitProvable (e 0) (e 1) := by
  have hRaw : V ⊧/e internalSetTaitProvabilityCertificateGraph ↔
      ∃ d W,(V ⊧/![e 0,d,W] boundedInternalSetTaitDerivationWitness) ∧ e 1 ∈ range d := by
    simp [-Defined.eval_iff,internalSetTaitProvabilityCertificateGraph,
      eval_boundedRangeMemGraph_iff,Matrix.constant_eq_singleton]
  rw [hRaw]
  constructor
  · rintro ⟨d,_W,h,hOccurs⟩
    exact ⟨d,boundedInternalSetTaitDerivationWitness_sound h,hOccurs⟩
  · rintro ⟨d,hd,hOccurs⟩
    obtain ⟨W,_hW,h⟩ := exists_hf_boundedInternalSetTaitDerivationWitness hd
    exact ⟨d,W,h,hOccurs⟩

instance internalSetTaitProvabilityCertificateGraph.defined :
    ℒₛₑₜ-relation[V] InternalSetTaitProvable via internalSetTaitProvabilityCertificateGraph :=
  ⟨eval_internalSetTaitProvabilityCertificateGraph_iff⟩

theorem eval_internalSetTaitProvabilityCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetTaitProvabilityCertificateGraph ↔ V ⊧/e InternalSetTaitProvable.dfn := by
  rw [eval_internalSetTaitProvabilityCertificateGraph_iff,Defined.eval_iff]

end LO.FirstOrder.SetTheory
