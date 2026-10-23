module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitDerivationBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The native proof layout with a supplied rule checker. Only the
common certificate support is existentially selected. -/
def internalSetTaitDerivationCertificateGraphWithRule (rule : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedInternalSetTaitDerivationWitnessWithRule rule).subst ![#1,#2,#0]

/-- Provability requires an actual occurrence in the native proof range,
not an asserted final row or an externally encoded proof. -/
def internalSetTaitProvabilityCertificateGraphWithRule (rule : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ (((boundedInternalSetTaitDerivationWitnessWithRule rule).subst ![#2,#1,#0]) ⋏
    boundedRangeMemGraph #3 #1)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

/-- Every line is checked at its actual native index against exactly its
strict prefix range. The domain and range come from the sequence checker. -/
theorem eval_boundedInternalSetTaitDerivationWitnessWithRule_iff
    (rule : Semisentence ℒₛₑₜ 4) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetTaitDerivationWitnessWithRule rule) ↔
      ∃ n ∈ e 2, ∃ H ∈ e 2,
        (V ⊧/![e 1,n,H,e 2] boundedInternalSetSequentSequenceWitness) ∧
          ∀ i ∈ n, ∃ Γ ∈ H, ⟨i,Γ⟩ₖ ∈ e 1 ∧
            ∃ P ∈ e 2, P = internalSetProofPrefix (e 1) i ∧ V ⊧/![e 0,P,Γ,e 2] rule := by
  simp [-Defined.eval_iff,boundedInternalSetTaitDerivationWitnessWithRule,
    eval_boundedInternalSetProofPrefixGraph_iff,internalSetProofPrefix,
    Matrix.constant_eq_singleton]

theorem boundedInternalSetTaitDerivationWitnessWithRule_mono_support
    (rule : Semisentence ℒₛₑₜ 4) {P d W D : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P,H,Γ,W] rule) → V ⊧/![P,H,Γ,D] rule)
    (hWD : W ⊆ D) (h : V ⊧/![P,d,W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) :
    V ⊧/![P,d,D] (boundedInternalSetTaitDerivationWitnessWithRule rule) := by
  obtain ⟨n,hn,H,hH,hSeq,hEach⟩ :=
    (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P,d,W]).mp h
  apply (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P,d,D]).mpr
  refine ⟨n,hWD _ hn,H,hWD _ hH,
    boundedInternalSetSequentSequenceWitness_mono_support hWD hSeq,?_⟩
  intro i hi
  obtain ⟨Γ,hΓ,hRow,B,hB,hEq,hRule⟩ := hEach i hi
  exact ⟨Γ,hΓ,hRow,B,hWD _ hB,hEq,hRuleMono B Γ W D hWD hRule⟩

private def taitDerivationStepAcceptedWithRule (rule : Semisentence ℒₛₑₜ 4)
    (T d i W : V) : Prop :=
  internalSetProofPrefix d i ∈ W ∧ V ⊧/![T,internalSetProofPrefix d i,d ‘ i,W] rule

private theorem taitDerivationStepAcceptedWithRule_definable
    (rule : Semisentence ℒₛₑₜ 4) (T d : V) :
    ℒₛₑₜ-relation[V] (taitDerivationStepAcceptedWithRule rule T d) := by
  have hEval : Defined (fun e : Fin 4 → V ↦ V ⊧/e rule) rule := ⟨fun _ ↦ Iff.rfl⟩
  have hRule : Language.Definable ℒₛₑₜ (fun e : Fin 2 → V ↦
      V ⊧/![T,internalSetProofPrefix d (e 0),d ‘ (e 0),e 1] rule) :=
    Language.Definable.substitution hEval.to_definable
      (by
        simp only [Fin.forall_fin_succ]
        exact ⟨by definability,by definability,by definability,by definability,
          fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.and (by definability) hRule

variable [V ⊧ₘ* 𝗭𝗙]

/-- The literal rule parameter P and semantic theory T are independent.
Only the supplied bridge at that fixed pair is required to be sound. -/
theorem boundedInternalSetTaitDerivationWitnessWithRule_sound
    (rule : Semisentence ℒₛₑₜ 4) {P T d W : V}
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![P,H,Γ,W] rule) → IsInternalSetTaitRule T H Γ)
    (h : V ⊧/![P,d,W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) :
    IsInternalSetTaitDerivation T d := by
  obtain ⟨n,_hn,H,_hH,hSeq,hEach⟩ :=
    (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P,d,W]).mp h
  obtain ⟨hn,hf,_hRange,_hLabels⟩ :=
    (eval_boundedInternalSetSequentSequenceWitness_iff ![d,n,H,W]).mp hSeq
  have hDom : domain d = n := domain_eq_of_mem_function hf
  refine ⟨IsFunction.of_mem hf,hDom.symm ▸ hn,?_⟩
  intro i hi
  obtain ⟨Γ,_hΓ,hRow,B,_hB,hEq,hRule⟩ := hEach i (hDom ▸ hi)
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hf hRow
  have hPrefix : B = internalSetProofPrefix d i := by simpa using hEq
  rw [hValue,← hPrefix]
  exact hRuleSound B Γ W hRule

/-- Native finite definable collection supplies one support for every
line. The semantic theory T may be infinite or non-HF, and neither T nor
the independent literal parameter P is required to belong to the support. -/
theorem exists_hf_boundedInternalSetTaitDerivationWitnessWithRule
    (rule : Semisentence ℒₛₑₜ 4) {P T d : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P,H,Γ,W] rule) → V ⊧/![P,H,Γ,D] rule)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P,H,Γ,W] rule)
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![P,d,W] (boundedInternalSetTaitDerivationWitnessWithRule rule) := by
  obtain ⟨S,hS,hSeq⟩ := hd.sequentSequence.exists_hf_bounded_certificate
  have hTotal : ∀ i ∈ domain d, ∃ W ∈ cumulativeHierarchy (ω : V),
      taitDerivationStepAcceptedWithRule rule P d i W := by
    intro i hi
    obtain ⟨C,hC,hRule⟩ := hRuleHF (internalSetProofPrefix d i) (d ‘ i) (hd.step hi)
    let W := insert (internalSetProofPrefix d i) C
    have hCW : C ⊆ W := fun x hx ↦ mem_insert.mpr (.inr hx)
    exact ⟨W,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (internalSetProofPrefix_mem_cumulativeHierarchy_omega hd.mem_cumulativeHierarchy_omega i) hC,
      mem_insert.mpr (.inl rfl),hRuleMono _ _ C W hCW hRule⟩
  obtain ⟨W,hW,hSW,hEach⟩ := exists_hf_common_support_extending
    (taitDerivationStepAcceptedWithRule rule P d)
    (taitDerivationStepAcceptedWithRule_definable rule P d)
    (IsFinite.of_mem_ω hd.domain_mem_omega) hS
    (fun _i _hi C E hCE hAccept ↦
      ⟨hCE _ hAccept.1,hRuleMono _ _ C E hCE hAccept.2⟩) hTotal
  have hSeqW := boundedInternalSetSequentSequenceContainerWitness_mono_support hSW hSeq
  obtain ⟨n,hn,H,hH,hBody⟩ :=
    (eval_boundedInternalSetSequentSequenceContainerWitness_iff ![d,W]).mp hSeqW
  have hFun := ((eval_boundedInternalSetSequentSequenceWitness_iff ![d,n,H,W]).mp hBody).2.1
  have hDom : domain d = n := domain_eq_of_mem_function hFun
  refine ⟨W,hW,
    (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P,d,W]).mpr
      ⟨n,hn,H,hH,hBody,?_⟩⟩
  intro i hi
  have hiDom : i ∈ domain d := hDom.symm ▸ hi
  obtain ⟨Γ,hRow,_hUnique⟩ := exists_unique_of_mem_function hFun i hi
  have hΓ : Γ ∈ H := (kpair_mem_iff.mp (subset_prod_of_mem_function hFun _ hRow)).2
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hFun hRow
  have hStep := hEach i hiDom
  exact ⟨Γ,hΓ,hRow,internalSetProofPrefix d i,hStep.1,rfl,hValue ▸ hStep.2⟩

/-- Both the actual native proof graph and its shared support are HF.
This is certificate existence, not production of an internal proof. -/
theorem InternalSetTaitProvable.exists_hf_bounded_certificateWithRule
    (rule : Semisentence ℒₛₑₜ 4) {P T Γ : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P,H,Γ,W] rule) → V ⊧/![P,H,Γ,D] rule)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P,H,Γ,W] rule)
    (h : InternalSetTaitProvable T Γ) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      (V ⊧/![P,d,W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) ∧ Γ ∈ range d := by
  obtain ⟨d,hd,hOccurs⟩ := h
  obtain ⟨W,hW,hAccept⟩ :=
    exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF hd
  exact ⟨d,hd.mem_cumulativeHierarchy_omega,W,hW,hAccept,hOccurs⟩

theorem isInternalSetTaitDerivation_iff_hf_bounded_certificateWithRule
    (rule : Semisentence ℒₛₑₜ 4) {P T d : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P,H,Γ,W] rule) → V ⊧/![P,H,Γ,D] rule)
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![P,H,Γ,W] rule) → IsInternalSetTaitRule T H Γ)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P,H,Γ,W] rule) :
    IsInternalSetTaitDerivation T d ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![P,d,W] (boundedInternalSetTaitDerivationWitnessWithRule rule) :=
  ⟨exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF,
    fun ⟨_W,_hW,h⟩ ↦ boundedInternalSetTaitDerivationWitnessWithRule_sound rule hRuleSound h⟩

theorem eval_internalSetTaitDerivationCertificateGraphWithRule_iff
    (rule : Semisentence ℒₛₑₜ 4) (e : Fin 2 → V) {T : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![e 0,H,Γ,W] rule) → V ⊧/![e 0,H,Γ,D] rule)
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![e 0,H,Γ,W] rule) → IsInternalSetTaitRule T H Γ)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![e 0,H,Γ,W] rule) :
    V ⊧/e (internalSetTaitDerivationCertificateGraphWithRule rule) ↔
      IsInternalSetTaitDerivation T (e 1) := by
  have hRaw : V ⊧/e (internalSetTaitDerivationCertificateGraphWithRule rule) ↔
      ∃ W,V ⊧/![e 0,e 1,W] (boundedInternalSetTaitDerivationWitnessWithRule rule) := by
    simp [-Defined.eval_iff,internalSetTaitDerivationCertificateGraphWithRule,
      Matrix.constant_eq_singleton]
  rw [hRaw]
  constructor
  · rintro ⟨W,h⟩
    exact boundedInternalSetTaitDerivationWitnessWithRule_sound rule hRuleSound h
  · intro hd
    obtain ⟨W,_hW,h⟩ :=
      exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF hd
    exact ⟨W,h⟩

theorem eval_internalSetTaitProvabilityCertificateGraphWithRule_iff
    (rule : Semisentence ℒₛₑₜ 4) (e : Fin 2 → V) {T : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![e 0,H,Γ,W] rule) → V ⊧/![e 0,H,Γ,D] rule)
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![e 0,H,Γ,W] rule) → IsInternalSetTaitRule T H Γ)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![e 0,H,Γ,W] rule) :
    V ⊧/e (internalSetTaitProvabilityCertificateGraphWithRule rule) ↔
      InternalSetTaitProvable T (e 1) := by
  have hRaw : V ⊧/e (internalSetTaitProvabilityCertificateGraphWithRule rule) ↔
      ∃ d W,(V ⊧/![e 0,d,W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) ∧
        e 1 ∈ range d := by
    simp [-Defined.eval_iff,internalSetTaitProvabilityCertificateGraphWithRule,
      eval_boundedRangeMemGraph_iff,Matrix.constant_eq_singleton]
  rw [hRaw]
  constructor
  · rintro ⟨d,_W,h,hOccurs⟩
    exact ⟨d,boundedInternalSetTaitDerivationWitnessWithRule_sound rule hRuleSound h,hOccurs⟩
  · rintro ⟨d,hd,hOccurs⟩
    obtain ⟨W,_hW,h⟩ :=
      exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF hd
    exact ⟨d,W,h,hOccurs⟩

end LO.FirstOrder.SetTheory
