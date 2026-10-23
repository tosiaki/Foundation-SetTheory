module

public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The set of labels occurring strictly before an internal proof index. -/
noncomputable def internalSetProofPrefix (d i : V) : V := range (d ↾ i)

instance internalSetProofPrefix.definable :
    ℒₛₑₜ-function₂[V] internalSetProofPrefix := by
  unfold internalSetProofPrefix
  definability

/-- A rule is a native pair of a premise set and a conclusion. At a proof
step its premise set is the range of the earlier proof prefix. This is a
generic coded-rule format, not a particular logical or ZF axiom checker. -/
def IsInternalSetRuleStep (T R d i : V) : Prop :=
  IsInternalSetSentence (d ‘ i) ∧
    (d ‘ i ∈ T ∨ ⟨internalSetProofPrefix d i, d ‘ i⟩ₖ ∈ R)

instance IsInternalSetRuleStep.definable :
    ℒₛₑₜ-relation₄[V] IsInternalSetRuleStep := by
  unfold IsInternalSetRuleStep
  definability

/-- A genuinely native internally finite proof sequence. The finite
length is its native domain, not an external Lean natural number.
The empty proof is allowed and proves no conclusion. -/
def IsInternalSetRuleDerivation (T R d : V) : Prop :=
  IsFunction d ∧ domain d ∈ (ω : V) ∧
    ∀ i ∈ domain d, IsInternalSetRuleStep T R d i

instance IsInternalSetRuleDerivation.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetRuleDerivation := by
  unfold IsInternalSetRuleDerivation
  definability

/-- A sentence occurs in a native finite derivation. -/
def InternalSetRuleProvable (T R p : V) : Prop :=
  ∃ d, IsInternalSetRuleDerivation T R d ∧ p ∈ range d

instance InternalSetRuleProvable.definable :
    ℒₛₑₜ-relation₃[V] InternalSetRuleProvable := by
  unfold InternalSetRuleProvable
  definability

/-- Consistency for the specified native axiom and rule sets. This is not
claimed to be the consistency sentence for the external theory ZF. -/
def InternalSetRuleConsistent (T R : V) : Prop :=
  ¬ InternalSetRuleProvable T R internalSetFalsum

instance InternalSetRuleConsistent.definable :
    ℒₛₑₜ-relation[V] InternalSetRuleConsistent := by
  unfold InternalSetRuleConsistent
  definability

/-- Explicit semantic preservation of all instances in a native rule set.
No logical soundness of an unspecified rule system is assumed implicitly. -/
def IsInternalSetRuleSoundOn (A R : V) : Prop :=
  ∀ H p, ⟨H, p⟩ₖ ∈ R →
    internalSetModelsTheory A H → internalSetSatisfies A p

instance IsInternalSetRuleSoundOn.definable :
    ℒₛₑₜ-relation[V] IsInternalSetRuleSoundOn := by
  unfold IsInternalSetRuleSoundOn
  definability

theorem IsInternalSetRuleDerivation.isFunction {T R d : V}
    (hd : IsInternalSetRuleDerivation T R d) : IsFunction d := hd.1

theorem IsInternalSetRuleDerivation.domain_mem_omega {T R d : V}
    (hd : IsInternalSetRuleDerivation T R d) : domain d ∈ (ω : V) := hd.2.1

theorem IsInternalSetRuleDerivation.step {T R d i : V}
    (hd : IsInternalSetRuleDerivation T R d) (hi : i ∈ domain d) :
    IsInternalSetRuleStep T R d i := hd.2.2 i hi

theorem IsInternalSetRuleDerivation.sentences {T R d : V}
    (hd : IsInternalSetRuleDerivation T R d) :
    ∀ p ∈ range d, IsInternalSetSentence p := by
  letI := hd.isFunction
  intro p hp
  obtain ⟨i, hip⟩ := mem_range_iff.mp hp
  have hi := mem_domain_of_kpair_mem hip
  have hv := value_eq_of_kpair_mem (IsFunction.mem_function d) hip
  exact hv ▸ (hd.step hi).1

theorem isInternalSetRuleDerivation_empty (T R : V) :
    IsInternalSetRuleDerivation T R (∅ : V) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_empty, zero_def] using (zero_mem_ω (V := V))
  · intro i hi
    exact (not_mem_empty (by simpa only [domain_empty] using hi)).elim

/-- Enlarging the specified axiom or rule set preserves a coded proof. -/
theorem IsInternalSetRuleDerivation.mono {T R T' R' d : V}
    (hd : IsInternalSetRuleDerivation T R d) (hT : T ⊆ T') (hR : R ⊆ R') :
    IsInternalSetRuleDerivation T' R' d := by
  refine ⟨hd.1, hd.2.1, ?_⟩
  intro i hi
  obtain ⟨hs, h⟩ := hd.step hi
  exact ⟨hs, h.elim (fun ha ↦ Or.inl (hT _ ha)) (fun hr ↦ Or.inr (hR _ hr))⟩

/-- A concrete one-line native proof of any sentence axiom. -/
theorem internalSetRuleProvable_of_mem {T R p : V}
    (hp : p ∈ T) (hs : IsInternalSetSentence p) : InternalSetRuleProvable T R p := by
  let d : V := {⟨(0 : V), p⟩ₖ}
  have hdDom : domain d = (1 : V) := by
    ext i
    simp [d, mem_domain_iff, kpair_iff, one_def]
  have hdValue : d ‘ (0 : V) = p :=
    value_eq_of_kpair_mem (IsFunction.mem_function d) (by simp [d])
  refine ⟨d, ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · simpa only [hdDom] using (one_mem_ω (V := V))
  · intro i hi
    have hiZero : i = (0 : V) := by simpa only [hdDom, one_def, mem_singleton_iff] using hi
    subst i
    unfold IsInternalSetRuleStep
    rw [hdValue]
    exact ⟨hs, Or.inl hp⟩
  · exact mem_range_iff.mpr ⟨0, by simp [d]⟩

theorem InternalSetRuleProvable.sentence {T R p : V}
    (h : InternalSetRuleProvable T R p) : IsInternalSetSentence p := by
  obtain ⟨d, hd, hp⟩ := h
  exact hd.sentences p hp

theorem InternalSetRuleProvable.mono {T R T' R' p : V}
    (h : InternalSetRuleProvable T R p) (hT : T ⊆ T') (hR : R ⊆ R') :
    InternalSetRuleProvable T' R' p := by
  obtain ⟨d, hd, hp⟩ := h
  exact ⟨d, hd.mono hT hR, hp⟩

/-- Uniform soundness at every proof index, including internally finite
nonstandard lengths. The induction predicate is first-order definable,
so this is native omega induction rather than external finite induction. -/
theorem IsInternalSetRuleDerivation.sound_at {A T R d : V}
    (hd : IsInternalSetRuleDerivation T R d)
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    ∀ i ∈ domain d, internalSetSatisfies A (d ‘ i) := by
  letI := hd.isFunction
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ domain d, i ∈ n →
      internalSetSatisfies A (d ‘ i) := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ i ∈ domain d, i ∈ n → internalSetSatisfies A (d ‘ i))
      (by definability)
    · intro i _ hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n _ ih i hi hiSucc
      rcases mem_succ_iff.mp hiSucc with rfl | hiN
      · rcases (hd.step hi).2 with hAx | hRule
        · exact hT _ hAx
        · apply hR _ _ hRule
          intro p hp
          obtain ⟨j, hjp⟩ := mem_range_iff.mp hp
          obtain ⟨hjpD, hjN⟩ := kpair_mem_restrict_iff.mp hjp
          have hjD := mem_domain_of_kpair_mem hjpD
          have hSat := ih j hjD hjN
          have hValue := value_eq_of_kpair_mem (IsFunction.mem_function d) hjpD
          exact hValue ▸ hSat
      · exact ih i hi hiN
  intro i hi
  exact hAll (domain d) hd.domain_mem_omega i hi hi

theorem IsInternalSetRuleDerivation.sound {A T R d : V}
    (hd : IsInternalSetRuleDerivation T R d)
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    internalSetModelsTheory A (range d) := by
  letI := hd.isFunction
  intro p hp
  obtain ⟨i, hip⟩ := mem_range_iff.mp hp
  have hSat := hd.sound_at hT hR i (mem_domain_of_kpair_mem hip)
  exact (value_eq_of_kpair_mem (IsFunction.mem_function d) hip) ▸ hSat

theorem InternalSetRuleProvable.sound {A T R p : V}
    (h : InternalSetRuleProvable T R p)
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    internalSetSatisfies A p := by
  obtain ⟨d, hd, hp⟩ := h
  exact hd.sound hT hR p hp

theorem not_internalSetSatisfies_falsum (A : V) :
    ¬ internalSetSatisfies A internalSetFalsum :=
  internalSetEval_falsum A ∅ ∅ ∅

/-- A native model of the given axioms and explicit soundness of the
given rules rule out any internally finite proof of falsum. -/
theorem internalSetRuleConsistent_of_model {A T R : V}
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    InternalSetRuleConsistent T R := by
  intro h
  exact not_internalSetSatisfies_falsum A (h.sound hT hR)

end LO.FirstOrder.SetTheory

