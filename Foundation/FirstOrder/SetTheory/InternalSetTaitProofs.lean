module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRules

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native finite sequence of open sequents, checked by the concrete
Tait rules. The proof domain may be any internal natural number. -/
def IsInternalSetTaitDerivation (T d : V) : Prop :=
  IsFunction d ∧ domain d ∈ (ω : V) ∧
    ∀ i ∈ domain d, IsInternalSetTaitRule T (internalSetProofPrefix d i) (d ‘ i)

instance IsInternalSetTaitDerivation.definable :
    ℒₛₑₜ-relation[V] IsInternalSetTaitDerivation := by
  unfold IsInternalSetTaitDerivation
  definability

def InternalSetTaitProvable (T Γ : V) : Prop :=
  ∃ d, IsInternalSetTaitDerivation T d ∧ Γ ∈ range d

instance InternalSetTaitProvable.definable : ℒₛₑₜ-relation[V] InternalSetTaitProvable := by
  unfold InternalSetTaitProvable
  definability

/-- Consistency means that the empty sequent has no native finite proof.
No assertion identifying T with all native ZF schema instances is made. -/
def InternalSetTaitConsistent (T : V) : Prop :=
  ¬ InternalSetTaitProvable T (∅ : V)

instance InternalSetTaitConsistent.definable : ℒₛₑₜ-predicate[V] InternalSetTaitConsistent := by
  unfold InternalSetTaitConsistent
  definability

theorem IsInternalSetTaitDerivation.isFunction {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : IsFunction d := hd.1

theorem IsInternalSetTaitDerivation.domain_mem_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : domain d ∈ (ω : V) := hd.2.1

theorem IsInternalSetTaitDerivation.step {T d i : V}
    (hd : IsInternalSetTaitDerivation T d) (hi : i ∈ domain d) :
    IsInternalSetTaitRule T (internalSetProofPrefix d i) (d ‘ i) := hd.2.2 i hi

theorem IsInternalSetTaitDerivation.sequents {T d Γ : V}
    (hd : IsInternalSetTaitDerivation T d) (hΓ : Γ ∈ range d) :
    IsInternalSetSequent Γ := by
  obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
  have heq := value_eq_of_kpair_mem hd.1.mem_function hiΓ
  exact heq ▸ (hd.step (mem_domain_of_kpair_mem hiΓ)).sequent

theorem isInternalSetTaitDerivation_empty (T : V) :
    IsInternalSetTaitDerivation T (∅ : V) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_empty, zero_def] using (zero_mem_ω (V := V))
  · intro i hi
    exact (not_mem_empty (by simpa only [domain_empty] using hi)).elim

/-- Native omega induction gives soundness at every proof line. This
does not induct externally on an allegedly finite proof certificate. -/
theorem IsInternalSetTaitDerivation.sound_at {A T d : V}
    (hd : IsInternalSetTaitDerivation T d)
    (hT : InternalSetOpenModelsTheory A T) :
    ∀ i ∈ domain d, InternalSetSequentValid A (d ‘ i) := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ domain d, i ∈ n →
      InternalSetSequentValid A (d ‘ i) := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ i ∈ domain d, i ∈ n → InternalSetSequentValid A (d ‘ i))
      (by definability)
    · intro i _ hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n _hn ih i hi hiSucc
      rcases mem_succ_iff.mp hiSucc with rfl | hiN
      · apply (hd.step hi).sound hT
        intro Γ hΓ
        obtain ⟨j, hjΓ⟩ := mem_range_iff.mp hΓ
        obtain ⟨hjD, hjN⟩ := kpair_mem_restrict_iff.mp hjΓ
        have ht := ih j (mem_domain_of_kpair_mem hjD) hjN
        exact (value_eq_of_kpair_mem hd.1.mem_function hjD) ▸ ht
      · exact ih i hi hiN
  intro i hi
  exact hAll (domain d) hd.domain_mem_omega i hi hi

theorem IsInternalSetTaitDerivation.sound {A T d Γ : V}
    (hd : IsInternalSetTaitDerivation T d)
    (hT : InternalSetOpenModelsTheory A T) (hΓ : Γ ∈ range d) :
    InternalSetSequentValid A Γ := by
  obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
  exact (value_eq_of_kpair_mem hd.1.mem_function hiΓ) ▸
    hd.sound_at hT i (mem_domain_of_kpair_mem hiΓ)

theorem InternalSetTaitProvable.sequent {T Γ : V}
    (h : InternalSetTaitProvable T Γ) : IsInternalSetSequent Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  exact hd.sequents hΓ

theorem InternalSetTaitProvable.sound {A T Γ : V}
    (h : InternalSetTaitProvable T Γ) (hT : InternalSetOpenModelsTheory A T) :
    InternalSetSequentValid A Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  exact hd.sound hT hΓ

/-- A nonempty native model of the supplied open theory rules out every
internally finite Tait proof of the empty sequent. -/
theorem internalSetTaitConsistent_of_model {A T : V}
    (hA : IsNonempty A) (hT : InternalSetOpenModelsTheory A T) :
    InternalSetTaitConsistent T :=
  fun h ↦ not_internalSetSequentValid_empty hA (h.sound hT)

end LO.FirstOrder.SetTheory

