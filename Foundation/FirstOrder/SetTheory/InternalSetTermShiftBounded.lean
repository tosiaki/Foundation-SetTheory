module

public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.TransitiveSetCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal bounded graph for the actual total term shift, with a
supplied transitive support containing input and output. The first
projection is tested directly against zero, not assumed to be in U. -/
def boundedInternalSetTermShiftWitness : Semisentence ℒₛₑₜ 3 :=
  IsTransitive.dfn.subst ![#2] ⋏
    (Semiformula.rel Language.Set.Rel.mem ![#1,#2] ⋏
      (Semiformula.rel Language.Set.Rel.mem ![#0,#2] ⋏
        membershipBex #2 (boundedNumeralGraph 0 #0 ⋏
          membershipBex #3 (boundedPi2Graph #0 #3 ⋏ (
            (boundedPi1Graph #1 #3 ⋏
              membershipBex #4 (boundedInsertGraph #0 #1 #1 ⋏ boundedKPairGraph #3 #2 #0)) ⋎
            (∼boundedPi1Graph #1 #3 ⋏
              membershipBex #4 (boundedNumeralGraph 1 #0 ⋏ boundedKPairGraph #3 #0 #1)))))))

theorem boundedInternalSetTermShiftWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermShiftWitness :=
  .and (isTransitive_membershipBounded.subst _)
    (.and (.rel _ _) (.and (.rel _ _)
      (.bex #2 (.and (boundedNumeralGraph_membershipBounded _ _)
        (.bex #3 (.and (boundedPi2Graph_membershipBounded _ _)
          (.or (.and (boundedPi1Graph_membershipBounded _ _)
              (.bex #4 (.and (boundedInsertGraph_membershipBounded _ _ _)
                (boundedKPairGraph_membershipBounded _ _ _))))
            (.and (boundedPi1Graph_membershipBounded _ _).neg
              (.bex #4 (.and (boundedNumeralGraph_membershipBounded _ _)
                (boundedKPairGraph_membershipBounded _ _ _)))))))))))

/-- An existential bounded-matrix graph for the unchanged native shift.
The leading support existential is not a membership-bounded quantifier. -/
def internalSetTermShiftCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetTermShiftWitness.subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Direct support semantics, with no term grammar, pair shape, or
external standardness restriction on the raw input. -/
@[simp] theorem eval_boundedInternalSetTermShiftWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermShiftWitness ↔
      IsTransitive (e 2) ∧ e 1 ∈ e 2 ∧ e 0 ∈ e 2 ∧ e 0 = internalSetTermShift (e 1) := by
  classical
  have hRaw : V ⊧/e boundedInternalSetTermShiftWitness ↔
      IsTransitive (e 2) ∧ e 1 ∈ e 2 ∧ e 0 ∈ e 2 ∧ (0 : V) ∈ e 2 ∧
        kpair.π₂ (e 1) ∈ e 2 ∧
        (((0 : V) = kpair.π₁ (e 1) ∧ succ (kpair.π₂ (e 1)) ∈ e 2 ∧
          e 0 = ⟨(0 : V),succ (kpair.π₂ (e 1))⟩ₖ) ∨
        ((0 : V) ≠ kpair.π₁ (e 1) ∧ (1 : V) ∈ e 2 ∧
          e 0 = ⟨(1 : V),kpair.π₂ (e 1)⟩ₖ)) := by
    simp [boundedInternalSetTermShiftWitness,eval_boundedNumeralGraph_iff,
      eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
      eval_boundedInsertGraph_iff,eval_boundedKPairGraph_iff,SetTheory.succ]
    simp [standardStructure]
  rw [hRaw]
  constructor
  · rintro ⟨hU,ht,hy,_h0,_hb,hCase⟩
    refine ⟨hU,ht,hy,?_⟩
    rcases hCase with ⟨hTag,_hs,heq⟩ | ⟨hTag,_h1,heq⟩
    · simpa only [internalSetTermShift,hTag.symm,if_pos,internalSetBvar] using heq
    · simpa only [internalSetTermShift,Ne.symm hTag,if_neg,internalSetFvar] using heq
  · rintro ⟨hU,ht,hy,heq⟩
    have hParts {a b : V} (hab : ⟨a,b⟩ₖ ∈ e 2) : a ∈ e 2 ∧ b ∈ e 2 :=
      kpair_components_mem_of_mem_transitive
        (U := fun z : V ↦ z ∈ e 2) (fun a ha b hb ↦ hU.transitive a ha b hb) hab
    by_cases hTag : kpair.π₁ (e 1) = (0 : V)
    · have hyPair : e 0 = ⟨(0 : V),succ (kpair.π₂ (e 1))⟩ₖ := by
        simpa only [internalSetTermShift,hTag,if_pos,internalSetBvar] using heq
      have hMem := hParts (hyPair ▸ hy)
      exact ⟨hU,ht,hy,hMem.1,hU.transitive _ hMem.2 _ (mem_succ_self _),
        Or.inl ⟨hTag.symm,hMem.2,hyPair⟩⟩
    · have hyPair : e 0 = ⟨(1 : V),kpair.π₂ (e 1)⟩ₖ := by
        simpa only [internalSetTermShift,hTag,if_neg,internalSetFvar] using heq
      have hMem := hParts (hyPair ▸ hy)
      exact ⟨hU,ht,hy,hU.transitive _ hMem.1 _ zero_mem_one,hMem.2,
        Or.inr ⟨Ne.symm hTag,hMem.1,hyPair⟩⟩

theorem boundedInternalSetTermShiftWitness_sound {y t U : V}
    (h : V ⊧/![y,t,U] boundedInternalSetTermShiftWitness) : y = internalSetTermShift t :=
  ((eval_boundedInternalSetTermShiftWitness_iff _).mp h).2.2.2

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetTermShift_mem_cumulativeHierarchy_omega {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetTermShift t ∈ cumulativeHierarchy (ω : V) := by
  classical
  have hPayload := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  unfold internalSetTermShift
  split_ifs
  · exact internalSetBvar_mem_cumulativeHierarchy_omega
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hPayload hPayload)
  · exact internalSetFvar_mem_cumulativeHierarchy_omega hPayload

/-- Every raw native input has a transitive support. No finite or HF
claim is made about this support without the separate HF-input premise. -/
theorem exists_boundedInternalSetTermShiftWitness (t : V) :
    ∃ U, V ⊧/![internalSetTermShift t,t,U] boundedInternalSetTermShiftWitness := by
  obtain ⟨α,hα,hPair⟩ := exists_mem_cumulativeHierarchy ({t,internalSetTermShift t} : V)
  have hU := cumulativeHierarchy_isTransitive hα
  refine ⟨cumulativeHierarchy α,(eval_boundedInternalSetTermShiftWitness_iff _).mpr ?_⟩
  exact ⟨hU,hU.transitive _ hPair t (by simp),
    hU.transitive _ hPair _ (by simp),rfl⟩

theorem exists_hf_boundedInternalSetTermShiftWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermShift t,t,U] boundedInternalSetTermShiftWitness := by
  obtain ⟨α,hα,htα,hyα⟩ := isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage
    ht (internalSetTermShift_mem_cumulativeHierarchy_omega ht)
  refine ⟨cumulativeHierarchy α,cumulativeHierarchy_mem_of_mem IsOrdinal.ω hα,
    (eval_boundedInternalSetTermShiftWitness_iff _).mpr ?_⟩
  exact ⟨cumulativeHierarchy_isTransitive (IsOrdinal.nat hα),htα,hyα,rfl⟩

theorem internalSetTermShift_eq_iff_bounded_certificate (t y : V) :
    y = internalSetTermShift t ↔ ∃ U, V ⊧/![y,t,U] boundedInternalSetTermShiftWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetTermShiftWitness t
  · rintro ⟨U,h⟩
    exact boundedInternalSetTermShiftWitness_sound h

theorem internalSetTermShift_eq_iff_hf_bounded_certificate {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetTermShift t ↔ ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,t,U] boundedInternalSetTermShiftWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTermShiftWitness ht
  · rintro ⟨U,_hU,h⟩
    exact boundedInternalSetTermShiftWitness_sound h

theorem eval_internalSetTermShift_dfn_iff_bounded_certificate {t y : V} :
    V ⊧/![y,t] internalSetTermShift.dfn ↔
      ∃ U, V ⊧/![y,t,U] boundedInternalSetTermShiftWitness := by
  simpa using internalSetTermShift_eq_iff_bounded_certificate t y

theorem eval_internalSetTermShift_dfn_iff_hf_bounded_certificate {t y : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,t] internalSetTermShift.dfn ↔ ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,t,U] boundedInternalSetTermShiftWitness := by
  simpa using internalSetTermShift_eq_iff_hf_bounded_certificate ht y

@[simp] theorem eval_internalSetTermShiftCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetTermShiftCertificateGraph ↔ e 0 = internalSetTermShift (e 1) := by
  have hEval : V ⊧/e internalSetTermShiftCertificateGraph ↔
      ∃ U, V ⊧/![e 0,e 1,U] boundedInternalSetTermShiftWitness := by
    simp [internalSetTermShiftCertificateGraph]
  rw [hEval]
  exact (internalSetTermShift_eq_iff_bounded_certificate _ _).symm

instance internalSetTermShiftCertificateGraph.defined :
    ℒₛₑₜ-function₁[V] internalSetTermShift via internalSetTermShiftCertificateGraph :=
  ⟨eval_internalSetTermShiftCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory
