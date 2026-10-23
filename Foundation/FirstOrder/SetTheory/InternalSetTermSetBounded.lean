module

public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Check the complete native term set directly. Every output element
must be a term, and each permitted variable must occur. For a nonnatural
bound context the first condition forces the output to be empty. -/
def boundedInternalSetTermsGraph (T X m : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedInternalSetTermGraph (Rew.bShift X) (Rew.bShift m) #0) ⋏
    (boundedNaturalGraph m ➝
      (membershipBall m (membershipBex (Rew.bShift T) (boundedTaggedKPairGraph 0 #0 #1)) ⋏
        membershipBall X (membershipBex (Rew.bShift T) (boundedTaggedKPairGraph 1 #0 #1))))

theorem boundedInternalSetTermsGraph_membershipBounded (T X m : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetTermsGraph T X m) :=
  .and (.ball T (boundedInternalSetTermGraph_membershipBounded _ _ _))
    ((boundedNaturalGraph_membershipBounded m).imp
      (.and (.ball m (.bex _ (boundedTaggedKPairGraph_membershipBounded _ _ _)))
        (.ball X (.bex _ (boundedTaggedKPairGraph_membershipBounded _ _ _)))))

/-- Output-first bounded graph, with argument order T,X,n. No support
or finite-name-set premise is imposed. -/
def boundedInternalSetTerms : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetTermsGraph #0 #1 #2

theorem boundedInternalSetTerms_membershipBounded : IsMembershipBounded boundedInternalSetTerms :=
  boundedInternalSetTermsGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetTermsGraph_iff (T X m : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetTermsGraph T X m) ↔
      T.valm V e ε = internalSetTerms (X.valm V e ε) (m.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedInternalSetTermsGraph T X m) ↔
      (∀ t ∈ T.valm V e ε, IsInternalSetTerm (X.valm V e ε) (m.valm V e ε) t) ∧
        (m.valm V e ε ∈ (ω : V) →
          (∀ i ∈ m.valm V e ε, ∃ t ∈ T.valm V e ε, t = internalSetBvar i) ∧
          (∀ x ∈ X.valm V e ε, ∃ t ∈ T.valm V e ε, t = internalSetFvar x)) := by
    simp [boundedInternalSetTermsGraph,eval_boundedInternalSetTermGraph_iff,
      eval_boundedNaturalGraph_iff,eval_boundedTaggedKPairGraph_iff,internalSetBvar,internalSetFvar]
  rw [hEval]
  constructor
  · rintro ⟨hAll,hCover⟩
    apply mem_ext_iff.mpr
    intro t
    constructor
    · intro ht
      exact mem_internalSetTerms.mpr (hAll t ht)
    · intro ht
      have hTerm := mem_internalSetTerms.mp ht
      rcases hTerm.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
      · obtain ⟨u,hu,heq⟩ := (hCover hTerm.1).1 i hi
        exact heq ▸ hu
      · obtain ⟨u,hu,heq⟩ := (hCover hTerm.1).2 x hx
        exact heq ▸ hu
  · intro hT
    rw [hT]
    refine ⟨fun t ht ↦ mem_internalSetTerms.mp ht,?_⟩
    intro hm
    constructor
    · intro i hi
      exact ⟨internalSetBvar i,mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr ⟨hm,hi⟩),rfl⟩
    · intro x hx
      exact ⟨internalSetFvar x,mem_internalSetTerms.mpr (isInternalSetTerm_fvar_iff.mpr ⟨hm,hx⟩),rfl⟩

@[simp] theorem eval_boundedInternalSetTerms_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerms ↔ e 0 = internalSetTerms (e 1) (e 2) :=
  eval_boundedInternalSetTermsGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetTerms.defined :
    ℒₛₑₜ-function₂[V] internalSetTerms via boundedInternalSetTerms :=
  ⟨eval_boundedInternalSetTerms_iff⟩

theorem eval_boundedInternalSetTerms_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerms ↔ V ⊧/e internalSetTerms.dfn := by
  simp

end LO.FirstOrder.SetTheory
