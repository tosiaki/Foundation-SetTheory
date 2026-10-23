module

public import Foundation.FirstOrder.SetTheory.InternalSetNegationBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Output,input,common container. All eight auxiliaries of the unchanged
negation checker are membership-bounded by W; W need not be HF. -/
def boundedInternalSetNegContainerWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetNegWitness.subst ![#8,#9,#7,#6,#5,#4,#3,#2,#1,#0]))))))))

theorem boundedInternalSetNegContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetNegContainerWitness :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (boundedInternalSetNegWitness_membershipBounded.subst _))))))))

/-- Only the outer support is an unrestricted existential; this defines
the old operation on HF inputs, not the total raw operation off that domain. -/
def internalSetNegContainerCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetNegContainerWitness.subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V]

@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetNegContainerWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetNegContainerWitness ↔
      ∃ U ∈ e 2, ∃ A ∈ e 2, ∃ B ∈ e 2, ∃ f ∈ e 2,
        ∃ c ∈ e 2, ∃ D ∈ e 2, ∃ E ∈ e 2, ∃ g ∈ e 2,
          V ⊧/![e 0,e 1,U,A,B,f,c,D,E,g] boundedInternalSetNegWitness := by
  simp [-Defined.eval_iff,boundedInternalSetNegContainerWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetNegContainerWitness_mono_support {y p W C : V}
    (hWC : W ⊆ C) (h : V ⊧/![y,p,W] boundedInternalSetNegContainerWitness) :
    V ⊧/![y,p,C] boundedInternalSetNegContainerWitness := by
  obtain ⟨U,hU,A,hA,B,hB,f,hf,c,hc,D,hD,E,hE,g,hg,hBody⟩ :=
    (eval_boundedInternalSetNegContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetNegContainerWitness_iff _).mpr
    ⟨U,hWC _ hU,A,hWC _ hA,B,hWC _ hB,f,hWC _ hf,c,hWC _ hc,
      D,hWC _ hD,E,hWC _ hE,g,hWC _ hg,hBody⟩

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetNegContainerWitness_sound {y p W : V}
    (h : V ⊧/![y,p,W] boundedInternalSetNegContainerWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p := by
  obtain ⟨_U,_hU,_A,_hA,_B,_hB,_f,_hf,_c,_hc,_D,_hD,_E,_hE,_g,_hg,hBody⟩ :=
    (eval_boundedInternalSetNegContainerWitness_iff _).mp h
  exact boundedInternalSetNegWitness_sound hBody

/-- Eight actual HF auxiliaries fit in one HF support. This is independent
of any external standardness or formula-grammar assumption on the input. -/
theorem exists_hf_boundedInternalSetNegContainerWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetNeg p,p,W] boundedInternalSetNegContainerWitness := by
  obtain ⟨U,hU,A,hA,B,hB,f,hf,c,hc,D,hD,E,hE,g,hg,hAccept⟩ :=
    exists_hf_boundedInternalSetNegWitness hp
  let values : Fin 8 → V := ![U,A,B,f,c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hU,hA,hB,hf,hc,hD,hE,hg,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 8) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨W,hW,(eval_boundedInternalSetNegContainerWitness_iff _).mpr
    ⟨U,hMem 0,A,hMem 1,B,hMem 2,f,hMem 3,c,hMem 4,D,hMem 5,E,hMem 6,g,hMem 7,hAccept⟩⟩

theorem internalSetNeg_eq_iff_hf_container_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    y = internalSetNeg p ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,p,W] boundedInternalSetNegContainerWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetNegContainerWitness hp
  · rintro ⟨_W,_hW,hAccept⟩
    exact (boundedInternalSetNegContainerWitness_sound hAccept).2

@[simp] theorem eval_internalSetNegContainerCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetNegContainerCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetNeg (e 1) := by
  have hEval : V ⊧/e internalSetNegContainerCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,W] boundedInternalSetNegContainerWitness := by
    simp [internalSetNegContainerCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨_W,hAccept⟩
    exact boundedInternalSetNegContainerWitness_sound hAccept
  · rintro ⟨hp,hy⟩
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetNegContainerWitness hp
    exact ⟨W,hy.symm ▸ hAccept⟩

instance internalSetNegContainerCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p)
      via internalSetNegContainerCertificateGraph :=
  ⟨eval_internalSetNegContainerCertificateGraph_iff⟩

theorem eval_internalSetNegContainerCertificateGraph_iff_original {y p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetNegContainerCertificateGraph ↔ V ⊧/![y,p] internalSetNeg.dfn := by
  simp [hp]

theorem eval_internalSetNegContainerCertificateGraph_iff_eight_auxiliaries (e : Fin 2 → V) :
    V ⊧/e internalSetNegContainerCertificateGraph ↔ V ⊧/e internalSetNegCertificateGraph := by simp

end LO.FirstOrder.SetTheory
