module

public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.InternalSetTerms

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed finite tag can be witnessed inside a member of the encoded
pair itself. This direct bounded graph needs no auxiliary carrier,
transitivity, hereditary finiteness, or well-formedness hypothesis. -/
def boundedTaggedKPairGraph (k : ℕ) (t i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex t (membershipBex #0
    (boundedNumeralGraph k #0 ⋏
      boundedKPairGraph (Rew.bShift (Rew.bShift t)) #0 (Rew.bShift (Rew.bShift i))))

theorem boundedTaggedKPairGraph_membershipBounded (k : ℕ)
    (t i : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedTaggedKPairGraph k t i) :=
  .bex t (.bex #0
    (.and (boundedNumeralGraph_membershipBounded _ _) (boundedKPairGraph_membershipBounded _ _ _)))

/-- The exact native term grammar. Context finiteness is checked by the
bounded natural predicate; variable payloads are bounded by n or X.
The name set X can be infinite, and native n need not be externally standard. -/
def boundedInternalSetTermGraph (X m t : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedNaturalGraph m ⋏
    (membershipBex m (boundedTaggedKPairGraph 0 (Rew.bShift t) #0) ⋎
      membershipBex X (boundedTaggedKPairGraph 1 (Rew.bShift t) #0))

theorem boundedInternalSetTermGraph_membershipBounded (X m t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetTermGraph X m t) :=
  .and (boundedNaturalGraph_membershipBounded m)
    (.or (.bex m (boundedTaggedKPairGraph_membershipBounded _ _ _))
      (.bex X (boundedTaggedKPairGraph_membershipBounded _ _ _)))

/-- The fixed parameter-free predicate has argument order X,n,t, matching
the old grammar formula. It is a new literal bounded formula, not a
boundedness declaration for the old formula-as-function definition. -/
def boundedInternalSetTerm : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetTermGraph #0 #1 #2

theorem boundedInternalSetTerm_membershipBounded : IsMembershipBounded boundedInternalSetTerm :=
  boundedInternalSetTermGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedTaggedKPairGraph_iff (k : ℕ) (t i : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedTaggedKPairGraph k t i) ↔
      t.valm V e ε = ⟨(k : V),i.valm V e ε⟩ₖ := by
  have hEval : Semiformula.Evalm V e ε (boundedTaggedKPairGraph k t i) ↔
      ∃ v ∈ t.valm V e ε, ∃ z ∈ v,
        z = (k : V) ∧ t.valm V e ε = ⟨z,i.valm V e ε⟩ₖ := by
    simp [boundedTaggedKPairGraph,eval_boundedNumeralGraph_iff,eval_boundedKPairGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨v,_hv,z,_hz,rfl,ht⟩
    exact ht
  · intro ht
    refine ⟨{(k : V)},?_,(k : V),by simp,rfl,ht⟩
    simp [ht,kpair]

theorem eval_boundedInternalSetTermGraph_iff (X m t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetTermGraph X m t) ↔
      IsInternalSetTerm (X.valm V e ε) (m.valm V e ε) (t.valm V e ε) := by
  simp [boundedInternalSetTermGraph,eval_boundedNaturalGraph_iff,
    eval_boundedTaggedKPairGraph_iff,IsInternalSetTerm,internalSetBvar,internalSetFvar]

@[simp] theorem eval_boundedInternalSetTerm_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerm ↔ IsInternalSetTerm (e 0) (e 1) (e 2) :=
  eval_boundedInternalSetTermGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetTerm.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTerm via boundedInternalSetTerm :=
  ⟨eval_boundedInternalSetTerm_iff⟩

theorem eval_boundedInternalSetTerm_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerm ↔ V ⊧/e IsInternalSetTerm.dfn := by
  simp

end LO.FirstOrder.SetTheory

