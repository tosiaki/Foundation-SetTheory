module

public import Foundation.FirstOrder.SetTheory.InternalSetSchemaEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosureSemantics
public import Foundation.FirstOrder.SetTheory.InaccessibleRankBounds
public import Foundation.FirstOrder.SetTheory.RankStageReplacement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native Replacement in a transitive carrier closed under images of its
members. The defining relation is the uniform native evaluator, with the
formula code and the full free-parameter assignment as set parameters.
Neither the native formula nor its free support is assumed standard. -/
theorem internalSetEval_replacementMatrix_of_transitive_image_closure {A ε p : V}
    (hA : IsTransitive A)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A)
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetReplacementMatrix p) := by
  apply (internalSetEval_replacementMatrix hp hε).mpr
  intro hUnique X hX
  let R (x y : V) : Prop := y ∈ A ∧
    InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p
  have hTuple : ℒₛₑₜ-function₂[V]
      (fun x y ↦ quoteInternalAssignment A ![x,y]) := by
    change ℒₛₑₜ-function₂[V] (fun x y ↦
      assignmentPrepend A (1 : V) x (assignmentPrepend A (0 : V) y ∅))
    exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.const A)
      (Language.DefinableFunction.const (1 : V))
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₄.comp (F := assignmentPrepend)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (0 : V))
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.const (∅ : V)))
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    apply Language.Definable.and
    · definability
    · exact Language.DefinableRel₅.comp (P := InternalSetEval)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (ω : V))
        (Language.DefinableFunction.const ε) hTuple
        (Language.DefinableFunction.const p)
  have hRUnique : ∀ x ∈ X, ∃! y : V, R x y := by
    intro x hx
    obtain ⟨y, hy, hP, hU⟩ := hUnique x (hA.transitive _ hX _ hx)
    exact ⟨y, ⟨hy,hP⟩, fun z hz ↦ hU z hz.1 hz.2⟩
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hRUnique
  letI := hf
  have hRange : range f ⊆ A := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    have hx : x ∈ X := by
      rw [← hDomain]
      exact mem_domain_of_kpair_mem hxy
    exact ((hGraph x hx y).mp hxy).1
  have hfA : f ∈ A ^ X := by
    simpa only [hDomain] using
      mem_function_of_mem_function_of_subset (IsFunction.mem_function f) hRange
  refine ⟨range f, hImage X hX f hfA, ?_⟩
  intro y hy
  constructor
  · intro hyRange
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hyRange
    have hx : x ∈ X := by
      rw [← hDomain]
      exact mem_domain_of_kpair_mem hxy
    exact ⟨x, hA.transitive _ hX _ hx, hx, ((hGraph x hx y).mp hxy).2⟩
  · rintro ⟨x, _hxA, hx, hP⟩
    exact mem_range_iff.mpr ⟨x, (hGraph x hx y).mpr ⟨hy,hP⟩⟩

/-- Every native Replacement matrix holds in an inaccessible rank stage,
for every valid full native free assignment. Smallness of stage members
and regularity supply the image bound, in ZF without choice. -/
theorem IsInaccessible.internalSetEval_replacementMatrix_cumulativeHierarchy {κ ε p : V}
    (hκ : IsInaccessible κ) (hp : IsInternalSetFormula (ω : V) (2 : V) p)
    (hε : ε ∈ (cumulativeHierarchy κ) ^ (ω : V)) :
    InternalSetEval (cumulativeHierarchy κ) (ω : V) ε ∅
      (internalSetReplacementMatrix p) := by
  apply internalSetEval_replacementMatrix_of_transitive_image_closure
    hκ.isLimitOrdinal.transitive_cumulativeHierarchy _ hp hε
  intro X hX f hf
  exact hκ.2.1.range_mem_cumulativeHierarchy_of_cardLT hκ.isLimitOrdinal
    (hκ.mem_cumulativeHierarchy_cardLT hX) hf

/-- Native universal closures of Replacement matrices are true in every
nonempty transitive carrier with native image closure. The closure may
bind an internally nonstandard number of free parameters. -/
theorem internalSetSatisfies_replacementAxiom_of_transitive_image_closure {A q : V}
    (hA : IsTransitive A) (hNonempty : IsNonempty A)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A)
    (hq : IsInternalSetReplacementAxiom q) : internalSetSatisfies A q := by
  obtain ⟨p,hp,hClosure⟩ := hq
  apply hClosure.satisfies_of_open_valid hNonempty
  intro ε hε
  exact internalSetEval_replacementMatrix_of_transitive_image_closure hA hImage hp hε

/-- An inaccessible rank stage satisfies every native Replacement axiom,
not just quotations of fixed external schema instances. No axiom of
choice, formula decoding, or external finite-support enumeration is used. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_replacementAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hq : IsInternalSetReplacementAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q := by
  obtain ⟨p,hp,hClosure⟩ := hq
  exact hClosure.satisfies_of_open_valid hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (fun _ hε ↦ hκ.internalSetEval_replacementMatrix_cumulativeHierarchy hp hε)

end LO.FirstOrder.SetTheory
