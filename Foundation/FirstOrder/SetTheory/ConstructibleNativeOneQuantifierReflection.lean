module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeBoundedSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetNegationSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Prepend without having to choose a transitive witnessing carrier. -/
noncomputable def internalSetIntrinsicPrepend (w v : V) : V :=
  assignmentPrepend (insert w (range v)) (domain v) w v

instance internalSetIntrinsicPrepend.definable : ℒₛₑₜ-function₂[V] internalSetIntrinsicPrepend := by
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := insert) (.projection 0)
      (Language.DefinableFunction₁.comp (F := range) (.projection 1)))
    (Language.DefinableFunction₁.comp (F := domain) (.projection 1)) (.projection 0) (.projection 1)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetIntrinsicPrepend_eq {A n v w : V} (hv : IsInternalAssignment A n v) (hw : w ∈ A) :
    internalSetIntrinsicPrepend w v = assignmentPrepend A n w v := by
  have hsub : insert w (range v) ⊆ A := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact hw
    · exact range_subset_of_mem_function hv.2 z h
  have hv' : IsInternalAssignment (insert w (range v)) n v :=
    ⟨hv.1,mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hv.2)
      (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  simpa only [internalSetIntrinsicPrepend,hv.domain_eq] using
    (assignmentPrepend_eq_of_subset hv' (mem_insert.mpr (.inl rfl)) hsub).symm

/-- Agreement for one unbounded binder above a bounded native body. All
remaining parameters are supplied by a native finite tuple v and the
specified free assignment E. Both polarities use the same stage. -/
def ReflectsNativeBoundedQuantifiers (A X E v p : V) : Prop :=
  (InternalSetEval A X E v (internalSetExs p) ↔ ∃ w : V, IsConstructible w ∧
    InternalSetBoundedTruth X E (internalSetIntrinsicPrepend w v) p) ∧
  (InternalSetEval A X E v (internalSetAll p) ↔ ∀ w : V, IsConstructible w →
    InternalSetBoundedTruth X E (internalSetIntrinsicPrepend w v) p)

private def boundedWitnessTest (X i v w : V) : Prop :=
  kpair.π₁ i = (0 : V) ↔ InternalSetBoundedTruth X (kpair.π₂ (kpair.π₂ i))
    (internalSetIntrinsicPrepend w v) (kpair.π₁ (kpair.π₂ i))

private theorem boundedWitnessTest_definable (X : V) : ℒₛₑₜ-relation₃[V] (boundedWitnessTest X) := by
  unfold boundedWitnessTest
  apply Language.Definable.biconditional
  · definability
  · exact Language.DefinableRel₄.comp (P := InternalSetBoundedTruth) (.const X)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 0)))
      (Language.DefinableFunction₂.comp (F := internalSetIntrinsicPrepend) (.projection 2) (.projection 1))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 0)))

/-- Arbitrarily late common limit stages reflect all indicated native
Σ₁ and Π₁ tests. Formula bodies, bound contexts, and assignments need not
be standard. The indexed sets of formulas and free environments are
arbitrary; every native finite tuple of stage elements is allowed. -/
theorem exists_constructibleHierarchy_native_bounded_quantifier_reflection
    (X P Es : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ p ∈ P, ∀ ε ∈ Es, ∀ n v : V,
      IsInternalBoundedFormula X (succ n) p → ε ∈ constructibleHierarchy δ ^ X →
      IsInternalAssignment (constructibleHierarchy δ) n v →
        ReflectsNativeBoundedQuantifiers (constructibleHierarchy δ) X ε v p := by
  let I := (2 : V) ×ˢ (P ×ˢ Es)
  obtain ⟨δ,hδ,hβδ,_,hClosed⟩ := constructibleHierarchy_isContinuousTransitiveChain.exists_family_witness_closed_limit
    constructibleHierarchy.definable (boundedWitnessTest X) (boundedWitnessTest_definable X)
    I hβ (subset_refl _)
  refine ⟨δ,hδ,hβδ,?_⟩
  intro p hp ε hε n v hform hεA hv
  let A := constructibleHierarchy δ
  have hi {j : V} (hj : j ∈ (2 : V)) : ⟨j,⟨p,ε⟩ₖ⟩ₖ ∈ I :=
    kpair_mem_iff.mpr ⟨hj,kpair_mem_iff.mpr ⟨hp,hε⟩⟩
  let Q := fun w : V ↦ InternalSetBoundedTruth X ε (internalSetIntrinsicPrepend w v) p
  have hEval (w : V) (hw : w ∈ A) :
      Q w ↔ InternalSetEval A X ε (assignmentPrepend A n w v) p := by
    dsimp only [Q]
    rw [internalSetIntrinsicPrepend_eq hv hw]
    exact hform.boundedTruth_iff_eval (constructibleHierarchy_isTransitive hδ.1) hεA (hv.prepend hw)
  have hFind {j : V} (hj : j ∈ (2 : V)) (hEx : ∃ w : V, IsConstructible w ∧ (j = 0 ↔ Q w)) :
      ∃ w ∈ A, j = 0 ↔ Q w := by
    have h := hClosed _ (hi hj) v hv.mem_internalFiniteAssignments
    obtain ⟨w,hw,hL,hQ⟩ := h (by
      obtain ⟨w,hL,hQ⟩ := hEx
      exact ⟨w,hL,by simpa only [boundedWitnessTest,kpair.π₁_kpair,kpair.π₂_kpair] using hQ⟩)
    exact ⟨w,hw,by simpa only [boundedWitnessTest,kpair.π₁_kpair,kpair.π₂_kpair] using hQ⟩
  unfold ReflectsNativeBoundedQuantifiers
  rw [internalSetEval_exs hv hform.formula,internalSetEval_all hv hform.formula]
  constructor
  · constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨w,isConstructible_of_mem_constructibleHierarchy hδ.1 hw,(hEval w hw).mpr he⟩
    · rintro ⟨w,hw,he⟩
      obtain ⟨u,hu,h⟩ := hFind (j := 0) (by simp) ⟨w,hw,iff_of_true rfl he⟩
      exact ⟨u,hu,(hEval u hu).mp (h.mp rfl)⟩
  · constructor
    · intro h w hw
      by_contra hnot
      obtain ⟨u,hu,hne⟩ := hFind (j := 1) (by simp) ⟨w,hw,iff_of_false one_ne_zero hnot⟩
      exact one_ne_zero (hne.mpr ((hEval u hu).mpr (h u hu)))
    · intro h w hw
      exact (hEval w hw).mp (h w (isConstructible_of_mem_constructibleHierarchy hδ.1 hw))

/-- No designated list of formulas, parameters, or arities: the common
stage reflects every one-quantifier test on every native finite tuple. -/
theorem exists_constructibleHierarchy_reflects_all_native_bounded_quantifiers {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ n v p : V,
      IsInternalAssignment (constructibleHierarchy δ) n v → IsInternalBoundedFormula (∅ : V) (succ n) p →
        ReflectsNativeBoundedQuantifiers (constructibleHierarchy δ) ∅ ∅ v p := by
  obtain ⟨δ,hδ,hβδ,h⟩ := exists_constructibleHierarchy_native_bounded_quantifier_reflection
    (∅ : V) (cumulativeHierarchy (ω : V)) ({∅} : V) hβ
  refine ⟨δ,hδ,hβδ,fun n v p hv hp ↦ ?_⟩
  exact h p (hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    ∅ (by simp) n v hp (by simp [mem_function_iff]) hv

end LO.FirstOrder.SetTheory
