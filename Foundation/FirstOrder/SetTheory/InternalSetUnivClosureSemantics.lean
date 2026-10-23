module

public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationContext
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosure
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private instance fixedFreeEval_definable (A X ε : V) :
    ℒₛₑₜ-relation[V] (fun v p ↦ InternalSetEval A X ε v p) :=
  Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const ε) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Extend one native assignment by a single default value. This is
bounded Separation on Y × A, not a choice of extensions for a family. -/
theorem exists_internalSetAssignment_extension {A X Y ε : V}
    (hXY : X ⊆ Y) (hε : ε ∈ A ^ X) (hA : IsNonempty A) :
    ∃ ζ ∈ A ^ Y, ∀ i ∈ X, ζ ‘ i = ε ‘ i := by
  obtain ⟨a,ha⟩ := hA
  let ζ := {r ∈ Y ×ˢ A;
    (kpair.π₁ r ∈ X ∧ kpair.π₂ r = ε ‘ (kpair.π₁ r)) ∨
    (kpair.π₁ r ∉ X ∧ kpair.π₂ r = a)}
  have hspec (i y : V) : ⟨i,y⟩ₖ ∈ ζ ↔ i ∈ Y ∧ y ∈ A ∧
      ((i ∈ X ∧ y = ε ‘ i) ∨ (i ∉ X ∧ y = a)) := by
    simp only [ζ,mem_sep_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]
  have hζ : ζ ∈ A ^ Y := by
    apply mem_function.intro sep_subset
    intro i hi
    by_cases hiX : i ∈ X
    · have hy := range_subset_of_mem_function hε _ (value_mem_range hε hiX)
      refine ⟨ε ‘ i,(hspec _ _).mpr ⟨hi,hy,.inl ⟨hiX,rfl⟩⟩,?_⟩
      intro y hy
      rcases (hspec _ _).mp hy |>.2.2 with h | h
      · exact h.2
      · exact (h.1 hiX).elim
    · refine ⟨a,(hspec _ _).mpr ⟨hi,ha,.inr ⟨hiX,rfl⟩⟩,?_⟩
      intro y hy
      rcases (hspec _ _).mp hy |>.2.2 with h | h
      · exact (hiX h.1).elim
      · exact h.2
  refine ⟨ζ,hζ,?_⟩
  intro i hi
  exact value_eq_of_kpair_mem hζ ((hspec _ _).mpr
    ⟨hXY i hi,range_subset_of_mem_function hε _ (value_mem_range hε hi),.inl ⟨hi,rfl⟩⟩)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Evaluating the native free-to-bound closure map gives precisely the
bound assignment, even at an internally nonstandard finite length. -/
theorem internalSetSubstitutionValues_freeClosureMap {A k v : V}
    (hv : IsInternalAssignment A k v) :
    internalSetSubstitutionValues A (∅ : V) v (internalSetFreeClosureMap k) = v := by
  have hf := internalSetFreeClosureMap_mem_function hv.1
  have he := (IsInternalAssignment.empty A).2
  have hResult := internalSetSubstitutionValues_mem_function hf he hv
  letI := hv.isFunction
  apply function_ext hResult hv.2
  intro i hi y _hy hiy
  apply (IsFunction.value_eq_iff_kpair_mem (hv.domain_eq.symm ▸ hi)).mp
  have hRead : (internalSetSubstitutionValues A (∅ : V) v
      (internalSetFreeClosureMap k)) ‘ i = v ‘ i := by
    rw [internalSetSubstitutionValues_value hf he hv hi,
      internalSetFreeClosureMap_value hi,internalSetTermValue_bvar]
  exact hRead.symm.trans (value_eq_of_kpair_mem hResult hiy)

/-- Uniform truth of a native formula under all its bound assignments
implies truth of its native universal closure. The number of binders is
handled by definable native induction, not external iteration. -/
theorem internalSetEval_allClosure_intro {A X ε k p : V}
    (hp : IsInternalSetFormula X k p)
    (hValid : ∀ v, IsInternalAssignment A k v → InternalSetEval A X ε v p) :
    InternalSetEval A X ε (∅ : V) (internalSetAllClosure p k) := by
  have hAll : ∀ k ∈ (ω : V), ∀ p, IsInternalSetFormula X k p →
      (∀ v, IsInternalAssignment A k v → InternalSetEval A X ε v p) →
      InternalSetEval A X ε (∅ : V) (internalSetAllClosure p k) := by
    apply naturalNumber_induction
      (P := fun k ↦ ∀ p, IsInternalSetFormula X k p →
        (∀ v, IsInternalAssignment A k v → InternalSetEval A X ε v p) →
        InternalSetEval A X ε (∅ : V) (internalSetAllClosure p k)) (by definability)
    · intro q _hq hqValid
      rw [internalSetAllClosure_zero]
      exact hqValid ∅ (IsInternalAssignment.empty A)
    · intro n hn ih q hq hqValid
      rw [internalSetAllClosure_succ_commute q hn]
      apply ih (internalSetAll q) (isInternalSetFormula_all_iff.mpr ⟨hn,hq⟩)
      intro v hv
      apply (internalSetEval_all hv hq).mpr
      intro a ha
      exact hqValid _ (hv.prepend ha)
  exact hAll k hp.context_mem_omega p hp hValid

/-- A native universal closure is satisfied whenever its open body is
valid under every native omega assignment. The least free bound is an
internal natural, and no formula or assignment is externally enumerated. -/
theorem IsInternalSetUnivClosure.satisfies_of_open_valid {A q p : V}
    (hq : IsInternalSetUnivClosure q p) (hA : IsNonempty A)
    (hValid : ∀ ε ∈ A ^ (ω : V), InternalSetEval A (ω : V) ε (∅ : V) p) :
    internalSetSatisfies A q := by
  obtain ⟨k,hk,rfl⟩ := hq
  apply internalSetEval_allClosure_intro (hk.2.1.freeClosureBody hk.1)
  intro v hv
  change InternalSetEval A (∅ : V) (∅ : V) v
    (internalSetSubst ∅ k ∅ (internalSetFreeClosureMap k) p)
  rw [internalSetEval_subst hk.2.1 hk.1
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) k)).2
    (internalSetFreeClosureMap_mem_function hk.1)
    (IsInternalAssignment.empty A).2 hv,
    internalSetSubstitutionValues_freeClosureMap hv]
  have hEmpty : internalSetSubstitutionValues A (∅ : V) v (∅ : V) = ∅ := by
    ext r
    simp [internalSetSubstitutionValues]
  rw [hEmpty]
  have hSub : k ⊆ (ω : V) := fun i hi ↦ IsOrdinal.ω.transitive k hk.1 i hi
  obtain ⟨ζ,hζ,hAgree⟩ := exists_internalSetAssignment_extension hSub hv.2 hA
  exact (internalSetEval_mono_free hk.2.1 hSub (IsInternalAssignment.empty A)
    (fun i hi ↦ (hAgree i hi).symm)).mpr (hValid ζ hζ)

end LO.FirstOrder.SetTheory
