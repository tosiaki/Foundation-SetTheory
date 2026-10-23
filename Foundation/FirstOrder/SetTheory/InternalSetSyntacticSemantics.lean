module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Drop the first entry of a native omega-indexed assignment. -/
noncomputable def internalSetOmegaTail (A ε : V) : V :=
  {p ∈ (ω : V) ×ˢ A; kpair.π₂ p = ε ‘ (succ (kpair.π₁ p))}

instance internalSetOmegaTail.definable : ℒₛₑₜ-function₂[V] internalSetOmegaTail := by
  have hd : ℒₛₑₜ-relation₃[V] (fun t A ε ↦ ∀ p,
      p ∈ t ↔ p ∈ (ω : V) ×ˢ A ∧ kpair.π₂ p = ε ‘ (succ (kpair.π₁ p))) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetOmegaTail, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetOmegaTail {A ε i y : V} :
    ⟨i, y⟩ₖ ∈ internalSetOmegaTail A ε ↔ i ∈ (ω : V) ∧ y ∈ A ∧ y = ε ‘ (succ i) := by
  simp only [internalSetOmegaTail, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]

theorem internalSetOmegaTail_mem_function {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetOmegaTail A ε ∈ A ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro i hi
  have hy : ε ‘ (succ i) ∈ A :=
    range_subset_of_mem_function hε _ (value_mem_range hε (ω_succ_closed hi))
  refine ⟨ε ‘ (succ i), kpair_mem_internalSetOmegaTail.mpr ⟨hi, hy, rfl⟩, ?_⟩
  intro y hy
  exact (kpair_mem_internalSetOmegaTail.mp hy).2.2

theorem internalSetOmegaTail_value {A ε i : V} (hε : ε ∈ A ^ (ω : V)) (hi : i ∈ (ω : V)) :
    (internalSetOmegaTail A ε) ‘ i = ε ‘ (succ i) :=
  value_eq_of_kpair_mem (internalSetOmegaTail_mem_function hε)
    (kpair_mem_internalSetOmegaTail.mpr ⟨hi,
      range_subset_of_mem_function hε _ (value_mem_range hε (ω_succ_closed hi)), rfl⟩)

/-- Reuse the canonical de Bruijn prepend graph, restricted to omega.
Unlike a finite prepend existence theorem, this is one definable native
operation on entire omega-indexed assignments. -/
noncomputable def internalSetOmegaPrepend (A a ε : V) : V :=
  (assignmentPrepend A (ω : V) a ε) ↾ (ω : V)

instance internalSetOmegaPrepend.definable : ℒₛₑₜ-function₃[V] internalSetOmegaPrepend := by
  unfold internalSetOmegaPrepend
  exact Language.DefinableFunction₂.comp (F := restrict)
    (Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const (ω : V))
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.const (ω : V))

@[simp] theorem kpair_mem_internalSetOmegaPrepend {A a ε i y : V} :
    ⟨i, y⟩ₖ ∈ internalSetOmegaPrepend A a ε ↔
      (i ∈ (ω : V) ∧ y ∈ A) ∧
        ((i = (0 : V) ∧ y = a) ∨ ∃ j ∈ (ω : V), i = succ j ∧ y = ε ‘ j) := by
  rw [internalSetOmegaPrepend, kpair_mem_restrict_iff, pair_mem_assignmentPrepend]
  constructor
  · rintro ⟨⟨⟨_, hy⟩, h⟩, hi⟩
    exact ⟨⟨hi, hy⟩, h⟩
  · rintro ⟨⟨hi, hy⟩, h⟩
    exact ⟨⟨⟨mem_succ_iff.mpr (Or.inr hi), hy⟩, h⟩, hi⟩

theorem internalSetOmegaPrepend_mem_function {A a ε : V}
    (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) : internalSetOmegaPrepend A a ε ∈ A ^ (ω : V) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨hPre, i, hi, y, rfl⟩ := mem_restrict_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hi, (pair_mem_assignmentPrepend.mp hPre).1.2⟩
  · intro i hi
    rcases mem_ω_eq_zero_or_eq_succ hi with rfl | ⟨j, hj, rfl⟩
    · refine ⟨a, kpair_mem_internalSetOmegaPrepend.mpr ⟨⟨zero_mem_ω, ha⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (kpair_mem_internalSetOmegaPrepend.mp hy).2 with ⟨_, he⟩ | ⟨j, _, he, _⟩
      · exact he
      · have hBad := mem_succ_self j
        rw [← he, zero_def] at hBad
        exact (not_mem_empty hBad).elim
    · have hy : ε ‘ j ∈ A := range_subset_of_mem_function hε _ (value_mem_range hε hj)
      refine ⟨ε ‘ j, kpair_mem_internalSetOmegaPrepend.mpr
        ⟨⟨ω_succ_closed hj, hy⟩, Or.inr ⟨j, hj, rfl, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (kpair_mem_internalSetOmegaPrepend.mp hy).2 with ⟨he, _⟩ | ⟨k, _, he, hy⟩
      · exact (not_mem_empty (by simpa only [he, zero_def] using mem_succ_self j)).elim
      · simpa only [succ_inj he] using hy

theorem internalSetOmegaPrepend_zero {A a ε : V} (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) :
    (internalSetOmegaPrepend A a ε) ‘ (0 : V) = a :=
  value_eq_of_kpair_mem (internalSetOmegaPrepend_mem_function hε ha)
    (kpair_mem_internalSetOmegaPrepend.mpr ⟨⟨zero_mem_ω, ha⟩, Or.inl ⟨rfl, rfl⟩⟩)

theorem internalSetOmegaPrepend_succ {A a ε i : V}
    (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) (hi : i ∈ (ω : V)) :
    (internalSetOmegaPrepend A a ε) ‘ (succ i) = ε ‘ i :=
  value_eq_of_kpair_mem (internalSetOmegaPrepend_mem_function hε ha)
    (kpair_mem_internalSetOmegaPrepend.mpr ⟨⟨ω_succ_closed hi,
      range_subset_of_mem_function hε _ (value_mem_range hε hi)⟩,
      Or.inr ⟨i, hi, rfl, rfl⟩⟩)

private theorem syntactic_function_ext {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D) (h : ∀ x ∈ D, f ‘ x = g ‘ x) : f = g := by
  letI := IsFunction.of_mem hg
  apply function_ext hf hg
  intro x hx y _ hxy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hx)).mp
  exact (h x hx).symm.trans (value_eq_of_kpair_mem hf hxy)

theorem internalSetOmegaTail_prepend {A a ε : V} (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) :
    internalSetOmegaTail A (internalSetOmegaPrepend A a ε) = ε := by
  apply syntactic_function_ext (internalSetOmegaTail_mem_function
    (internalSetOmegaPrepend_mem_function hε ha)) hε
  intro i hi
  rw [internalSetOmegaTail_value (internalSetOmegaPrepend_mem_function hε ha) hi,
    internalSetOmegaPrepend_succ hε ha hi]

theorem internalSetOmegaPrepend_tail {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetOmegaPrepend A (ε ‘ (0 : V)) (internalSetOmegaTail A ε) = ε := by
  have hZero : ε ‘ (0 : V) ∈ A := range_subset_of_mem_function hε _ (value_mem_range hε zero_mem_ω)
  apply syntactic_function_ext (internalSetOmegaPrepend_mem_function
    (internalSetOmegaTail_mem_function hε) hZero) hε
  intro i hi
  rcases mem_ω_eq_zero_or_eq_succ hi with rfl | ⟨j, hj, rfl⟩
  · exact internalSetOmegaPrepend_zero (internalSetOmegaTail_mem_function hε) hZero
  · rw [internalSetOmegaPrepend_succ (internalSetOmegaTail_mem_function hε) hZero hj,
      internalSetOmegaTail_value hε hj]

theorem internalSetSubstitutionValues_empty (A ε v : V) :
    internalSetSubstitutionValues A ε v ∅ = ∅ := by
  ext p
  simp [internalSetSubstitutionValues]

theorem internalSetSubstitutionValues_freeIdentity {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetSubstitutionValues A ε ∅ internalSetFreeIdentityMap = ε := by
  have hf := internalSetFreeIdentityMap_mem_function (V := V)
  apply syntactic_function_ext
    (internalSetSubstitutionValues_mem_function hf hε (IsInternalAssignment.empty A)) hε
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε (IsInternalAssignment.empty A) hi,
    internalSetFreeIdentityMap_value hi, internalSetTermValue_fvar]

theorem internalSetSubstitutionValues_freeShift {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetSubstitutionValues A ε ∅ internalSetFreeShiftMap = internalSetOmegaTail A ε := by
  have hf := internalSetFreeShiftMap_mem_function (V := V)
  apply syntactic_function_ext
    (internalSetSubstitutionValues_mem_function hf hε (IsInternalAssignment.empty A))
    (internalSetOmegaTail_mem_function hε)
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε (IsInternalAssignment.empty A) hi,
    internalSetFreeShiftMap_value hi, internalSetTermValue_fvar, internalSetOmegaTail_value hε hi]

theorem internalSetSubstitutionValues_boundSingleton {A ε t : V}
    (hε : ε ∈ A ^ (ω : V)) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSubstitutionValues A ε ∅ (internalSetBoundSingletonMap t) =
      assignmentPrepend A (0 : V) (internalSetTermValue ε ∅ t) ∅ := by
  have hb := internalSetBoundSingletonMap_mem_function ht
  have hv := IsInternalAssignment.empty A
  have ha := ht.value_mem hε hv
  apply syntactic_function_ext (internalSetSubstitutionValues_mem_function hb hε hv) (hv.prepend ha).2
  intro i hi
  have he : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
  subst i
  rw [internalSetSubstitutionValues_value hb hε hv (by simp),
    internalSetBoundSingletonMap_value, assignmentPrepend_zero hv ha]

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetEval_syntacticShift {A ε p : V}
    (hε : ε ∈ A ^ (ω : V)) (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    InternalSetEval A ω ε ∅ (internalSetSyntacticShift p) ↔
      InternalSetEval A ω (internalSetOmegaTail A ε) ∅ p := by
  unfold internalSetSyntacticShift
  rw [internalSetEval_subst hp zero_mem_ω (IsInternalAssignment.empty (internalSetTerms ω (0 : V))).2
      internalSetFreeShiftMap_mem_function hε (IsInternalAssignment.empty A),
    internalSetSubstitutionValues_freeShift hε, internalSetSubstitutionValues_empty]

theorem internalSetEval_syntacticFree {A ε p : V}
    (hε : ε ∈ A ^ (ω : V)) (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetEval A ω ε ∅ (internalSetSyntacticFree p) ↔
      InternalSetEval A ω (internalSetOmegaTail A ε)
        (assignmentPrepend A (0 : V) (ε ‘ (0 : V)) ∅) p := by
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) := by simp
  unfold internalSetSyntacticFree
  rw [internalSetEval_subst hp zero_mem_ω (internalSetBoundSingletonMap_mem_function ht)
      internalSetFreeShiftMap_mem_function hε (IsInternalAssignment.empty A),
    internalSetSubstitutionValues_freeShift hε,
    internalSetSubstitutionValues_boundSingleton hε ht, internalSetTermValue_fvar]

theorem internalSetEval_syntacticSubst {A ε t p : V}
    (hε : ε ∈ A ^ (ω : V)) (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetEval A ω ε ∅ (internalSetSyntacticSubst t p) ↔
      InternalSetEval A ω ε (assignmentPrepend A (0 : V) (internalSetTermValue ε ∅ t) ∅) p := by
  unfold internalSetSyntacticSubst
  rw [internalSetEval_subst hp zero_mem_ω (internalSetBoundSingletonMap_mem_function ht)
      internalSetFreeIdentityMap_mem_function hε (IsInternalAssignment.empty A),
    internalSetSubstitutionValues_freeIdentity hε,
    internalSetSubstitutionValues_boundSingleton hε ht]

end LO.FirstOrder.SetTheory
