module

public import Foundation.FirstOrder.SetTheory.InternalSetSequentSemantics
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticSemantics
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Shift every formula in a native sequent. The graph is formed by
Replacement on the supplied set, not an external collection of codes. -/
noncomputable def internalSetShiftSequent (Γ : V) : V :=
  image (classFunctionRestriction internalSetSyntacticShift
    internalSetSyntacticShift.definable Γ) Γ

@[simp] theorem mem_internalSetShiftSequent {Γ q : V} :
    q ∈ internalSetShiftSequent Γ ↔ ∃ p ∈ Γ, q = internalSetSyntacticShift p := by
  simp [internalSetShiftSequent, mem_image_iff]

instance internalSetShiftSequent.definable : ℒₛₑₜ-function₁[V] internalSetShiftSequent := by
  have hd : ℒₛₑₜ-relation[V] (fun Δ Γ ↦ ∀ q,
      q ∈ Δ ↔ ∃ p ∈ Γ, q = internalSetSyntacticShift p) := by definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, mem_internalSetShiftSequent]
  rfl

theorem IsInternalSetSequent.shift {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    IsInternalSetSequent (internalSetShiftSequent Γ) := by
  let g := classFunctionRestriction internalSetSyntacticShift
    internalSetSyntacticShift.definable Γ
  have hg := IsFunction.mem_function g
  have hDom : domain g = Γ := domain_classFunctionRestriction _ _ _
  refine ⟨hΓ.1.image_of_mem_function hg (by rw [hDom]), ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
  exact (hΓ.2 p hp).syntacticShift

theorem internalSetSequentEval_shift {A ε Γ : V}
    (hε : ε ∈ A ^ (ω : V)) (hΓ : IsInternalSetSequent Γ) :
    InternalSetSequentEval A ε (internalSetShiftSequent Γ) ↔
      InternalSetSequentEval A (internalSetOmegaTail A ε) Γ := by
  constructor
  · rintro ⟨q, hq, ht⟩
    obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
    exact ⟨p, hp, (internalSetEval_syntacticShift hε (hΓ.2 p hp)).mp ht⟩
  · rintro ⟨p, hp, ht⟩
    exact ⟨internalSetSyntacticShift p,
      mem_internalSetShiftSequent.mpr ⟨p, hp, rfl⟩,
      (internalSetEval_syntacticShift hε (hΓ.2 p hp)).mpr ht⟩

theorem InternalSetSequentValid.shift {A Γ : V}
    (hΓ : IsInternalSetSequent Γ) (h : InternalSetSequentValid A Γ) :
    InternalSetSequentValid A (internalSetShiftSequent Γ) := by
  intro ε hε
  exact (internalSetSequentEval_shift hε hΓ).mpr
    (h _ (internalSetOmegaTail_mem_function hε))

/-- Soundness of the eigenvariable rule. Prepending an arbitrary value
to the free assignment implements the fresh variable used in the premise. -/
theorem InternalSetSequentValid.all_rule {A Γ p : V}
    (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hpΓ : internalSetAll p ∈ Γ)
    (hP : InternalSetSequentValid A
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ))) :
    InternalSetSequentValid A Γ := by
  classical
  intro ε hε
  by_cases htΓ : InternalSetSequentEval A ε Γ
  · exact htΓ
  · refine ⟨internalSetAll p, hpΓ, ?_⟩
    apply (internalSetEval_all (IsInternalAssignment.empty A) hp).mpr
    intro a ha
    let η := internalSetOmegaPrepend A a ε
    have hη : η ∈ A ^ (ω : V) := internalSetOmegaPrepend_mem_function hε ha
    have hTail : internalSetOmegaTail A η = ε := internalSetOmegaTail_prepend hε ha
    have hZero : η ‘ (0 : V) = a := internalSetOmegaPrepend_zero hε ha
    have hPrem := internalSetSequentEval_insert.mp (hP η hη)
    have hNotShift : ¬ InternalSetSequentEval A η (internalSetShiftSequent Γ) := by
      rw [internalSetSequentEval_shift hη hΓ, hTail]
      exact htΓ
    have hFree := hPrem.resolve_right hNotShift
    have hBody := (internalSetEval_syntacticFree hη hp).mp hFree
    simpa only [hTail, hZero] using hBody

theorem InternalSetSequentValid.exs_rule {A Γ p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hpΓ : internalSetExs p ∈ Γ)
    (hP : InternalSetSequentValid A (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetSequentValid A Γ := by
  intro ε hε
  rcases internalSetSequentEval_insert.mp (hP ε hε) with hSub | hΓ
  · refine ⟨internalSetExs p, hpΓ, ?_⟩
    apply (internalSetEval_exs (IsInternalAssignment.empty A) hp).mpr
    exact ⟨internalSetTermValue ε (∅ : V) t,
      ht.value_mem hε (IsInternalAssignment.empty A),
      (internalSetEval_syntacticSubst hε ht hp).mp hSub⟩
  · exact hΓ

end LO.FirstOrder.SetTheory

