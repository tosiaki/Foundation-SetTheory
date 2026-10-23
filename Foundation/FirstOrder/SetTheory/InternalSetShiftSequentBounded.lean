module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperationsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSequentBounded
public import Foundation.FirstOrder.SetTheory.NativeFiniteCertificateBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Two-sided finite image checking, with arguments Δ,Γ,W. The source
sequent and every actual formula shift use the same supplied support.
Neither that support nor the candidate output is assumed HF. -/
def boundedInternalSetShiftSequentWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetSequentContainerWitness.subst ![#1,#2] ⋏
    (membershipBall #0 (membershipBex #2
      (boundedInternalSetSyntacticShiftWitness.subst ![#1,#0,#4])) ⋏
      membershipBall #1 (membershipBex #1
        (boundedInternalSetSyntacticShiftWitness.subst ![#0,#1,#4])))

theorem boundedInternalSetShiftSequentWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetShiftSequentWitness :=
  .and (boundedInternalSetSequentContainerWitness_membershipBounded.subst _)
    (.and (.ball #0 (.bex #2 (boundedInternalSetSyntacticShiftWitness_membershipBounded.subst _)))
      (.ball #1 (.bex #1 (boundedInternalSetSyntacticShiftWitness_membershipBounded.subst _))))

/-- Only the outer common support is unbounded. This is a guarded graph
on genuine native sequents, not a replacement off their domain. -/
def internalSetShiftSequentCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetShiftSequentWitness.subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetShiftSequentWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetShiftSequentWitness ↔
      (V ⊧/![e 1,e 2] boundedInternalSetSequentContainerWitness) ∧
        (∀ q ∈ e 0, ∃ p ∈ e 1, V ⊧/![q,p,e 2] boundedInternalSetSyntacticShiftWitness) ∧
          ∀ p ∈ e 1, ∃ q ∈ e 0, V ⊧/![q,p,e 2] boundedInternalSetSyntacticShiftWitness := by
  simp [-Defined.eval_iff,boundedInternalSetShiftSequentWitness,
    -eval_boundedInternalSetSyntacticShiftWitness_iff,Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetSyntacticShiftWitness_mono_support {y p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y,p,W] boundedInternalSetSyntacticShiftWitness) :
    V ⊧/![y,p,D] boundedInternalSetSyntacticShiftWitness := by
  apply (eval_boundedInternalSetSyntacticShiftWitness_iff _).mpr
  exact boundedInternalSetSyntacticOperationWitness_mono_support .shift hWD
    ((eval_boundedInternalSetSyntacticShiftWitness_iff _).mp h)

theorem boundedInternalSetShiftSequentWitness_mono_support {Δ Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![Δ,Γ,W] boundedInternalSetShiftSequentWitness) :
    V ⊧/![Δ,Γ,D] boundedInternalSetShiftSequentWitness := by
  obtain ⟨hΓ,hForward,hBackward⟩ := (eval_boundedInternalSetShiftSequentWitness_iff _).mp h
  refine (eval_boundedInternalSetShiftSequentWitness_iff _).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support hWD hΓ,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,hShift⟩ := hForward q hq
    exact ⟨p,hp,boundedInternalSetSyntacticShiftWitness_mono_support hWD hShift⟩
  · intro p hp
    obtain ⟨q,hq,hShift⟩ := hBackward p hp
    exact ⟨q,hq,boundedInternalSetSyntacticShiftWitness_mono_support hWD hShift⟩

/-- The image equations force the output exactly, even for raw supports. -/
theorem boundedInternalSetShiftSequentWitness_sound {Δ Γ W : V}
    (h : V ⊧/![Δ,Γ,W] boundedInternalSetShiftSequentWitness) :
    IsInternalSetSequent Γ ∧ Δ = internalSetShiftSequent Γ := by
  obtain ⟨hΓ,hForward,hBackward⟩ := (eval_boundedInternalSetShiftSequentWitness_iff _).mp h
  refine ⟨boundedInternalSetSequentContainerWitness_sound hΓ,mem_ext_iff.mpr ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨p,hp,hShift⟩ := hForward q hq
    exact mem_internalSetShiftSequent.mpr ⟨p,hp,(boundedInternalSetSyntacticShiftWitness_sound hShift).2⟩
  · intro hq
    obtain ⟨p,hp,hEq⟩ := mem_internalSetShiftSequent.mp hq
    obtain ⟨r,hr,hShift⟩ := hBackward p hp
    have hrEq := (boundedInternalSetSyntacticShiftWitness_sound hShift).2
    exact hrEq.trans hEq.symm ▸ hr

theorem boundedInternalSetShiftSequentWitness_output_sequent {Δ Γ W : V}
    (h : V ⊧/![Δ,Γ,W] boundedInternalSetShiftSequentWitness) : IsInternalSetSequent Δ := by
  obtain ⟨hΓ,hΔ⟩ := boundedInternalSetShiftSequentWitness_sound h
  exact hΔ.symm ▸ hΓ.shift

private theorem shift_witness_family_definable :
    ℒₛₑₜ-relation[V] (fun p W ↦
      V ⊧/![internalSetSyntacticShift p,p,W] boundedInternalSetSyntacticShiftWitness) := by
  have hφ : Defined (fun e : Fin 3 → V ↦ V ⊧/e boundedInternalSetSyntacticShiftWitness)
      boundedInternalSetSyntacticShiftWitness := ⟨fun _ ↦ Iff.rfl⟩
  have ha : ∀ i : Fin 3, Language.DefinableFunction ℒₛₑₜ
      (fun v : Fin 2 → V ↦ (![internalSetSyntacticShift (v 0),v 0,v 1] : Fin 3 → V) i) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨Language.DefinableFunction₁.comp (F := internalSetSyntacticShift)
      (Language.DefinableFunction.projection 0),Language.DefinableFunction.projection 0,
        Language.DefinableFunction.projection 1,fun i ↦ Fin.elim0 i⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- One common HF support serves every formula of an internally finite
sequent. The finite selection theorem is native ZF, not external choice
over the possibly nonstandard number of formula codes. -/
theorem IsInternalSetSequent.exists_hf_common_shift_support {Γ : V}
    (hΓ : IsInternalSetSequent Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      (V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness) ∧
        ∀ p ∈ Γ, V ⊧/![internalSetSyntacticShift p,p,W] boundedInternalSetSyntacticShiftWitness := by
  obtain ⟨S,hS,hParse⟩ := hΓ.exists_hf_bounded_certificate
  obtain ⟨W,hW,hSW,hAll⟩ := exists_hf_common_support_extending
    (fun p W ↦ V ⊧/![internalSetSyntacticShift p,p,W] boundedInternalSetSyntacticShiftWitness)
    shift_witness_family_definable hΓ.1 hS
    (fun _ _ _ _ hCD hAccept ↦ boundedInternalSetSyntacticShiftWitness_mono_support hCD hAccept)
    (fun p hp ↦ exists_hf_boundedInternalSetSyntacticShiftWitness (hΓ.2 p hp))
  exact ⟨W,hW,boundedInternalSetSequentContainerWitness_mono_support hSW hParse,hAll⟩

theorem exists_hf_boundedInternalSetShiftSequentWitness {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetShiftSequent Γ,Γ,W] boundedInternalSetShiftSequentWitness := by
  obtain ⟨W,hW,hParse,hAll⟩ := hΓ.exists_hf_common_shift_support
  refine ⟨W,hW,(eval_boundedInternalSetShiftSequentWitness_iff _).mpr ⟨hParse,?_,?_⟩⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_internalSetShiftSequent.mp hq
    exact ⟨p,hp,hAll p hp⟩
  · intro p hp
    exact ⟨internalSetSyntacticShift p,mem_internalSetShiftSequent.mpr ⟨p,hp,rfl⟩,hAll p hp⟩

theorem internalSetShiftSequent_eq_iff_hf_bounded_certificate {Γ : V}
    (hΓ : IsInternalSetSequent Γ) (Δ : V) :
    Δ = internalSetShiftSequent Γ ↔
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![Δ,Γ,W] boundedInternalSetShiftSequentWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetShiftSequentWitness hΓ
  · rintro ⟨W,_hW,hAccept⟩
    exact (boundedInternalSetShiftSequentWitness_sound hAccept).2

@[simp] theorem eval_internalSetShiftSequentCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetShiftSequentCertificateGraph ↔
      IsInternalSetSequent (e 1) ∧ e 0 = internalSetShiftSequent (e 1) := by
  have hEval : V ⊧/e internalSetShiftSequentCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,W] boundedInternalSetShiftSequentWitness := by
    simp [internalSetShiftSequentCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨W,hAccept⟩
    exact boundedInternalSetShiftSequentWitness_sound hAccept
  · rintro ⟨hΓ,hΔ⟩
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetShiftSequentWitness hΓ
    exact ⟨W,hΔ.symm ▸ hAccept⟩

instance internalSetShiftSequentCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun Δ Γ ↦ IsInternalSetSequent Γ ∧ Δ = internalSetShiftSequent Γ)
      via internalSetShiftSequentCertificateGraph :=
  ⟨eval_internalSetShiftSequentCertificateGraph_iff⟩

theorem eval_internalSetShiftSequentCertificateGraph_iff_original {Δ Γ : V}
    (hΓ : IsInternalSetSequent Γ) :
    V ⊧/![Δ,Γ] internalSetShiftSequentCertificateGraph ↔
      V ⊧/![Δ,Γ] internalSetShiftSequent.dfn := by simp [hΓ]

end LO.FirstOrder.SetTheory
