module

public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemasBounded
public import Foundation.FirstOrder.SetTheory.InternalSetInaccessibleProvability
public import Foundation.FirstOrder.SetTheory.InternalSetTaitRuleWithAxiomBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The four native theories share a finite, external choice of checker.
Their axiom sets themselves are never inputs to a checking matrix. -/
inductive InternalSetConcreteTheory where
  | zf | zfc | zfi | zfci

namespace InternalSetConcreteTheory

/-- Arguments p,W. The extra inaccessible axiom is a fixed literal code,
not an assertion about inaccessible cardinals in the ambient model. -/
def axiomWitness : InternalSetConcreteTheory → Semisentence ℒₛₑₜ 2
  | .zf => boundedInternalSetZFAxiomWitness
  | .zfc => boundedInternalSetZFCAxiomWitness
  | .zfi => (boundedSetCodeExpr (setFormulaCodeExpr Axiom.existsInaccessible)).subst ![#0] ⋎
      boundedInternalSetZFAxiomWitness
  | .zfci => (boundedSetCodeExpr (setFormulaCodeExpr Axiom.existsInaccessible)).subst ![#0] ⋎
      boundedInternalSetZFCAxiomWitness

/-- The dummy theory slot is ignored; arguments dummy,p,W. -/
def axiomWithTheoryWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  s.axiomWitness.subst ![#1,#2]

/-- Arguments H,Γ,W. Only the concrete axiom checker is substituted in
the ten-rule compiler; no infinite theory set occurs in the formula. -/
def ruleWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness).subst ![#0,#0,#1,#2]

/-- A uniform four-slot adapter for the derivation compiler. The first
slot is genuinely irrelevant, even for malformed native inputs. -/
def ruleWithTheoryWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 4 :=
  s.ruleWitness.subst ![#1,#2,#3]

def ruleCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ s.ruleWitness.subst ![#1,#2,#0]

theorem axiomWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.axiomWitness := by
  cases s with
  | zf => exact boundedInternalSetZFAxiomWitness_membershipBounded
  | zfc => exact boundedInternalSetZFCAxiomWitness_membershipBounded
  | zfi =>
      exact .or ((boundedSetCodeExpr_membershipBounded _).subst _)
        boundedInternalSetZFAxiomWitness_membershipBounded
  | zfci =>
      exact .or ((boundedSetCodeExpr_membershipBounded _).subst _)
        boundedInternalSetZFCAxiomWitness_membershipBounded

theorem axiomWithTheoryWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.axiomWithTheoryWitness := s.axiomWitness_membershipBounded.subst _

theorem ruleWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.ruleWitness :=
  (boundedInternalSetTaitRuleWitnessWithAxiom_membershipBounded
    s.axiomWithTheoryWitness_membershipBounded).subst _

theorem ruleWithTheoryWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.ruleWithTheoryWitness := s.ruleWitness_membershipBounded.subst _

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
@[simp] theorem eval_axiomWithTheoryWitness_iff (s : InternalSetConcreteTheory) (e : Fin 3 → V) :
    V ⊧/e s.axiomWithTheoryWitness ↔ V ⊧/![e 1,e 2] s.axiomWitness := by
  simp [-Defined.eval_iff,axiomWithTheoryWitness,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_ruleWithTheoryWitness_iff (s : InternalSetConcreteTheory) (e : Fin 4 → V) :
    V ⊧/e s.ruleWithTheoryWitness ↔ V ⊧/![e 1,e 2,e 3] s.ruleWitness := by
  simp [-Defined.eval_iff,ruleWithTheoryWitness,Matrix.constant_eq_singleton]

/-- Exact erasure of the theory slot of the generic rule checker. This
identity is syntactic, independent of any membership or grammar guard. -/
theorem eval_ruleWitness_iff_withAxiom (s : InternalSetConcreteTheory)
    (e : Fin 3 → V) (T : V) :
    V ⊧/e s.ruleWitness ↔
      V ⊧/![T,e 0,e 1,e 2] (boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness) := by
  have hErased : V ⊧/e s.ruleWitness ↔
      V ⊧/![e 0,e 0,e 1,e 2]
        (boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness) := by
    simp [-Defined.eval_iff,ruleWitness,Matrix.constant_eq_singleton]
  rw [hErased,eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff,
    eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,eval_axiomWithTheoryWitness_iff]

private theorem eval_zfi (e : Fin 2 → V) :
    V ⊧/e zfi.axiomWitness ↔
      e 0 = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨
        V ⊧/e boundedInternalSetZFAxiomWitness := by
  simp [-Defined.eval_iff,axiomWitness,eval_boundedSetCodeExpr_iff,
    value_setFormulaCodeExpr,SetSyntaxQuotation.quoteSetSentence,Matrix.constant_eq_singleton]

private theorem eval_zfci (e : Fin 2 → V) :
    V ⊧/e zfci.axiomWitness ↔
      e 0 = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨
        V ⊧/e boundedInternalSetZFCAxiomWitness := by
  simp [-Defined.eval_iff,axiomWitness,eval_boundedSetCodeExpr_iff,
    value_setFormulaCodeExpr,SetSyntaxQuotation.quoteSetSentence,Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Actual native schema theories, including nonstandard native formula
instances. The family selector alone is externally finite. -/
noncomputable def axioms : InternalSetConcreteTheory → V
  | .zf => internalSetZFAxioms
  | .zfc => internalSetZFCAxioms
  | .zfi => internalSetZFIAxioms
  | .zfci => internalSetZFCIAxioms

theorem axiomWitness_mono_support (s : InternalSetConcreteTheory) {p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![p,W] s.axiomWitness) : V ⊧/![p,D] s.axiomWitness := by
  cases s with
  | zf => exact boundedInternalSetZFAxiomWitness_mono_support hWD h
  | zfc => exact boundedInternalSetZFCAxiomWitness_mono_support hWD h
  | zfi =>
      exact (eval_zfi ![p,D]).mpr ((eval_zfi ![p,W]).mp h |>.imp id
        (boundedInternalSetZFAxiomWitness_mono_support hWD))
  | zfci =>
      exact (eval_zfci ![p,D]).mpr ((eval_zfci ![p,W]).mp h |>.imp id
        (boundedInternalSetZFCAxiomWitness_mono_support hWD))

theorem axiomWitness_sound (s : InternalSetConcreteTheory) {p W : V}
    (h : V ⊧/![p,W] s.axiomWitness) : p ∈ (s.axioms : V) := by
  cases s with
  | zf => exact mem_internalSetZFAxioms.mpr (boundedInternalSetZFAxiomWitness_sound h)
  | zfc => exact mem_internalSetZFCAxioms.mpr (boundedInternalSetZFCAxiomWitness_sound h)
  | zfi =>
      exact mem_internalSetZFIAxioms.mpr ((eval_zfi ![p,W]).mp h |>.imp id
        boundedInternalSetZFAxiomWitness_sound)
  | zfci =>
      exact mem_internalSetZFCIAxioms.mpr ((eval_zfci ![p,W]).mp h |>.imp id
        boundedInternalSetZFCAxiomWitness_sound)

theorem exists_hf_axiomWitness (s : InternalSetConcreteTheory) {p : V} (hp : p ∈ (s.axioms : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![p,W] s.axiomWitness := by
  cases s with
  | zf => exact exists_hf_boundedInternalSetZFAxiomWitness (mem_internalSetZFAxioms.mp hp)
  | zfc => exact exists_hf_boundedInternalSetZFCAxiomWitness (mem_internalSetZFCAxioms.mp hp)
  | zfi =>
      rcases mem_internalSetZFIAxioms.mp hp with hp | hp
      · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
          (eval_zfi ![p,(∅ : V)]).mpr (.inl hp)⟩
      · obtain ⟨W,hW,h⟩ := exists_hf_boundedInternalSetZFAxiomWitness hp
        exact ⟨W,hW,(eval_zfi ![p,W]).mpr (.inr h)⟩
  | zfci =>
      rcases mem_internalSetZFCIAxioms.mp hp with hp | hp
      · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
          (eval_zfci ![p,(∅ : V)]).mpr (.inl hp)⟩
      · obtain ⟨W,hW,h⟩ := exists_hf_boundedInternalSetZFCAxiomWitness hp
        exact ⟨W,hW,(eval_zfci ![p,W]).mpr (.inr h)⟩

theorem mem_axioms_iff_hf_axiomWitness (s : InternalSetConcreteTheory) {p : V} :
    p ∈ (s.axioms : V) ↔ ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![p,W] s.axiomWitness :=
  ⟨s.exists_hf_axiomWitness,fun ⟨_W,_hW,h⟩ ↦ s.axiomWitness_sound h⟩

theorem ruleWitness_mono_support (s : InternalSetConcreteTheory) {H Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![H,Γ,W] s.ruleWitness) : V ⊧/![H,Γ,D] s.ruleWitness := by
  apply (s.eval_ruleWitness_iff_withAxiom ![H,Γ,D] s.axioms).mpr
  apply boundedInternalSetTaitRuleWitnessWithAxiom_mono_support s.axiomWithTheoryWitness
    (T := s.axioms) (H := H) (Γ := Γ) (W := W) (D := D) ?_ hWD
      ((s.eval_ruleWitness_iff_withAxiom ![H,Γ,W] s.axioms).mp h)
  intro p A B hAB hAx
  exact (s.eval_axiomWithTheoryWitness_iff ![s.axioms,p,B]).mpr
    (s.axiomWitness_mono_support hAB ((s.eval_axiomWithTheoryWitness_iff ![s.axioms,p,A]).mp hAx))

theorem ruleWitness_sound (s : InternalSetConcreteTheory) {H Γ W : V}
    (h : V ⊧/![H,Γ,W] s.ruleWitness) : IsInternalSetTaitRule s.axioms H Γ := by
  apply boundedInternalSetTaitRuleWitnessWithAxiom_sound s.axiomWithTheoryWitness
    (T := s.axioms) (H := H) (Γ := Γ) (W := W) ?_
      ((s.eval_ruleWitness_iff_withAxiom ![H,Γ,W] s.axioms).mp h)
  intro p A hAx
  exact s.axiomWitness_sound ((s.eval_axiomWithTheoryWitness_iff ![s.axioms,p,A]).mp hAx)

theorem exists_hf_ruleWitness (s : InternalSetConcreteTheory) {H Γ : V}
    (h : IsInternalSetTaitRule s.axioms H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![H,Γ,W] s.ruleWitness := by
  have hMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![s.axioms,p,A] s.axiomWithTheoryWitness) →
        V ⊧/![s.axioms,p,B] s.axiomWithTheoryWitness := by
    intro p A B hAB hAx
    exact (s.eval_axiomWithTheoryWitness_iff ![s.axioms,p,B]).mpr
      (s.axiomWitness_mono_support hAB ((s.eval_axiomWithTheoryWitness_iff ![s.axioms,p,A]).mp hAx))
  have hHF : ∀ p ∈ (s.axioms : V), IsInternalSetOpenFormula p →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![s.axioms,p,W] s.axiomWithTheoryWitness := by
    intro p hp _hFormula
    obtain ⟨W,hW,hAx⟩ := s.exists_hf_axiomWitness hp
    exact ⟨W,hW,(s.eval_axiomWithTheoryWitness_iff ![s.axioms,p,W]).mpr hAx⟩
  obtain ⟨W,hW,hAccept⟩ :=
    exists_hf_boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness hMono hHF h
  exact ⟨W,hW,(s.eval_ruleWitness_iff_withAxiom ![H,Γ,W] s.axioms).mpr hAccept⟩

theorem ruleWithTheoryWitness_mono_support (s : InternalSetConcreteTheory) {P H Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![P,H,Γ,W] s.ruleWithTheoryWitness) :
    V ⊧/![P,H,Γ,D] s.ruleWithTheoryWitness :=
  (s.eval_ruleWithTheoryWitness_iff ![P,H,Γ,D]).mpr
    (s.ruleWitness_mono_support hWD ((s.eval_ruleWithTheoryWitness_iff ![P,H,Γ,W]).mp h))

theorem ruleWithTheoryWitness_sound (s : InternalSetConcreteTheory) {P H Γ W : V}
    (h : V ⊧/![P,H,Γ,W] s.ruleWithTheoryWitness) : IsInternalSetTaitRule s.axioms H Γ :=
  s.ruleWitness_sound ((s.eval_ruleWithTheoryWitness_iff ![P,H,Γ,W]).mp h)

theorem exists_hf_ruleWithTheoryWitness (s : InternalSetConcreteTheory) {P H Γ : V}
    (h : IsInternalSetTaitRule s.axioms H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P,H,Γ,W] s.ruleWithTheoryWitness := by
  obtain ⟨W,hW,hAccept⟩ := s.exists_hf_ruleWitness h
  exact ⟨W,hW,(s.eval_ruleWithTheoryWitness_iff ![P,H,Γ,W]).mpr hAccept⟩

@[simp] theorem eval_ruleCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 2 → V) :
    V ⊧/e s.ruleCertificateGraph ↔ IsInternalSetTaitRule s.axioms (e 0) (e 1) := by
  have hEval : V ⊧/e s.ruleCertificateGraph ↔ ∃ W, V ⊧/![e 0,e 1,W] s.ruleWitness := by
    simp [-Defined.eval_iff,ruleCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_W,h⟩ ↦ s.ruleWitness_sound h,fun h ↦ by
    obtain ⟨W,_hW,hAccept⟩ := s.exists_hf_ruleWitness h
    exact ⟨W,hAccept⟩⟩

instance ruleCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-relation[V] (IsInternalSetTaitRule s.axioms) via s.ruleCertificateGraph :=
  ⟨s.eval_ruleCertificateGraph_iff⟩

theorem eval_ruleCertificateGraph_iff_original (s : InternalSetConcreteTheory) (e : Fin 2 → V) :
    V ⊧/e s.ruleCertificateGraph ↔
      V ⊧/![s.axioms,e 0,e 1] IsInternalSetTaitRule.dfn := by simp

end InternalSetConcreteTheory
end LO.FirstOrder.SetTheory
