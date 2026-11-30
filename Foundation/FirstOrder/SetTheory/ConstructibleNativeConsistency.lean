module

public import Foundation.FirstOrder.SetTheory.InternalSetConcreteTaitDerivationBounded
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages
public import Foundation.FirstOrder.SetTheory.ConstructibleFormulaInterpretation

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem boundedTriple_absolute {U : Set V} (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {φ : Semisentence ℒₛₑₜ 3} (hφ : IsMembershipBounded φ) (a b c : U) :
    (U ⊧/![a,b,c] φ) ↔ V ⊧/![a.val,b.val,c.val] φ := by
  have he : (fun i ↦ (![a,b,c] i).val) = ![a.val,b.val,c.val] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl (fun i ↦ i.elim0) k) j) i
  have hε : (fun i : Empty ↦ (Empty.elim i : U).val) = Empty.elim := funext (fun x ↦ x.elim)
  simpa only [he,hε] using hφ.eval_subtype_iff hU ![a,b,c] Empty.elim

/-- The proof predicate of a concrete native theory is absolute for transitive
ZF submodels containing ambient HF. The witnesses need not be externally finite. -/
theorem InternalSetConcreteTheory.provable_transitiveSubtype_iff
    (s : InternalSetConcreteTheory) {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hHF : ∀ x ∈ cumulativeHierarchy (ω : V), x ∈ U)
    (Γ : U) :
    InternalSetTaitProvable (s.axioms : U) Γ ↔ InternalSetTaitProvable (s.axioms : V) Γ.val := by
  have habs (d W : U) :
      (U ⊧/![Γ,d,W] s.provabilityWitness) ↔
        V ⊧/![Γ.val,d.val,W.val] s.provabilityWitness := by
    exact boundedTriple_absolute hU s.provabilityWitness_membershipBounded Γ d W
  constructor
  · intro h
    obtain ⟨d,_,W,_,hw⟩ := s.exists_hf_provabilityWitness h
    exact s.provabilityWitness_sound ((habs d W).mp hw)
  · intro h
    obtain ⟨d,hd,W,hW,hw⟩ := s.exists_hf_provabilityWitness h
    exact s.provabilityWitness_sound ((habs ⟨d,hHF d hd⟩ ⟨W,hHF W hW⟩).mpr hw)

theorem InternalSetConcreteTheory.consistent_transitiveSubtype_iff
    (s : InternalSetConcreteTheory) {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hHF : ∀ x ∈ cumulativeHierarchy (ω : V), x ∈ U) :
    InternalSetTaitConsistent (s.axioms : U) ↔ InternalSetTaitConsistent (s.axioms : V) := by
  unfold InternalSetTaitConsistent
  simpa only [transitiveSubtype_empty_val hU] using
    not_congr (s.provable_transitiveSubtype_iff hU hHF (∅ : U))

attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Passing to L preserves the truth of native consistency, not just the
external fact that the induced structure models the axioms. -/
theorem InternalSetConcreteTheory.consistent_constructible_iff (s : InternalSetConcreteTheory) :
    InternalSetTaitConsistent (s.axioms : Constructible V) ↔
      InternalSetTaitConsistent (s.axioms : V) := by
  letI : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  exact s.consistent_transitiveSubtype_iff (U := constructibleClass) constructibleClass_isTransitive
    (fun _ hx ↦ ⟨ω,IsOrdinal.ω,mem_constructibleHierarchy_limit_of_hf isLimitOrdinal_omega hx⟩)

theorem constructible_models_setZFConsistency_iff :
    (Constructible V) ⊧ₘ setZFConsistency ↔ V ⊧ₘ setZFConsistency := by
  rw [models_setZFConsistency_iff,models_setZFConsistency_iff]
  exact InternalSetConcreteTheory.zf.consistent_constructible_iff

theorem constructible_models_setZFCConsistency_iff :
    (Constructible V) ⊧ₘ setZFCConsistency ↔ V ⊧ₘ setZFCConsistency := by
  rw [models_setZFCConsistency_iff,models_setZFCConsistency_iff]
  exact InternalSetConcreteTheory.zfc.consistent_constructible_iff

/-- ZF proves that the literal consistency sentence is absolute to L.
This is not an assertion that either consistency sentence is true. -/
theorem zf_proves_constructibleRelativization_setZFConsistency :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula setZFConsistency ⭤ setZFConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.models_iff ..).mpr
    ((models_constructibleRelativization_iff _).trans constructible_models_setZFConsistency_iff)

theorem zf_proves_constructibleRelativization_setZFCConsistency :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula setZFCConsistency ⭤ setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.models_iff ..).mpr
    ((models_constructibleRelativization_iff _).trans constructible_models_setZFCConsistency_iff)

/-- It suffices to prove the internal relative consistency implication in
ZFC: the two native consistency sentences already have unchanged truth in L. -/
theorem zf_proves_choiceConsistencyImplication_of_zfc
    (h : 𝗭𝗙𝗖 ⊢ setZFConsistency ➝ setZFCConsistency) :
    𝗭𝗙 ⊢ setZFConsistency ➝ setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hL := models_of_provable (constructible_modelsZFC (V := M)) h
  simp only [Semantics.Imp.models_imply] at hL ⊢
  exact fun hc ↦ constructible_models_setZFCConsistency_iff.mp
    (hL (constructible_models_setZFConsistency_iff.mpr hc))

end LO.FirstOrder.SetTheory
