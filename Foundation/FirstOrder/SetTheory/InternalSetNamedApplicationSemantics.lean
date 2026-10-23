module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameSemantics
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native application really substitutes the given code-tree value into
the fixed predicate. The carrier need not satisfy ZF, and p need not be an
external quotation. This is an evaluation theorem, not proof production. -/
theorem internalSetSatisfies_namedApply {A p : V} (hp : IsInternalSetCodeTree p)
    (hA : IsTransitive A) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (ψ : Semisentence ℒₛₑₜ 1) :
    internalSetSatisfies A (internalSetNamedApply ψ p) ↔ evalInSet A ![p] Empty.elim ψ := by
  have hpA := hp.mem_of_omega_subset_doubleton_closed hOmega hPair
  have he : ∀ i : Fin 1, (![p] : Fin 1 → V) i ∈ A := by
    simp [hpA]
  rw [internalSetNamedApply, internalSetSatisfies_apply (internalSetCodeName_formula p)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)]
  constructor
  · rintro ⟨z, hz, hName, hEval⟩
    have hzp : z = p := (internalSetEval_codeName hp hA hOmega hPair hz).mp hName
    subst z
    exact (internalSetEval_quoteSetSemisentence_iff A ψ ![p] he).mp hEval
  · intro hEval
    exact ⟨p, hpA, (internalSetEval_codeName hp hA hOmega hPair hpA).mpr rfl,
      (internalSetEval_quoteSetSemisentence_iff A ψ ![p] he).mpr hEval⟩

/-- On membership-bounded fixed predicates, transitivity upgrades the
previous evaluation identity to actual ambient truth. No unrestricted
set-theoretic Σ₁-completeness assertion is made. -/
theorem internalSetSatisfies_namedApply_iff_of_membershipBounded {A p : V}
    (hp : IsInternalSetCodeTree p) (hA : IsTransitive A) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) :
    internalSetSatisfies A (internalSetNamedApply ψ p) ↔ V ⊧/![p] ψ := by
  rw [internalSetSatisfies_namedApply hp hA hOmega hPair ψ]
  exact hψ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb) ![p] Empty.elim
    (by simp [hp.mem_of_omega_subset_doubleton_closed hOmega hPair])
    (fun x ↦ Empty.elim x)

/-- The hereditarily finite carrier suffices for native code-tree names;
it is not being treated as a model of ZF. -/
theorem internalSetSatisfies_namedApply_hf {p : V} (hp : IsInternalSetCodeTree p)
    (ψ : Semisentence ℒₛₑₜ 1) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetNamedApply ψ p) ↔
      evalInSet (cumulativeHierarchy (ω : V)) ![p] Empty.elim ψ :=
  internalSetSatisfies_namedApply hp (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    omega_subset_cumulativeHierarchy_omega
    (fun _ hx _ hy ↦ isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hx hy) ψ

theorem internalSetSatisfies_namedApply_hf_iff_of_membershipBounded {p : V}
    (hp : IsInternalSetCodeTree p) {ψ : Semisentence ℒₛₑₜ 1}
    (hψ : IsMembershipBounded ψ) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetNamedApply ψ p) ↔
      V ⊧/![p] ψ :=
  internalSetSatisfies_namedApply_iff_of_membershipBounded hp
    (cumulativeHierarchy_isTransitive IsOrdinal.ω) omega_subset_cumulativeHierarchy_omega
    (fun _ hx _ hy ↦ isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hx hy) hψ

end LO.FirstOrder.SetTheory

