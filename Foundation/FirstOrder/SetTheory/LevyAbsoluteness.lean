module

public import Foundation.FirstOrder.SetTheory.LevyUniformClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v

private theorem levySubtypeCons {V : Type v} {U : Set V}
    (e : Fin k → U) (x : U) :
    (fun i ↦ ((x :> e) i).val) = (x.val :> fun i ↦ (e i).val) := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

namespace IsLevyNormal

/-- A literal Sigma-one normal form is upward absolute from any
transitive induced membership class. Neither class need model ZF. -/
theorem sigma_one_upward {V : Type v} [SetStructure V] {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k} (hφ : IsLevyNormal 𝚺 1 φ)
    (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Evalm U e ε φ →
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ := by
  cases hφ with
  | sigma hψ =>
    intro h
    obtain ⟨x, hx⟩ := Semiformula.eval_ex.mp h
    apply Semiformula.eval_ex.mpr
    refine ⟨x.val, ?_⟩
    have hxV := ((IsLevyNormal.zero_iff.mp hψ).eval_subtype_iff hU (x :> e) ε).mp hx
    simpa only [levySubtypeCons] using hxV

/-- A literal Pi-one normal form is downward absolute to any
transitive induced membership class, without model or choice hypotheses. -/
theorem pi_one_downward {V : Type v} [SetStructure V] {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k} (hφ : IsLevyNormal 𝚷 1 φ)
    (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ →
      Semiformula.Evalm U e ε φ := by
  cases hφ with
  | pi hψ =>
    intro h
    apply Semiformula.eval_all.mpr
    intro x
    apply ((IsLevyNormal.zero_iff.mp hψ).eval_subtype_iff hU (x :> e) ε).mpr
    simpa only [levySubtypeCons] using Semiformula.eval_all.mp h x.val

end IsLevyNormal

/-- A bounded matrix also gives full existential absoluteness over a
transitive class whenever that particular existential has a witness in
the class if it has any ambient witness. This does not require the class
to model ZF and does not choose witnesses simultaneously for a family. -/
theorem IsMembershipBounded.exists_absolute_of_witness_closed
    {V : Type v} [SetStructure V] {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {ψ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hψ : IsMembershipBounded ψ) (e : Fin k → U) (ε : ξ → U)
    (hClosed : (∃ x : V, Semiformula.Evalm V
        (x :> fun i ↦ (e i).val) (fun i ↦ (ε i).val) ψ) →
      ∃ x ∈ U, Semiformula.Evalm V
        (x :> fun i ↦ (e i).val) (fun i ↦ (ε i).val) ψ) :
    Semiformula.Evalm U e ε (∃⁰ ψ) ↔
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) (∃⁰ ψ) := by
  constructor
  · exact (IsLevyNormal.sigma (.bounded 𝚷 hψ)).sigma_one_upward hU e ε
  · intro h
    obtain ⟨x, hxU, hx⟩ := hClosed (Semiformula.eval_ex.mp h)
    apply Semiformula.eval_ex.mpr
    refine ⟨⟨x, hxU⟩, ?_⟩
    apply (hψ.eval_subtype_iff hU ((⟨x, hxU⟩ : U) :> e) ε).mpr
    simpa only [levySubtypeCons] using hx

namespace IsLevyFormula

/-- Sigma-one formulas classified by uniform ZF equivalence transfer
upward when both induced structures are ZF models. The model hypothesis
on the transitive class cannot be dropped for this classification. -/
theorem sigma_one_upward {V : Type v} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {U : Set V} [Nonempty U]
    [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} 𝚺 1 φ) (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Evalm U e ε φ →
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  intro h
  exact (hEq V _ _).mpr
    (hψ.sigma_one_upward hU e ε ((hEq U e ε).mp h))

/-- The corresponding downward transfer for uniformly Pi-one formulas
also requires the normal-form equivalence in both ZF structures. -/
theorem pi_one_downward {V : Type v} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {U : Set V} [Nonempty U]
    [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} 𝚷 1 φ) (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ →
      Semiformula.Evalm U e ε φ := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  intro h
  exact (hEq U e ε).mpr
    (hψ.pi_one_downward hU e ε ((hEq V _ _).mp h))

/-- Delta-one absoluteness between a ZF model and a transitive induced
ZF submodel. This does not assert absoluteness over arbitrary L stages
or arbitrary transitive sets, which need not satisfy ZF. -/
theorem delta_one_absolute {V : Type v} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {U : Set V} [Nonempty U]
    [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k}
    (hSigma : IsLevyFormula.{u,v} 𝚺 1 φ)
    (hPi : IsLevyFormula.{u,v} 𝚷 1 φ) (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Evalm U e ε φ ↔
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ :=
  ⟨hSigma.sigma_one_upward hU e ε, hPi.pi_one_downward hU e ε⟩

end IsLevyFormula
end LO.FirstOrder.SetTheory
