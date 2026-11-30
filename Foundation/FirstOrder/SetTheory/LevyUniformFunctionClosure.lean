module

public import Foundation.FirstOrder.SetTheory.LevyUniformClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v
variable {ξ : Type u}

/-- The graph formula is single-valued, uniformly in every ZF model and
every assignment of its original parameters. Its output is variable zero. -/
def ZFFormulaSingleValued (φ : Semiformula ℒₛₑₜ ξ (k + 1)) : Prop :=
  ∀ (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙],
    ∀ (e : Fin k → V) (ε : ξ → V) (y z : V),
      Semiformula.Evalm V (y :> e) ε φ →
      Semiformula.Evalm V (z :> e) ε φ → y = z

/-- Totality of a graph formula, uniformly across ZF models and assignments. -/
def ZFFormulaTotal (φ : Semiformula ℒₛₑₜ ξ (k + 1)) : Prop :=
  ∀ (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙],
    ∀ (e : Fin k → V) (ε : ξ → V),
      ∃ y : V, Semiformula.Evalm V (y :> e) ε φ

namespace IsLevyFormula

/-- The domain of a positive Sigma graph has the same uniform Sigma
classification. This is unrestricted projection, not bounded projection. -/
theorem domain {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (∃⁰ φ) :=
  hφ.exs

/-- Composition of two binary graph formulas is uniformly Sigma at the
same positive level. The witness is the intermediate function value. -/
theorem composeGraph {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ 2}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u,v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1)
      ((∃⁰ (φ.subst ![#0, #2] ⋏ ψ.subst ![#1, #0])) : Semiformula ℒₛₑₜ ξ 2) :=
  ((hφ.rew (Rew.subst ![#0, #2])).and
    (hψ.rew (Rew.subst ![#1, #0]))).exs

/-- Pulling a unary Sigma predicate back through a Sigma graph preserves
its positive level, uniformly and without adding free names. For partial
graphs this formula asserts both existence and the predicate of the value. -/
theorem predicate_preimage {s : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)} {ψ : Semiformula ℒₛₑₜ ξ 1}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u,v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1)
      (∃⁰ (φ ⋏ ψ.subst (fun _ ↦ #0))) :=
  (hφ.and (hψ.rew (Rew.subst (fun _ ↦ #0)))).exs

/-- A uniformly single-valued Sigma graph with a uniformly Pi domain
has a uniformly Pi graph. The same normal form works in every model. -/
theorem partialGraph_isPi_of_domain {s : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hDomain : IsLevyFormula.{u,v} 𝚷 (s + 1) (∃⁰ φ))
    (hUnique : ZFFormulaSingleValued.{u,v} φ) :
    IsLevyFormula.{u,v} 𝚷 (s + 1) φ := by
  let dropCandidate : Fin (k + 1) → Semiterm ℒₛₑₜ ξ (k + 2) :=
    Fin.cases #0 (fun i ↦ #(i.succ.succ))
  let χ : Semiformula ℒₛₑₜ ξ (k + 2) := φ.subst dropCandidate
  have hχ : IsLevyFormula.{u,v} 𝚺 (s + 1) χ :=
    hφ.rew (Rew.subst dropCandidate)
  have hEq : IsLevyFormula.{u,v} 𝚷 (s + 1)
      (.rel Language.Set.Rel.eq ![#0, #1] : Semiformula ℒₛₑₜ ξ (k + 2)) :=
    IsLevyFormula.equal 𝚷 (s + 1) #0 #1
  have hCandidate : IsLevyFormula.{u,v} 𝚷 (s + 1)
      ((Rew.bShift ▹ (∃⁰ φ)) ⋏
        (∀⁰ (χ ➝ .rel Language.Set.Rel.eq ![#0, #1]))) :=
    (hDomain.rew Rew.bShift).and (IsLevyFormula.imp (Γ := 𝚷) hχ hEq).all
  apply hCandidate.of_equivalent
  intro V _ _ _ _ e ε
  have hSub (z : V) :
      Semiformula.Evalm V (z :> e) ε χ ↔
        Semiformula.Evalm V (z :> (e ·.succ)) ε φ := by
    change Semiformula.Evalm V (z :> e) ε (φ.subst dropCandidate) ↔ _
    rw [Semiformula.eval_substs]
    have he : (fun i ↦ (dropCandidate i).valm V (z :> e) ε) =
        (z :> (e ·.succ)) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [he]
  have hEqEval (z : V) :
      Semiformula.Evalm V (z :> e) ε
        (.rel Language.Set.Rel.eq ![#0, #1] : Semiformula ℒₛₑₜ ξ (k + 2)) ↔ z = e 0 := by
    simp [Semiformula.eval_rel, standardStructure]
  simp only [LogicalConnective.HomClass.map_and, Semiformula.eval_bShift',
    Semiformula.eval_ex, Semiformula.eval_all,
    LogicalConnective.HomClass.map_imply, hSub, hEqEval]
  change ((∃ z, Semiformula.Evalm V (z :> (e ·.succ)) ε φ) ∧
    ∀ z, Semiformula.Evalm V (z :> (e ·.succ)) ε φ → z = e 0) ↔
      Semiformula.Evalm V e ε φ
  have he : (e 0 :> (e ·.succ)) = e := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    rw [h z hz, he] at hz
    exact hz
  · intro h
    have h' : Semiformula.Evalm V (e 0 :> (e ·.succ)) ε φ := he.symm ▸ h
    exact ⟨⟨e 0, h'⟩, fun z hz ↦ hUnique V (e ·.succ) ε z (e 0) hz h'⟩

/-- Both uniform classifications of the graph follow from its Sigma
classification, single-valuedness, and the Pi half of its domain. -/
theorem partialGraph_isDelta_of_domain {s : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hDomain : IsLevyFormula.{u,v} 𝚷 (s + 1) (∃⁰ φ))
    (hUnique : ZFFormulaSingleValued.{u,v} φ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) φ ∧ IsLevyFormula.{u,v} 𝚷 (s + 1) φ :=
  ⟨hφ, hφ.partialGraph_isPi_of_domain hDomain hUnique⟩

/-- A uniformly total single-valued graph with a positive Sigma
classification has both classifications, with no separate domain premise. -/
theorem graph_isDelta {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hUnique : ZFFormulaSingleValued.{u,v} φ)
    (hTotal : ZFFormulaTotal.{u,v} φ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) φ ∧ IsLevyFormula.{u,v} 𝚷 (s + 1) φ := by
  have hTrue : IsLevyFormula.{u,v} 𝚷 (s + 1)
      (⊤ : Semiformula ℒₛₑₜ ξ k) :=
    (IsLevyFormula.of_bounded 𝚷 IsMembershipBounded.verum).of_zero
  have hDomain : IsLevyFormula.{u,v} 𝚷 (s + 1) (∃⁰ φ) := by
    apply hTrue.of_equivalent
    intro V _ _ _ _ e ε
    change True ↔ ∃ y : V, Semiformula.Evalm V (y :> e) ε φ
    exact ⟨fun _ ↦ hTotal V e ε, fun _ ↦ trivial⟩
  exact hφ.partialGraph_isDelta_of_domain hDomain hUnique

end IsLevyFormula

end LO.FirstOrder.SetTheory

