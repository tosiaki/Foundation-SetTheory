module

public import Foundation.FirstOrder.Basic.BinderNotation

@[expose] public section
namespace LO.FirstOrder.Semiformula

variable {L : Language} {ξ M : Type*} [s : Structure L M]
  {n m : ℕ} {e : Fin m → M} {ε : ξ → M}

/-- A family of graph formulas can be evaluated at its supplied outputs,
at any arity. The outputs are explicit; no choice of witnesses is needed.
This specializes the universal-implication semantics of nestFormulae. -/
theorem eval_nestFormulae_of_eq
    {φ : Semiformula L ξ n} {Ψ : Fin n → Semiformula L ξ (m + 1)}
    (a : Fin n → M)
    (hΨ : ∀ i x, Eval s (x :> e) ε (Ψ i) ↔ x = a i) :
    Eval s e ε (φ.nestFormulae Ψ) ↔ Eval s a ε φ := by
  rw [eval_nestFormulae]
  constructor
  · intro h
    exact h a (fun i ↦ (hΨ i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext (fun i ↦ (hΨ i (v i)).mp (hv i))
    simpa only [hva] using h

/-- The corresponding graph-family evaluation with an unchanged output
coordinate. No arity-specific tuple expansion is required. -/
theorem eval_nestFormulaeFunc_of_eq
    {φ : Semiformula L ξ (n + 1)} {Ψ : Fin n → Semiformula L ξ (m + 1)}
    {z : M} (a : Fin n → M)
    (hΨ : ∀ i x, Eval s (x :> e) ε (Ψ i) ↔ x = a i) :
    Eval s (z :> e) ε (φ.nestFormulaeFunc Ψ) ↔ Eval s (z :> a) ε φ := by
  rw [eval_nestFormulaeFunc]
  constructor
  · intro h
    exact h a (fun i ↦ (hΨ i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext (fun i ↦ (hΨ i (v i)).mp (hv i))
    simpa only [hva] using h

section EqualityGraphs
variable [L.Eq] [Structure.Eq L M]

/-- Explicitly evaluate a graph-formula call on bound-variable
projections, uniformly in the number of arguments. -/
theorem eval_nestFormulae_eqBvars {φ : Semiformula L ξ n}
    (ι : Fin n → Fin m) :
    Eval s e ε (φ.nestFormulae (fun i ↦ “#0 = #(ι i).succ”)) ↔
      Eval s (e ∘ ι) ε φ := by
  apply eval_nestFormulae_of_eq (e ∘ ι)
  intro i x
  simp

/-- The bound-variable projection specialization for function graphs,
with the output coordinate left unchanged. -/
theorem eval_nestFormulaeFunc_eqBvars {φ : Semiformula L ξ (n + 1)}
    {z : M} (ι : Fin n → Fin m) :
    Eval s (z :> e) ε (φ.nestFormulaeFunc (fun i ↦ “#0 = #(ι i).succ”)) ↔
      Eval s (z :> (e ∘ ι)) ε φ := by
  apply eval_nestFormulaeFunc_of_eq (e ∘ ι)
  intro i x
  simp

end EqualityGraphs

end LO.FirstOrder.Semiformula
