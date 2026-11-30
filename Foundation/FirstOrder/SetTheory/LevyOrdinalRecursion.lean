module

public import Foundation.FirstOrder.SetTheory.LevySetOperationGraphs
public import Foundation.FirstOrder.SetTheory.RecursionDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem ordinalRecursionHistory_iff (F : V → V) (α f : V) :
    (∃ B : V, f ∈ B ^ α ∧
      ∀ β ∈ α, value f β = F (f ↾ β)) ↔
        IsOrdinal.IsRecursionFunctionGraph F α f := by
  constructor
  · rintro ⟨B,hf,hStep⟩
    letI : IsFunction f := IsFunction.of_mem hf
    have hDom := domain_eq_of_mem_function hf
    refine ⟨inferInstance,hDom,?_⟩
    intro β hβ
    refine ⟨F (f ↾ β),?_,rfl⟩
    exact (IsFunction.value_eq_iff_kpair_mem (hDom.symm ▸ hβ)).mp (hStep β hβ)
  · rintro ⟨hf,hDom,hStep⟩
    letI : IsFunction f := hf
    have hMem : f ∈ range f ^ α := by
      simpa only [hDom] using IsFunction.mem_function f
    refine ⟨range f,hMem,?_⟩
    intro β hβ
    obtain ⟨z,hz,hF⟩ := hStep β hβ
    exact (value_eq_of_kpair_mem hMem hz).trans hF

namespace LevyDefinable

/-- A recursion history has the same positive Sigma complexity as its
step graph. The certificate existentially supplies a range bound, and its
stage equations are quantified only over the supplied history domain. -/
theorem ordinalRecursionHistory {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsRecursionFunctionGraph F (e 1) (e 0)) := by
  let G : Fin 2 → (Fin 2 → V) → V :=
    ![fun e ↦ value (e 1) (e 0),fun e ↦ (e 1) ↾ (e 0)]
  have hG : ∀ i, IsSigmaDefinable (s + 1) (fun e ↦ e 0 = G i (e ·.succ)) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z ↦ Fin.elim0 z) j) i
    · exact (valueGraph 𝚺 (s + 1)).reindex ![0,2,1]
    · exact (restrictGraph s).reindex ![0,2,1]
  have hStage : IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ value (e 1) (e 0) = F ((e 1) ↾ (e 0))) := by
    simpa only [G,Matrix.cons_val_zero,Matrix.cons_val_succ] using hF.substitution hG
  have hAll : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦
        ∀ β ∈ e 2, value (e 1) β = F ((e 1) ↾ β)) := by
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_succ] using
      (hStage.reindex (![0,2] : Fin 2 → Fin 4)).ball (2 : Fin 3)
  have hFunction : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 1 ∈ e 0 ^ e 2) :=
    (functionMembership 𝚺 (s + 1)).reindex ![1,2,0]
  have hExists := (hFunction.and hAll).exs
  exact hExists.of_iff (fun e ↦ ordinalRecursionHistory_iff F (e 1) (e 0))

/-- Evaluating the step on a certified earlier graph adds only one
existential history witness, so it preserves the positive Sigma level. -/
theorem ordinalRecursionValue {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsTransfiniteRecursionValueOfFunction F (e 1) (e 0)) := by
  have hHistory : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ IsOrdinal.IsRecursionFunctionGraph F (e 2) (e 0)) :=
    hF.ordinalRecursionHistory.reindex ![0,2]
  have hStep : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 1 = F (e 0)) :=
    hF.reindex ![1,0]
  exact (hHistory.and hStep).exs.of_iff (fun _ ↦ Iff.rfl)

/-- The ordinal-guarded recursion-value graph has the same positive Sigma
complexity as the step graph. No claim is made about the arbitrary default
of the totalized recursion function on nonordinals. -/
theorem ordinalRecursionGraph {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsTransfiniteRecursionValue F (e 0) (e 1)) := by
  have hOrd : IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal (e 1)) :=
    (LevyDefinable.isOrdinal 𝚺 (s + 1)).reindex (fun _ ↦ 1)
  apply (hOrd.and hF.ordinalRecursionValue).of_iff
  intro e
  constructor
  · rintro ⟨hα,hValue⟩
    exact ⟨hα,(IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      F hF.to_definable hα).mp hValue⟩
  · rintro ⟨hα,hValue⟩
    exact ⟨hα,(IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      F hF.to_definable hα).mpr hValue⟩

/-- The domain of ordinal recursion is the bounded ordinal predicate.
Consequently a positive Sigma step yields a Delta graph for the recursion. -/
theorem ordinalRecursionGraph_delta {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsDeltaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsTransfiniteRecursionValue F (e 0) (e 1)) := by
  have hDomain : IsPiDefinable (s + 1)
      (fun e : Fin 1 → V ↦ ∃ y, IsOrdinal.IsTransfiniteRecursionValue F y (e 0)) :=
    (LevyDefinable.isOrdinal 𝚷 (s + 1)).of_iff (fun _ ↦ by
      simp [IsOrdinal.IsTransfiniteRecursionValue])
  exact LevyDefinable.partialGraph_isDelta_of_domain
    (R := fun e y ↦ IsOrdinal.IsTransfiniteRecursionValue F y (e 0))
    hF.ordinalRecursionGraph hDomain (fun _ _ _ hy hz ↦ hy.2.trans hz.2.symm)

end LevyDefinable
end LO.FirstOrder.SetTheory

