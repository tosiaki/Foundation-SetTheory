module

public import Foundation.FirstOrder.SetTheory.RecursionLimit
public import Foundation.FirstOrder.SetTheory.MembershipRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Successor/limit recursion with an arbitrary operation on the set of
earlier values at a limit. The raw step has no ordinal-validity guard. -/
noncomputable def generalSuccLimitStep (a : V) (F H : V → V) (r : V) : V := by
  classical
  by_cases h0 : domain r = ∅
  · exact a
  · by_cases hs : ∃ β : V, domain r = succ β
    · exact F (value r (Classical.choose hs))
    · exact H (range r)

/-- The selected successor is unique by injectivity of ordinal successor,
so the graph has a choice-free three-branch characterization. -/
theorem generalSuccLimitStep_eq_iff (a : V) (F H : V → V) (r y : V) :
    y = generalSuccLimitStep a F H r ↔
      (domain r = ∅ ∧ y = a) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = H (range r)) := by
  classical
  constructor
  · intro hy
    by_cases h0 : domain r = ∅
    · exact Or.inl ⟨h0,by simpa [generalSuccLimitStep,h0] using hy⟩
    · right
      by_cases hs : ∃ β : V, domain r = succ β
      · exact Or.inl ⟨Classical.choose hs,Classical.choose_spec hs,
          by simpa [generalSuccLimitStep,h0,hs] using hy⟩
      · exact Or.inr ⟨h0,fun β hβ ↦ hs ⟨β,hβ⟩,
          by simpa [generalSuccLimitStep,h0,hs] using hy⟩
  · rintro (⟨h0,hy⟩ | ⟨β,hβ,hy⟩ | ⟨h0,hs,hy⟩)
    · simpa [generalSuccLimitStep,h0] using hy
    · have hs : ∃ γ : V, domain r = succ γ := ⟨β,hβ⟩
      have hChoose : Classical.choose hs = β :=
        succ_inj ((Classical.choose_spec hs).symm.trans hβ)
      have h0 : domain r ≠ (∅ : V) := by
        intro h
        exact not_mem_empty (h ▸ hβ.symm ▸ mem_succ_self β)
      simpa [generalSuccLimitStep,h0,hs,hChoose] using hy
    · have hs' : ¬∃ β : V, domain r = succ β := by
        rintro ⟨β,hβ⟩
        exact hs β hβ
      simpa [generalSuccLimitStep,h0,hs'] using hy

instance generalSuccLimitStep.definable (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H) :
    ℒₛₑₜ-function₁[V] (generalSuccLimitStep a F H) := by
  letI := hF
  letI := hH
  have hGraph : ℒₛₑₜ-relation[V] (fun y r : V ↦
      (domain r = ∅ ∧ y = a) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = H (range r))) := by
    definability
  apply hGraph.of_iff
  intro e
  exact generalSuccLimitStep_eq_iff a F H (e 1) (e 0)

variable [V ⊧ₘ* 𝗭𝗙]

/-- Native replacement histories are the restriction of the actual
recursive-value class function, on arbitrary set inputs. -/
theorem IsOrdinal.transfiniteRecursionValueFnReplacementGraph_eq_classFunctionRestriction
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (α : V) :
    IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF α =
      classFunctionRestriction (IsOrdinal.transfiniteRecursionValueFn F)
        (IsOrdinal.transfiniteRecursionValueFn_definable F hF) α := by
  have h := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF α
  exact classFunctionRestriction_eq_of_graph
    (IsOrdinal.transfiniteRecursionValueFn_definable F hF) h.1 h.2.1 h.2.2

instance IsOrdinal.transfiniteRecursionValueFnReplacementGraph_definable
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF) := by
  have hEq : IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF =
      classFunctionRestriction (IsOrdinal.transfiniteRecursionValueFn F)
        (IsOrdinal.transfiniteRecursionValueFn_definable F hF) := by
    funext α
    exact IsOrdinal.transfiniteRecursionValueFnReplacementGraph_eq_classFunctionRestriction F hF α
  rw [hEq]
  exact classFunctionRestriction.definable _ _

/-- Range membership is exact on every set domain, not only on ordinals. -/
theorem mem_range_transfiniteRecursionValueFnReplacementGraph
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (α y : V) :
    y ∈ range (IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF α) ↔
      ∃ β ∈ α, y = IsOrdinal.transfiniteRecursionValueFn F β := by
  have h := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF α
  constructor
  · intro hy
    obtain ⟨β,hβy⟩ := mem_range_iff.mp hy
    have hβα : β ∈ α := h.2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ⟨β,hβα,(h.2.2 β hβα y).mp hβy⟩
  · rintro ⟨β,hβ,hy⟩
    exact mem_range_iff.mpr ⟨β,(h.2.2 β hβ y).mpr hy⟩

theorem generalSuccLimitValue_zero (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H) :
    IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) 0 = a := by
  let G : V → V := generalSuccLimitStep a F H
  have hG := generalSuccLimitStep.definable a F H hF hH
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec G hG (0 : V)
  rw [← IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG IsOrdinal.zero]
  exact ((generalSuccLimitStep_eq_iff a F H _ a).mpr
    (Or.inl ⟨by simpa only [zero_def] using hr.2.1,rfl⟩)).symm

theorem generalSuccLimitValue_succ (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H)
    {α : V} (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) (succ α) =
      F (IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) α) := by
  let G : V → V := generalSuccLimitStep a F H
  have hG := generalSuccLimitStep.definable a F H hF hH
  let r : V := IsOrdinal.transfiniteRecursionValueFnReplacementGraph G hG (succ α)
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec G hG (succ α)
  letI : IsFunction r := hr.1
  have hPair : ⟨α,IsOrdinal.transfiniteRecursionValueFn G α⟩ₖ ∈ r :=
    (hr.2.2 α (mem_succ_self α) _).mpr rfl
  have hValue : value r α = IsOrdinal.transfiniteRecursionValueFn G α :=
    value_eq_of_kpair_mem (IsFunction.mem_function r) hPair
  rw [← IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal
    G hG (IsOrdinal.succ (α := α))]
  exact ((generalSuccLimitStep_eq_iff a F H r _).mpr
    (Or.inr (Or.inl ⟨α,hr.2.1,congrArg F hValue.symm⟩))).symm

/-- At a nonzero limit the chosen limit operation receives exactly the
set of earlier values, with no enumeration or choice of that set. -/
theorem generalSuccLimitValue_limit (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H)
    {α : V} (hα : IsLimitOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) α =
      H (range (IsOrdinal.transfiniteRecursionValueFnReplacementGraph
        (generalSuccLimitStep a F H) (generalSuccLimitStep.definable a F H hF hH) α)) := by
  let G : V → V := generalSuccLimitStep a F H
  have hG := generalSuccLimitStep.definable a F H hF hH
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec G hG α
  rw [← IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG hα.1]
  apply ((generalSuccLimitStep_eq_iff a F H _ _).mpr ?_).symm
  exact Or.inr (Or.inr ⟨by simpa only [hr.2.1] using hα.2.1,
    fun β hβ ↦ hα.2.2 ⟨β,hr.2.1.symm.trans hβ⟩,rfl⟩)

end LO.FirstOrder.SetTheory
