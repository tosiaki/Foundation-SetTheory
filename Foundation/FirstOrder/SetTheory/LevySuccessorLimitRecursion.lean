module

public import Foundation.FirstOrder.SetTheory.LevyUniformOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.BoundedSetConstructions
public import Foundation.FirstOrder.SetTheory.RecursionLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v
variable {ξ : Type u}

/-- The successor branch only searches inside the domain: every predecessor
of a successor set belongs to that successor, even for nonordinal inputs. -/
def levySuccLimitSuccessorFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 3 :=
  membershipBex #2 (boundedInsertGraph #3 #0 #0 ⋏
    (∃⁰ (boundedValueGraph #0 #3 #1 ⋏ step.subst ![#2,#0])))

/-- The three branches have input order (output, history, domain). All
structural tests are literal bounded formulas; only operation values are
unrestricted witnesses. -/
def levySuccLimitBodyFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 3 :=
  (membershipBall #2 ⊥ ⋏ initial.subst ![#0]) ⋎
    (levySuccLimitSuccessorFormula step ⋎
      ((∼ membershipBall #2 ⊥) ⋏
        (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) ⋏
          (∃⁰ (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)))))

/-- A fixed graph formula for successor/limit recursion steps. It makes no
assumption that the supplied history is functional or has ordinal domain. -/
def levySuccLimitStepFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  ∃⁰ (boundedDomainGraph #0 #2 ⋏
    (levySuccLimitBodyFormula initial step).subst ![#1,#2,#0])

namespace IsLevyFormula

theorem succLimitSuccessor {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levySuccLimitSuccessorFormula step) := by
  have hSucc : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedInsertGraph #3 #0 #0 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedInsertGraph_membershipBounded _ _ _)).of_zero
  have hValue : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedValueGraph #0 #3 #1 : Semiformula ℒₛₑₜ ξ 5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedValueGraph_membershipBounded _ _ _)).of_zero
  exact (hSucc.and (hValue.and (hStep.rew (Rew.subst ![#2,#0]))).exs).bex #2

theorem succLimitBody {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u,v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levySuccLimitBodyFormula initial step) := by
  have hEmpty : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (membershipBall #2 ⊥ : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (.ball #2 .falsum)).of_zero
  have hNonempty : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (∼ membershipBall #2 ⊥ : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 ((IsMembershipBounded.ball #2 .falsum).neg)).of_zero
  have hNoSucc : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) :
        Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (.ball #2
      ((boundedInsertGraph_membershipBounded _ _ _).neg))).of_zero
  have hRange : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedRangeGraph #0 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  have hUnion : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedSUnionGraph #1 #0 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedSUnionGraph_membershipBounded _ _)).of_zero
  exact (hEmpty.and (hInitial.rew (Rew.subst ![#0]))).or
    (hStep.succLimitSuccessor.or
      (hNonempty.and (hNoSucc.and (hRange.and hUnion).exs)))

/-- Successor/limit step formation preserves every positive uniform Sigma
level. This is independent of the eventual ordinal recursion. -/
theorem succLimitStep {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u,v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levySuccLimitStepFormula initial step) := by
  have hDomain : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedDomainGraph #0 #2 : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDomainGraph_membershipBounded _ _)).of_zero
  exact (hDomain.and
    ((hInitial.succLimitBody hStep).rew (Rew.subst ![#1,#2,#0]))).exs

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_substitutedStep (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (t r : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) :
    Semiformula.Evalm V e ε (step.subst ![t,r]) ↔
      t.valm V e ε = F (r.valm V e ε) := by
  rw [Semiformula.eval_substs,hStep]
  rfl

theorem eval_levySuccLimitSuccessorFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 3 → V) :
    Semiformula.Evalm V e ε (levySuccLimitSuccessorFormula step) ↔
      ∃ β ∈ e 2, e 2 = succ β ∧ e 0 = F (value (e 1) β) := by
  simp only [levySuccLimitSuccessorFormula,eval_membershipBex,
    LogicalConnective.HomClass.map_and,eval_boundedInsertGraph_iff,
    Semiformula.eval_ex,eval_boundedValueGraph_iff,
    eval_substitutedStep step F ε hStep,Semiterm.val_bvar,
    Matrix.cons_val_zero]
  change (∃ β ∈ e 2, e 2 = insert β β ∧
    ∃ z, z = value (e 1) β ∧ e 0 = F z) ↔ _
  simp only [SetTheory.succ,exists_eq_left]

theorem eval_levySuccLimitBodyFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Evalm V e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 3 → V) :
    Semiformula.Evalm V e ε (levySuccLimitBodyFormula initial step) ↔
      (e 2 = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ e 2, e 2 = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (e 2 ≠ ∅ ∧ (∀ β ∈ e 2, e 2 ≠ succ β) ∧
          e 0 = ⋃ˢ range (e 1)) := by
  have hInit : Semiformula.Evalm V e ε (initial.subst ![#0]) ↔ e 0 = a := by
    rw [Semiformula.eval_substs,hInitial]
    rfl
  simp only [levySuccLimitBodyFormula,LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
    eval_membershipBall,hInit,eval_levySuccLimitSuccessorFormula step F ε hStep,
    eval_boundedInsertGraph_iff,Semiformula.eval_ex,eval_boundedRangeGraph_iff,
    eval_boundedSUnionGraph_iff,Semiterm.val_bvar,Matrix.cons_val_zero,
    ]
  change ((∀ x ∈ e 2, False) ∧ e 0 = a) ∨
    (∃ β ∈ e 2, e 2 = insert β β ∧ e 0 = F (value (e 1) β)) ∨
    ((¬ ∀ x ∈ e 2, False) ∧ (∀ β ∈ e 2, ¬ e 2 = insert β β) ∧
      ∃ B, B = range (e 1) ∧ e 0 = ⋃ˢ B) ↔ _
  have hEmpty : (∀ x ∈ e 2, False) ↔ e 2 = ∅ := isEmpty_iff_eq_empty
  simp only [hEmpty,SetTheory.succ,exists_eq_left]

/-- Exact agreement with the existing total successor/limit step, including
raw malformed histories. No default recursion value is classified here. -/
theorem eval_levySuccLimitStepFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Evalm V e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levySuccLimitStepFormula initial step) ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep a F (e 1) := by
  have hBody (D : V) :
      Semiformula.Evalm V (D :> e) ε
        ((levySuccLimitBodyFormula initial step).subst ![#1,#2,#0]) ↔
        (D = ∅ ∧ e 0 = a) ∨
          (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
          (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = ⋃ˢ range (e 1)) := by
    rw [Semiformula.eval_substs]
    exact eval_levySuccLimitBodyFormula initial step a F ε hInitial hStep _
  have hRaw : Semiformula.Evalm V e ε (levySuccLimitStepFormula initial step) ↔
      (domain (e 1) = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ domain (e 1), domain (e 1) = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (domain (e 1) ≠ ∅ ∧
          (∀ β ∈ domain (e 1), domain (e 1) ≠ succ β) ∧
          e 0 = ⋃ˢ range (e 1)) := by
    simp only [levySuccLimitStepFormula,Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and,eval_boundedDomainGraph_iff,
      Semiterm.val_bvar,Matrix.cons_val_zero,hBody]
    change (∃ D, D = domain (e 1) ∧
      ((D = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = ⋃ˢ range (e 1)))) ↔ _
    simp only [exists_eq_left]
  rw [hRaw,IsOrdinal.succLimitRecursionStep_eq_iff]
  have hBound (β : V) (h : domain (e 1) = succ β) : β ∈ domain (e 1) :=
    h.symm ▸ mem_succ_self β
  constructor
  · rintro (h | ⟨β,_hb,hβ,hy⟩ | ⟨hne,hAll,hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β,hβ,hy⟩)
    · exact Or.inr (Or.inr ⟨hne,fun β hβ ↦ hAll β (hBound β hβ) hβ,hy⟩)
  · rintro (h | ⟨β,hβ,hy⟩ | ⟨hne,hAll,hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β,hBound β hβ,hβ,hy⟩)
    · exact Or.inr (Or.inr ⟨hne,fun β _hb ↦ hAll β,hy⟩)

end Semantics

namespace IsOrdinal
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Changing a successor operation away from the actual earlier values
does not change a successor/limit hierarchy on ordinal inputs. This lets
complexity proofs totalize a typed operation without changing the original
hierarchy or its unsupported defaults off the ordinals. -/
theorem succLimit_values_eq_of_step_agrees (a : V) (F G : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hG : ℒₛₑₜ-function₁[V] G)
    (hAgree : ∀ β, IsOrdinal β →
      G (transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β) =
        F (transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β))
    {α : V} (hα : IsOrdinal α) :
    transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α =
      transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α := by
  have hValuesF := transfiniteRecursionValueFn_definable _
    (succLimitRecursionStep_definable a F hF)
  have hValuesG := transfiniteRecursionValueFn_definable _
    (succLimitRecursionStep_definable a G hG)
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦
      transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α =
        transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α) :=
    Language.DefinableRel.comp (P := Eq) hValuesG hValuesF
  have hAll : ∀ α : Ordinal V,
      transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α.val =
        transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α.val := by
    apply transfinite_induction (P := fun α ↦
      transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α =
        transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α) hP
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz,succLimitRecursionStep_zero_transfiniteRecursionValueFn a G hG,
        succLimitRecursionStep_zero_transfiniteRecursionValueFn a F hF]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β,he⟩ := hs
      have hb : β ∈ α.val := he.symm ▸ mem_succ_self β
      have hβ := α.ordinal.of_mem hb
      rw [he,succLimitRecursionStep_successor_transfiniteRecursionValueFn a G hG hβ,
        succLimitRecursionStep_successor_transfiniteRecursionValueFn a F hF hβ,
        ih ⟨β,hβ⟩ (Ordinal.lt_def.mpr hb),hAgree β hβ]
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal,hz,hs⟩
      apply mem_ext
      intro x
      rw [mem_succLimitRecursionValue_limit a G hG hl,
        mem_succLimitRecursionValue_limit a F hF hl]
      constructor
      · rintro ⟨β,hb,hx⟩
        exact ⟨β,hb,(ih ⟨β,α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)) ▸ hx⟩
      · rintro ⟨β,hb,hx⟩
        exact ⟨β,hb,(ih ⟨β,α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)).symm ▸ hx⟩
  exact hAll ⟨α,hα⟩

end IsOrdinal
end LO.FirstOrder.SetTheory

