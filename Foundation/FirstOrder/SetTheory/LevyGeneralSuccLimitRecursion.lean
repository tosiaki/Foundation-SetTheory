module

public import Foundation.FirstOrder.SetTheory.LevySuccessorLimitRecursion
public import Foundation.FirstOrder.SetTheory.GeneralSuccLimitRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe u v
variable {ξ : Type u}

/-- Three raw recursion branches with input order (output, history, domain).
The successor and its negation search only inside the supplied domain.
The limit operation receives the actual range of the history. -/
def levyGeneralSuccLimitBodyFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step limit : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 3 :=
  (membershipBall #2 ⊥ ⋏ initial.subst ![#0]) ⋎
    (levySuccLimitSuccessorFormula step ⋎
      ((∼ membershipBall #2 ⊥) ⋏
        (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) ⋏
          (∃⁰ (boundedRangeGraph #0 #2 ⋏ limit.subst ![#1,#0])))))

/-- A fixed graph constructor for the actual total raw general
successor/limit step. No ordinal or function-validity guard is added. -/
def levyGeneralSuccLimitStepFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step limit : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  ∃⁰ (boundedDomainGraph #0 #2 ⋏
    (levyGeneralSuccLimitBodyFormula initial step limit).subst ![#1,#2,#0])

namespace IsLevyFormula

/-- Arbitrary limit operations preserve the same positive uniform Sigma
level, just as successor operations do. All branch tests remain bounded. -/
theorem generalSuccLimitBody {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u,v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step)
    (hLimit : IsLevyFormula.{u,v} 𝚺 (s + 1) limit) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyGeneralSuccLimitBodyFormula initial step limit) := by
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
  exact (hEmpty.and (hInitial.rew (Rew.subst ![#0]))).or
    (hStep.succLimitSuccessor.or
      (hNonempty.and (hNoSucc.and
        (hRange.and (hLimit.rew (Rew.subst ![#1,#0]))).exs)))

/-- A single formula, with the original free names, defines the general
raw step at every positive Sigma level of its three component graphs. -/
theorem generalSuccLimitStep {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u,v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step)
    (hLimit : IsLevyFormula.{u,v} 𝚺 (s + 1) limit) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyGeneralSuccLimitStepFormula initial step limit) := by
  have hDomain : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedDomainGraph #0 #2 : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDomainGraph_membershipBounded _ _)).of_zero
  exact (hDomain.and
    ((hInitial.generalSuccLimitBody hStep hLimit).rew (Rew.subst ![#1,#2,#0]))).exs

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Exact body semantics on arbitrary histories and domain candidates. -/
theorem eval_levyGeneralSuccLimitBodyFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step limit : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F H : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Evalm V e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (hLimit : ∀ e, Semiformula.Evalm V e ε limit ↔ e 0 = H (e 1))
    (e : Fin 3 → V) :
    Semiformula.Evalm V e ε (levyGeneralSuccLimitBodyFormula initial step limit) ↔
      (e 2 = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ e 2, e 2 = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (e 2 ≠ ∅ ∧ (∀ β ∈ e 2, e 2 ≠ succ β) ∧
          e 0 = H (range (e 1))) := by
  have hInit : Semiformula.Evalm V e ε (initial.subst ![#0]) ↔ e 0 = a := by
    rw [Semiformula.eval_substs,hInitial]
    rfl
  have hLim (B : V) :
      Semiformula.Evalm V (B :> e) ε (limit.subst ![#1,#0]) ↔ e 0 = H B := by
    rw [Semiformula.eval_substs,hLimit]
    rfl
  simp only [levyGeneralSuccLimitBodyFormula,LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
    eval_membershipBall,hInit,eval_levySuccLimitSuccessorFormula step F ε hStep,
    eval_boundedInsertGraph_iff,Semiformula.eval_ex,eval_boundedRangeGraph_iff,
    Semiterm.val_bvar,Matrix.cons_val_zero,hLim]
  change ((∀ x ∈ e 2, False) ∧ e 0 = a) ∨
    (∃ β ∈ e 2, e 2 = insert β β ∧ e 0 = F (value (e 1) β)) ∨
    ((¬ ∀ x ∈ e 2, False) ∧ (∀ β ∈ e 2, ¬ e 2 = insert β β) ∧
      ∃ B, B = range (e 1) ∧ e 0 = H B) ↔ _
  have hEmpty : (∀ x ∈ e 2, False) ↔ e 2 = ∅ := isEmpty_iff_eq_empty
  simp only [hEmpty,SetTheory.succ,exists_eq_left]

/-- Exact ambient semantics of the fixed graph, on all raw histories.
Bounding the predecessor test loses nothing: if D = succ β, then β ∈ D.
The proof uses Zermelo alone, hence also holds in every native ZF model. -/
theorem eval_levyGeneralSuccLimitStepFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step limit : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F H : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Evalm V e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (hLimit : ∀ e, Semiformula.Evalm V e ε limit ↔ e 0 = H (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyGeneralSuccLimitStepFormula initial step limit) ↔
      e 0 = generalSuccLimitStep a F H (e 1) := by
  have hBody (D : V) :
      Semiformula.Evalm V (D :> e) ε
        ((levyGeneralSuccLimitBodyFormula initial step limit).subst ![#1,#2,#0]) ↔
        (D = ∅ ∧ e 0 = a) ∨
          (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
          (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = H (range (e 1))) := by
    rw [Semiformula.eval_substs]
    exact eval_levyGeneralSuccLimitBodyFormula initial step limit a F H ε hInitial hStep hLimit _
  have hRaw : Semiformula.Evalm V e ε (levyGeneralSuccLimitStepFormula initial step limit) ↔
      (domain (e 1) = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ domain (e 1), domain (e 1) = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (domain (e 1) ≠ ∅ ∧
          (∀ β ∈ domain (e 1), domain (e 1) ≠ succ β) ∧
          e 0 = H (range (e 1))) := by
    simp only [levyGeneralSuccLimitStepFormula,Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and,eval_boundedDomainGraph_iff,
      Semiterm.val_bvar,Matrix.cons_val_zero,hBody]
    change (∃ D, D = domain (e 1) ∧
      ((D = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = H (range (e 1))))) ↔ _
    simp only [exists_eq_left]
  rw [hRaw,generalSuccLimitStep_eq_iff]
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

/-- Uniformly total single-valued component graphs determine a raw step
function in each model. This is only metatheoretic choice of semantic
functions, never an object-level choice axiom or a new syntactic parameter. -/
private theorem generalUniformUnaryFunction (φ : Semiformula ℒₛₑₜ ξ 2)
    (hφ : ZFFormulaSingleValued.{u,v} φ ∧ ZFFormulaTotal.{u,v} φ)
    (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ F : V → V, ∀ e, Semiformula.Evalm V e ε φ ↔ e 0 = F (e 1) := by
  classical
  let F : V → V := fun r ↦ Classical.choose (hφ.2 V ![r] ε)
  have hF (r : V) : Semiformula.Evalm V (F r :> ![r]) ε φ :=
    Classical.choose_spec (hφ.2 V ![r] ε)
  refine ⟨F,?_⟩
  intro e
  have he : (e 0 :> ![e 1]) = e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  constructor
  · intro h
    exact hφ.1 V ![e 1] ε (e 0) (F (e 1)) (he.symm ▸ h) (hF (e 1))
  · intro h
    exact he ▸ (h.symm ▸ hF (e 1))

private theorem generalUniformInitialValue (φ : Semiformula ℒₛₑₜ ξ 1)
    (hφ : ZFFormulaSingleValued.{u,v} φ ∧ ZFFormulaTotal.{u,v} φ)
    (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ a : V, ∀ e, Semiformula.Evalm V e ε φ ↔ e 0 = a := by
  obtain ⟨a,ha⟩ := hφ.2 V ![] ε
  refine ⟨a,?_⟩
  intro e
  have he : (e 0 :> ![]) = e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  constructor
  · intro h
    exact hφ.1 V ![] ε (e 0) a (he.symm ▸ h) ha
  · intro h
    exact he ▸ (h.symm ▸ ha)

private theorem generalUniformRawStep
    (initial : Semiformula ℒₛₑₜ ξ 1) (step limit : Semiformula ℒₛₑₜ ξ 2)
    (hInitial : ZFFormulaSingleValued.{u,v} initial ∧ ZFFormulaTotal.{u,v} initial)
    (hStep : ZFFormulaSingleValued.{u,v} step ∧ ZFFormulaTotal.{u,v} step)
    (hLimit : ZFFormulaSingleValued.{u,v} limit ∧ ZFFormulaTotal.{u,v} limit)
    (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ G : V → V, ∀ e,
      Semiformula.Evalm V e ε (levyGeneralSuccLimitStepFormula initial step limit) ↔
        e 0 = G (e 1) := by
  obtain ⟨a,ha⟩ := generalUniformInitialValue initial hInitial V ε
  obtain ⟨F,hF⟩ := generalUniformUnaryFunction step hStep V ε
  obtain ⟨H,hH⟩ := generalUniformUnaryFunction limit hLimit V ε
  exact ⟨generalSuccLimitStep a F H,
    eval_levyGeneralSuccLimitStepFormula initial step limit a F H ε ha hF hH⟩

/-- Total single-valued component graphs give a total single-valued raw
general recursion-step graph, uniformly over all native ZF models. -/
theorem levyGeneralSuccLimitStepFormula_functional
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : ZFFormulaSingleValued.{u,v} initial ∧ ZFFormulaTotal.{u,v} initial)
    (hStep : ZFFormulaSingleValued.{u,v} step ∧ ZFFormulaTotal.{u,v} step)
    (hLimit : ZFFormulaSingleValued.{u,v} limit ∧ ZFFormulaTotal.{u,v} limit) :
    ZFFormulaSingleValued.{u,v} (levyGeneralSuccLimitStepFormula initial step limit) ∧
      ZFFormulaTotal.{u,v} (levyGeneralSuccLimitStepFormula initial step limit) := by
  constructor
  · intro V _ _ _ _ e ε y z hy hz
    obtain ⟨G,hG⟩ := generalUniformRawStep initial step limit hInitial hStep hLimit V ε
    exact ((hG (y :> e)).mp hy).trans ((hG (z :> e)).mp hz).symm
  · intro V _ _ _ _ e ε
    obtain ⟨G,hG⟩ := generalUniformRawStep initial step limit hInitial hStep hLimit V ε
    exact ⟨G (e 0),(hG (G (e 0) :> e)).mpr rfl⟩

namespace IsLevyFormula

/-- The raw step graph is uniformly Delta at the same positive level when
the three supplied graphs are uniformly total and single-valued. -/
theorem generalSuccLimitStep_delta {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u,v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step)
    (hLimit : IsLevyFormula.{u,v} 𝚺 (s + 1) limit)
    (hInitialFunction : ZFFormulaSingleValued.{u,v} initial ∧ ZFFormulaTotal.{u,v} initial)
    (hStepFunction : ZFFormulaSingleValued.{u,v} step ∧ ZFFormulaTotal.{u,v} step)
    (hLimitFunction : ZFFormulaSingleValued.{u,v} limit ∧ ZFFormulaTotal.{u,v} limit) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyGeneralSuccLimitStepFormula initial step limit) ∧
      IsLevyFormula.{u,v} 𝚷 (s + 1) (levyGeneralSuccLimitStepFormula initial step limit) := by
  have hFunction := levyGeneralSuccLimitStepFormula_functional
    hInitialFunction hStepFunction hLimitFunction
  exact (hInitial.generalSuccLimitStep hStep hLimit).graph_isDelta hFunction.1 hFunction.2

end IsLevyFormula

end LO.FirstOrder.SetTheory

