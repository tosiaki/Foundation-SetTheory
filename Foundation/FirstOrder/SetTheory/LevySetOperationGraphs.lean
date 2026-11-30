module

public import Foundation.FirstOrder.SetTheory.LevyFunctionClosure
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private def levyBoundedInter : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0
    (.rel Language.Set.Rel.mem ![#0,#2] ⋏ .rel Language.Set.Rel.mem ![#0,#3]) ⋏
  membershipBall #1
    (.rel Language.Set.Rel.mem ![#0,#3] ➝ .rel Language.Set.Rel.mem ![#0,#1])

private theorem levyBoundedInter_bounded : IsMembershipBounded levyBoundedInter :=
  .and (.ball #0 (.and (.rel _ _) (.rel _ _)))
    (.ball #1 ((IsMembershipBounded.rel _ _).imp (.rel _ _)))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem levyBoundedInter_eval (e : Fin 3 → V) :
    Semiformula.Evalm V e Empty.elim levyBoundedInter ↔ e 0 = e 1 ∩ e 2 := by
  have hEval : Semiformula.Evalm V e Empty.elim levyBoundedInter ↔
      (∀ x ∈ e 0, x ∈ e 1 ∧ x ∈ e 2) ∧
        ∀ x ∈ e 1, x ∈ e 2 → x ∈ e 0 := by
    simp only [levyBoundedInter, LogicalConnective.HomClass.map_and]
    rw [eval_membershipBall, eval_membershipBall]
    simp [Semiformula.eval_rel, standardStructure]
  rw [hEval]
  constructor
  · rintro ⟨hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_inter_iff]
    exact ⟨hLeft x,fun h ↦ hRight x h.1 h.2⟩
  · intro h
    rw [h]
    exact ⟨fun _ hx ↦ mem_inter_iff.mp hx,fun _ hx hy ↦ mem_inter_iff.mpr ⟨hx,hy⟩⟩

namespace LevyDefinable

omit [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem of_bounded_definition (Γ : Polarity) (s : ℕ)
    (φ : Semisentence ℒₛₑₜ k) (hφ : IsMembershipBounded φ)
    (P : (Fin k → V) → Prop)
    (hP : ∀ e, Semiformula.Evalm V e Empty.elim φ ↔ P e) :
    LevyDefinable Γ s P :=
  ((LevyDefinable.of_bounded (Γ := Γ) hφ Empty.elim).of_iff hP).of_zero

omit [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
/-- The ordinal predicate has a literal bounded definition. -/
theorem isOrdinal (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 1 → V ↦ IsOrdinal (e 0)) :=
  of_bounded_definition Γ s IsOrdinal.dfn isOrdinal_membershipBounded _
    (fun _ ↦ by simp)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Membership in a supplied function space has a literal bounded graph. -/
theorem functionMembership (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 ∈ e 2 ^ e 1) :=
  of_bounded_definition Γ s boundedFunction boundedFunction_membershipBounded _
    (fun e ↦ eval_boundedFunction_iff e)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The complete domain of any raw relation has a bounded graph. -/
theorem domainGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 2 → V ↦ e 0 = LO.FirstOrder.SetTheory.domain (e 1)) :=
  of_bounded_definition Γ s boundedDomain boundedDomain_membershipBounded _
    (fun e ↦ eval_boundedDomainGraph_iff #0 #1 e Empty.elim)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The complete range of any raw relation has a bounded graph. -/
theorem rangeGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 2 → V ↦ e 0 = range (e 1)) :=
  of_bounded_definition Γ s boundedRange boundedRange_membershipBounded _
    (fun e ↦ eval_boundedRangeGraph_iff #0 #1 e Empty.elim)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The repository's total relation-value operation has a bounded graph,
without assuming that its input relation is functional. -/
theorem valueGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 = value (e 1) (e 2)) :=
  of_bounded_definition Γ s boundedValue boundedValue_membershipBounded _
    (fun e ↦ eval_boundedValueGraph_iff #0 #1 #2 e Empty.elim)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The Cartesian product operation has a bounded graph. -/
theorem prodGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 = e 1 ×ˢ e 2) :=
  of_bounded_definition Γ s boundedProd boundedProd_membershipBounded _
    (fun e ↦ eval_boundedProdGraph_iff #0 #1 #2 e Empty.elim)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Binary intersection has a bounded graph. -/
theorem interGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 = e 1 ∩ e 2) :=
  of_bounded_definition Γ s levyBoundedInter levyBoundedInter_bounded _ levyBoundedInter_eval

/-- Restriction is Sigma-definable at every positive level. The proof uses
its exact definition on arbitrary raw relations, not only functions. -/
theorem restrictGraph (s : ℕ) :
    IsSigmaDefinable (s + 1) (fun e : Fin 3 → V ↦ e 0 = (e 1) ↾ (e 2)) := by
  have hRange : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 0 = range (e 1)) :=
    (rangeGraph 𝚺 (s + 1)).reindex ![0,1]
  have hProd : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 0 = e 2 ×ˢ range (e 1)) := by
    let G : Fin 2 → (Fin 2 → V) → V :=
      ![fun e ↦ e 1, fun e ↦ range (e 0)]
    have hG : ∀ i, IsSigmaDefinable (s + 1) (fun e ↦ e 0 = G i (e ·.succ)) := by
      intro i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z ↦ Fin.elim0 z) j) i
      · exact LevyDefinable.equal 𝚺 (s + 1) 0 2
      · exact hRange
    simpa only [G,Matrix.cons_val_zero,Matrix.cons_val_succ] using
      LevyDefinable.function_substitution (F := fun e : Fin 2 → V ↦ e 0 ×ˢ e 1)
        (prodGraph 𝚺 (s + 1)) hG
  let G : Fin 2 → (Fin 2 → V) → V :=
    ![fun e ↦ e 0, fun e ↦ e 1 ×ˢ range (e 0)]
  have hG : ∀ i, IsSigmaDefinable (s + 1) (fun e ↦ e 0 = G i (e ·.succ)) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z ↦ Fin.elim0 z) j) i
    · exact LevyDefinable.equal 𝚺 (s + 1) 0 1
    · exact hProd
  simpa only [G,Matrix.cons_val_zero,Matrix.cons_val_succ,restrict] using
    LevyDefinable.function_substitution (F := fun e : Fin 2 → V ↦ e 0 ∩ e 1)
      (interGraph 𝚺 (s + 1)) hG

end LevyDefinable
end LO.FirstOrder.SetTheory

