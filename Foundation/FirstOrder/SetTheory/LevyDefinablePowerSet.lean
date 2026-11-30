module

public import Foundation.FirstOrder.SetTheory.LevyGodelClosure
public import Foundation.FirstOrder.SetTheory.LevyUniformFunctionClosure
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.LevyGodelClosureComplexity
public import Foundation.FirstOrder.SetTheory.InternalGodelHullCharacterization

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v
variable {ξ : Type u}

/-- The native generation seed consists of the carrier together with
the carrier itself as a distinguished input. Both inclusions are bounded. -/
def boundedDefSeedGraph (S A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall S
    (.rel Language.Set.Rel.mem ![#0,Rew.bShift A] ⋎
      .rel Language.Set.Rel.eq ![#0,Rew.bShift A]) ⋏
  (membershipBall A (.rel Language.Set.Rel.mem ![#0,Rew.bShift S]) ⋏
    .rel Language.Set.Rel.mem ![A,S])

/-- Extract all subsets of the carrier from a supplied whole operation
hull. This is bounded separation, not a quantifier over a power set. -/
def boundedDefSelectionGraph (D A H : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall D
    (.rel Language.Set.Rel.mem ![#0,Rew.bShift H] ⋏
      membershipBall #0 (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 A])) ⋏
  membershipBall H
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 A]) ➝
      .rel Language.Set.Rel.mem ![#0,Rew.bShift D])

/-- The transitive-carrier guard with an arbitrary supplied term. -/
def boundedDefCarrier (A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall A (membershipBall #0
    (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 A]))

theorem boundedDefSeedGraph_membershipBounded (S A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDefSeedGraph S A) :=
  .and (.ball S (.or (.rel _ _) (.rel _ _)))
    (.and (.ball A (.rel _ _)) (.rel _ _))

theorem boundedDefSelectionGraph_membershipBounded (D A H : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDefSelectionGraph D A H) :=
  .and (.ball D (.and (.rel _ _) (.ball #0 (.rel _ _))))
    (.ball H ((IsMembershipBounded.ball #0 (.rel _ _)).imp (.rel _ _)))

theorem boundedDefCarrier_membershipBounded (A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDefCarrier A) :=
  .ball A (.ball #0 (.rel _ _))

section BoundedSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedDefSeedGraph (S A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDefSeedGraph S A) ↔
      S.valm V e ε = A.valm V e ε ∪ {A.valm V e ε} := by
  have hRaw : Semiformula.Evalm V e ε (boundedDefSeedGraph S A) ↔
      (∀ z ∈ S.valm V e ε, z ∈ A.valm V e ε ∨ z = A.valm V e ε) ∧
      (∀ z ∈ A.valm V e ε, z ∈ S.valm V e ε) ∧ A.valm V e ε ∈ S.valm V e ε := by
    rw [boundedDefSeedGraph,LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_and,eval_membershipBall,eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_or,Semiformula.eval_rel₂,
      Semiterm.val_bShift,Semiterm.val_bvar]
    rfl
  rw [hRaw,mem_ext_iff]
  simp only [mem_union_iff,mem_singleton_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ z
    exact ⟨h₁ z,fun h ↦ h.elim (h₂ z) (fun hz ↦ hz ▸ h₃)⟩
  · intro h
    exact ⟨fun z hz ↦ (h z).mp hz,
      fun z hz ↦ (h z).mpr (Or.inl hz),
      (h _).mpr (Or.inr rfl)⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedDefSelectionGraph (D A H : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDefSelectionGraph D A H) ↔
      ∀ B : V, B ∈ D.valm V e ε ↔ B ∈ H.valm V e ε ∧ B ⊆ A.valm V e ε := by
  have hLift (B z : V) : (boundedLiftTerm 2 A).valm V (z :> B :> e) ε =
      A.valm V e ε := eval_boundedLiftTerm 2 ![z,B] e ε A
  have hRaw : Semiformula.Evalm V e ε (boundedDefSelectionGraph D A H) ↔
      (∀ B ∈ D.valm V e ε, B ∈ H.valm V e ε ∧ B ⊆ A.valm V e ε) ∧
      ∀ B ∈ H.valm V e ε, B ⊆ A.valm V e ε → B ∈ D.valm V e ε := by
    rw [boundedDefSelectionGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_imply,
      eval_membershipBall,Semiformula.eval_rel₂,hLift,
      Semiterm.val_bShift,Semiterm.val_bvar,Matrix.cons_val_zero]
    rfl
  rw [hRaw]
  exact ⟨fun h B ↦ ⟨h.1 B,fun hB ↦ h.2 B hB.1 hB.2⟩,
    fun h ↦ ⟨fun B hB ↦ (h B).mp hB,fun B hB hBA ↦ (h B).mpr ⟨hB,hBA⟩⟩⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedDefCarrier (A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDefCarrier A) ↔ IsTransitive (A.valm V e ε) := by
  have hLift (B z : V) : (boundedLiftTerm 2 A).valm V (z :> B :> e) ε =
      A.valm V e ε := eval_boundedLiftTerm 2 ![z,B] e ε A
  simp only [boundedDefCarrier,eval_membershipBall,Semiformula.eval_rel₂,
    Semiterm.val_bvar,Matrix.cons_val_zero,hLift,isTransitive_def,subset_def]
  rfl

end BoundedSemantics

def definablePowerSetCoreFormula : Semisentence ℒₛₑₜ 2 :=
  boundedDefCarrier #1 ⋏ (∃⁰ (∃⁰ (boundedDefSeedGraph #1 #3 ⋏
    (godelClosureFormula.subst ![#0,#1] ⋏ boundedDefSelectionGraph #2 #3 #0))))

/-- A single fixed native Def graph, restricted to transitive carriers.
The only new unrestricted witnesses are the seed and its entire hull;
all subset selection is membership-bounded. -/
def definablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ) ▹ definablePowerSetCoreFormula).subst ![D,A]

private theorem definablePowerSetCoreFormula_sigmaOne : IsLevyFormula.{0,v} 𝚺 1 definablePowerSetCoreFormula := by
  have hCarrier : IsLevyFormula.{0,v} 𝚺 1
      (boundedDefCarrier (#1 : Semiterm ℒₛₑₜ Empty 2)) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefCarrier_membershipBounded _)).of_zero
  have hSeed : IsLevyFormula.{0,v} 𝚺 1
      (boundedDefSeedGraph (#1 : Semiterm ℒₛₑₜ Empty 4) #3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSeedGraph_membershipBounded _ _)).of_zero
  have hSelection : IsLevyFormula.{0,v} 𝚺 1
      (boundedDefSelectionGraph (#2 : Semiterm ℒₛₑₜ Empty 4) #3 #0) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSelectionGraph_membershipBounded _ _ _)).of_zero
  exact hCarrier.and (hSeed.and
    ((godelClosureFormula_sigmaOne.rew (Rew.subst ![#0,#1])).and hSelection)).exs.exs

section CoreSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem eval_definablePowerSetCoreFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε definablePowerSetCoreFormula ↔
      IsTransitive (e 1) ∧ e 0 = definablePowerSet (e 1) := by
  have hSeed (S H : V) : Semiformula.Evalm V (H :> S :> e) ε
      (boundedDefSeedGraph #1 #3) ↔ S = e 1 ∪ {e 1} :=
    eval_boundedDefSeedGraph #1 #3 (H :> S :> e) ε
  have hHull (S H : V) : Semiformula.Evalm V (H :> S :> e) ε
      (godelClosureFormula.subst ![#0,#1]) ↔ H = godelClosure S := by
    rw [Semiformula.eval_substs]
    exact eval_godelClosureFormula _ ε
  have hSelection (S H : V) : Semiformula.Evalm V (H :> S :> e) ε
      (boundedDefSelectionGraph #2 #3 #0) ↔
        ∀ B : V, B ∈ e 0 ↔ B ∈ H ∧ B ⊆ e 1 :=
    eval_boundedDefSelectionGraph #2 #3 #0 (H :> S :> e) ε
  have hRaw : Semiformula.Evalm V e ε definablePowerSetCoreFormula ↔
      IsTransitive (e 1) ∧ ∃ S H : V, S = e 1 ∪ {e 1} ∧ H = godelClosure S ∧
        ∀ B : V, B ∈ e 0 ↔ B ∈ H ∧ B ⊆ e 1 := by
    simp only [definablePowerSetCoreFormula,LogicalConnective.HomClass.map_and,
      eval_boundedDefCarrier,Semiterm.val_bvar,Semiformula.eval_ex,hSeed,hHull,hSelection]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hA,S,H,rfl,rfl,hSelect⟩
    refine ⟨hA,mem_ext_iff.mpr (fun B ↦ ?_)⟩
    exact (hSelect B).trans (mem_definablePowerSet_iff_godelClosure hA).symm
  · rintro ⟨hA,hD⟩
    refine ⟨hA,e 1 ∪ {e 1},godelClosure (e 1 ∪ {e 1}),rfl,rfl,?_⟩
    intro B
    rw [hD,mem_definablePowerSet_iff_godelClosure hA]

/-- Exact agreement with the existing native-formula Def operation.
Neither the formula arity nor its depth is restricted to external naturals. -/
theorem eval_definablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (definablePowerSetFormula D A) ↔
      IsTransitive (A.valm V e ε) ∧ D.valm V e ε = definablePowerSet (A.valm V e ε) := by
  rw [definablePowerSetFormula,Semiformula.eval_substs,Semiformula.eval_map]
  exact eval_definablePowerSetCoreFormula _ _

/-- Totalize the transitive-carrier Def operation by the empty value
off its bounded domain. This default is used only on malformed histories. -/
noncomputable def transitiveDefinablePowerSet (A : V) : V := by
  classical
  exact if IsTransitive A then definablePowerSet A else ∅

theorem transitiveDefinablePowerSet_of_transitive {A : V} (hA : IsTransitive A) :
    transitiveDefinablePowerSet A = definablePowerSet A := by
  simp [transitiveDefinablePowerSet,hA]

theorem transitiveDefinablePowerSet_of_not_transitive {A : V} (hA : ¬IsTransitive A) :
    transitiveDefinablePowerSet A = ∅ := by
  simp [transitiveDefinablePowerSet,hA]

instance transitiveDefinablePowerSet.definable : ℒₛₑₜ-function₁[V] transitiveDefinablePowerSet := by
  have hd : ℒₛₑₜ-relation[V] (fun D A ↦
      (IsTransitive A ∧ D = definablePowerSet A) ∨ (¬IsTransitive A ∧ D = ∅)) := by
    definability
  apply hd.of_iff
  intro e
  change e 0 = transitiveDefinablePowerSet (e 1) ↔ _
  unfold transitiveDefinablePowerSet
  split_ifs <;> simp_all

end CoreSemantics

private theorem definablePowerSetCoreFormula_singleValued : ZFFormulaSingleValued.{0,v} definablePowerSetCoreFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_definablePowerSetCoreFormula (y :> e) ε).mp hy).2.trans
    ((eval_definablePowerSetCoreFormula (z :> e) ε).mp hz).2.symm

private theorem definablePowerSetCoreFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 definablePowerSetCoreFormula ∧ IsLevyFormula.{0,v} 𝚷 1 definablePowerSetCoreFormula := by
  have hDomain : IsLevyFormula.{0,v} 𝚷 1 (∃⁰ definablePowerSetCoreFormula) := by
    apply ((IsLevyFormula.of_bounded 𝚷
      (boundedDefCarrier_membershipBounded (#0 : Semiterm ℒₛₑₜ Empty 1))).of_zero).of_equivalent
    intro V _ _ _ _ e ε
    rw [eval_boundedDefCarrier,Semiformula.eval_ex]
    simp only [eval_definablePowerSetCoreFormula,Semiterm.val_bvar]
    exact ⟨fun h ↦ ⟨definablePowerSet (e 0),h,rfl⟩,fun ⟨_,h,_⟩ ↦ h⟩
  exact definablePowerSetCoreFormula_sigmaOne.partialGraph_isDelta_of_domain hDomain definablePowerSetCoreFormula_singleValued

theorem definablePowerSetFormula_sigmaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u,v} 𝚺 1 (definablePowerSetFormula D A) :=
  (definablePowerSetCoreFormula_sigmaOne.rew
    (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D,A])

theorem definablePowerSetFormula_deltaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u,v} 𝚺 1 (definablePowerSetFormula D A) ∧
      IsLevyFormula.{u,v} 𝚷 1 (definablePowerSetFormula D A) :=
  ⟨definablePowerSetFormula_sigmaOne D A,
    (definablePowerSetCoreFormula_deltaOne.2.rew
      (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D,A])⟩

def totalDefinablePowerSetCoreFormula : Semisentence ℒₛₑₜ 2 :=
  definablePowerSetCoreFormula ⋎ (∼ boundedDefCarrier #1 ⋏ membershipBall #0 ⊥)

/-- Fixed total graph of Def on transitive carriers and the empty-set
default otherwise, with arbitrary term arguments and free-name context. -/
def totalDefinablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ) ▹ totalDefinablePowerSetCoreFormula).subst ![D,A]

private theorem totalDefinablePowerSetCoreFormula_sigmaOne : IsLevyFormula.{0,v} 𝚺 1 totalDefinablePowerSetCoreFormula := by
  have hDefault : IsMembershipBounded
      (∼ boundedDefCarrier (#1 : Semiterm ℒₛₑₜ Empty 2) ⋏ membershipBall #0 ⊥) :=
    .and (boundedDefCarrier_membershipBounded _).neg (.ball #0 .falsum)
  exact definablePowerSetCoreFormula_sigmaOne.or ((IsLevyFormula.of_bounded 𝚺 hDefault).of_zero)

section TotalSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem eval_totalDefinablePowerSetCoreFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε totalDefinablePowerSetCoreFormula ↔
      e 0 = transitiveDefinablePowerSet (e 1) := by
  have hEmpty : Semiformula.Evalm V e ε (membershipBall #0 ⊥) ↔ e 0 = ∅ := by
    simp [mem_ext_iff]
  classical
  simp only [totalDefinablePowerSetCoreFormula,LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
    eval_definablePowerSetCoreFormula,eval_boundedDefCarrier,Semiterm.val_bvar,hEmpty]
  by_cases hA : IsTransitive (e 1) <;> simp [transitiveDefinablePowerSet,hA]

theorem eval_totalDefinablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (totalDefinablePowerSetFormula D A) ↔
      D.valm V e ε = transitiveDefinablePowerSet (A.valm V e ε) := by
  rw [totalDefinablePowerSetFormula,Semiformula.eval_substs,Semiformula.eval_map]
  exact eval_totalDefinablePowerSetCoreFormula _ _

end TotalSemantics

private theorem totalDefinablePowerSetCoreFormula_deltaOne :
    IsLevyFormula.{0,v} 𝚺 1 totalDefinablePowerSetCoreFormula ∧ IsLevyFormula.{0,v} 𝚷 1 totalDefinablePowerSetCoreFormula := by
  apply totalDefinablePowerSetCoreFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ _ e ε y z hy hz
    exact ((eval_totalDefinablePowerSetCoreFormula (y :> e) ε).mp hy).trans
      ((eval_totalDefinablePowerSetCoreFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ _ e ε
    exact ⟨transitiveDefinablePowerSet (e 0),
      (eval_totalDefinablePowerSetCoreFormula (transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

theorem totalDefinablePowerSetFormula_sigmaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u,v} 𝚺 1 (totalDefinablePowerSetFormula D A) :=
  (totalDefinablePowerSetCoreFormula_sigmaOne.rew
    (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D,A])

theorem totalDefinablePowerSetFormula_deltaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u,v} 𝚺 1 (totalDefinablePowerSetFormula D A) ∧
      IsLevyFormula.{u,v} 𝚷 1 (totalDefinablePowerSetFormula D A) :=
  ⟨totalDefinablePowerSetFormula_sigmaOne D A,
    (totalDefinablePowerSetCoreFormula_deltaOne.2.rew
      (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D,A])⟩

theorem totalDefinablePowerSetFormula_singleValued :
    ZFFormulaSingleValued.{u,v}
      (totalDefinablePowerSetFormula (#0 : Semiterm ℒₛₑₜ ξ 2) #1) := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_totalDefinablePowerSetFormula #0 #1 (y :> e) ε).mp hy).trans
    ((eval_totalDefinablePowerSetFormula #0 #1 (z :> e) ε).mp hz).symm

theorem totalDefinablePowerSetFormula_total :
    ZFFormulaTotal.{u,v}
      (totalDefinablePowerSetFormula (#0 : Semiterm ℒₛₑₜ ξ 2) #1) := by
  intro V _ _ _ _ e ε
  exact ⟨transitiveDefinablePowerSet (e 0),
    (eval_totalDefinablePowerSetFormula #0 #1
      (transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

end LO.FirstOrder.SetTheory
