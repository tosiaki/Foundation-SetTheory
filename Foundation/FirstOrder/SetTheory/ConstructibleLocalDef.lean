module

public import Foundation.FirstOrder.SetTheory.InternalGodelLocalGeneration
public import Foundation.FirstOrder.SetTheory.InternalGodelHullCharacterization
public import Foundation.FirstOrder.SetTheory.GodelLocalClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed local Def graph, with output-first order (D,A). Generation
is certified by individual native finite computations, not a whole hull. -/
def localDefinablePowerSetFormula : Semisentence ℒₛₑₜ 2 :=
  ∀⁰ ((.rel Language.Set.Rel.mem ![#0,#1]) ⭤
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#3]) ⋏
      internalGodelGenerationFormula.subst ![#0,#2]))

/-- The same local graph with its transitive-input domain made explicit.
This guarded variant supports sound composition in recursion checkers. -/
def localTransitiveDefinablePowerSetFormula : Semisentence ℒₛₑₜ 2 :=
  boundedDefCarrier #1 ⋏ localDefinablePowerSetFormula

/-- A total typed local graph: actual Def on transitive inputs, with the
empty-set default otherwise. No whole operation hull is a witness. -/
def localTotalDefinablePowerSetFormula : Semisentence ℒₛₑₜ 2 :=
  localTransitiveDefinablePowerSetFormula ⋎
    (∼ boundedDefCarrier #1 ⋏ membershipBall #0 ⊥)

variable {V : Type*} [SetStructure V]

private theorem localDef_iffConnective {M : V} {n : ℕ}
    (φ ψ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (φ ⭤ ψ) ↔
      (evalInSet M e Empty.elim φ ↔ evalInSet M e Empty.elim ψ) := by
  letI : SetStructure {x : V // x ∈ M} := submodel (fun x : V ↦ x ∈ M)
  let eM : Fin n → {x : V // x ∈ M} := fun i ↦ ⟨e i,he i⟩
  have hBridge (θ : Semisentence ℒₛₑₜ n) :
      Semiformula.Evalm {x : V // x ∈ M} eM Empty.elim θ ↔
        evalInSet M e Empty.elim θ := by
    simpa only [Function.comp_def,Empty.eq_elim] using
      evalInSet_iff_subtype M θ eM Empty.elim
  rw [← hBridge φ,← hBridge ψ,← hBridge (φ ⭤ ψ)]
  simp only [LogicalConnective.HomClass.map_iff,LogicalConnective.Prop.iff_eq]

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Each generated object lies in an operation-closed carrier containing
the seed. This is an ambient subset argument, not membership of a whole
omega-operation hull in the carrier. -/
theorem IsInternalGodelGenerated.mem_of_godelClosed {M A B : V}
    (hB : IsInternalGodelGenerated A B)
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hA : A ∈ M) (hSub : A ⊆ M) : B ∈ M := by
  apply godelClosure_minimal (X := A ∪ ({A} : V)) (T := M) ?_ hM B hB.mem_godelClosure
  intro x hx
  rcases mem_union_iff.mp hx with hx | hx
  · exact hSub x hx
  · exact (mem_singleton_iff.mp hx) ▸ hA

/-- Exact ambient semantics of the fixed formula on transitive inputs.
No graph totality or assertion on nontransitive inputs is needed. -/
theorem eval_localDefinablePowerSetFormula (w : Fin 2 → V) (ε : Empty → V)
    (hA : IsTransitive (w 1)) :
    Semiformula.Evalm V w ε localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  have hGen (B : V) : Semiformula.Evalm V (B :> w) ε
      (internalGodelGenerationFormula.subst ![#0,#2]) ↔
        IsInternalGodelGenerated (w 1) B := by
    rw [Semiformula.eval_substs]
    exact eval_internalGodelGenerationFormula _ ε
  have hRaw : Semiformula.Evalm V w ε localDefinablePowerSetFormula ↔
      ∀ B : V, B ∈ w 0 ↔ B ⊆ w 1 ∧ IsInternalGodelGenerated (w 1) B := by
    simp only [localDefinablePowerSetFormula,Semiformula.eval_all,
      LogicalConnective.HomClass.map_iff,LogicalConnective.HomClass.map_and,hGen,
      eval_membershipBall,Semiformula.eval_rel₂,Semiterm.val_bvar]
    simp only [LogicalConnective.Prop.iff_eq,LogicalConnective.Prop.and_eq,
      standardStructure,Matrix.cons_val_zero,subset_def]
    rfl
  rw [hRaw]
  constructor
  · intro h
    apply mem_ext
    intro B
    exact (h B).trans (mem_definablePowerSet_iff_internallyGodelGenerated hA).symm
  · intro h B
    rw [h]
    exact mem_definablePowerSet_iff_internallyGodelGenerated hA

/-- Local Def graph correctness for arbitrary output candidates D in M.
The ambient primitive-closed transitive carrier need not model ZF, and
Def(A) is not assumed to belong to it for every A. -/
theorem evalInSet_localDefinablePowerSetFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M)
    (hA : IsTransitive (w 1)) :
    evalInSet M w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  have hSub (B : V) (hB : B ∈ M) : evalInSet M (B :> w) Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#3])) ↔ B ⊆ w 1 := by
    have hBound : IsMembershipBounded
        (membershipBall (#0 : Semiterm ℒₛₑₜ Empty 3) (.rel Language.Set.Rel.mem ![#0,#3])) :=
      .ball #0 (.rel _ _)
    have hAbs := hBound.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> w) Empty.elim
      (Fin.cases hB hw) (fun i ↦ nomatch i)
    exact hAbs.trans ((eval_membershipBall (B :> w) Empty.elim
      (#0 : Semiterm ℒₛₑₜ Empty 3) (.rel Language.Set.Rel.mem ![#0,#3])).trans (by rfl))
  have hGen (B : V) (hB : B ∈ M) : evalInSet M (B :> w) Empty.elim
      (internalGodelGenerationFormula.subst ![#0,#2]) ↔
        IsInternalGodelGenerated (w 1) B := by
    rw [evalInSet_closed_subst M _ _ _ (Fin.cases hB hw)]
    exact evalInSet_internalGodelGenerationFormula hTrans hClosed hEmpty _
      (Fin.cases hB (Fin.cases (hw 1) (fun i ↦ Fin.elim0 i)))
  have hRaw : evalInSet M w Empty.elim localDefinablePowerSetFormula ↔
      ∀ B ∈ M, B ∈ w 0 ↔ B ⊆ w 1 ∧ IsInternalGodelGenerated (w 1) B := by
    rw [localDefinablePowerSetFormula,evalInSet_all_iff]
    apply forall_congr' (fun B ↦ imp_congr_right (fun hB ↦ ?_))
    rw [localDef_iffConnective _ _ _ (Fin.cases hB hw),evalInSet_and_iff,
      hSub B hB,hGen B hB,evalInSet_rel_iff]
    rfl
  rw [hRaw]
  constructor
  · intro h
    apply mem_ext
    intro B
    constructor
    · intro hBD
      have hBM := hTrans.transitive (w 0) (hw 0) B hBD
      exact (mem_definablePowerSet_iff_internallyGodelGenerated hA).mpr ((h B hBM).mp hBD)
    · intro hBD
      have hBG := (mem_definablePowerSet_iff_internallyGodelGenerated hA).mp hBD
      have hBM := hBG.2.mem_of_godelClosed hClosed (hw 1) (hTrans.transitive _ (hw 1))
      exact (h B hBM).mpr hBG
  · intro h B _hBM
    rw [h]
    exact mem_definablePowerSet_iff_internallyGodelGenerated hA

theorem eval_localTransitiveDefinablePowerSetFormula (w : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V w ε localTransitiveDefinablePowerSetFormula ↔
      IsTransitive (w 1) ∧ w 0 = definablePowerSet (w 1) := by
  have hGuard : Semiformula.Evalm V w ε (boundedDefCarrier #1) ↔
      IsTransitive (w 1) := eval_boundedDefCarrier #1 w ε
  simp only [localTransitiveDefinablePowerSetFormula,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,hGuard]
  exact and_congr_right (fun hA ↦ eval_localDefinablePowerSetFormula w ε hA)

/-- Guarded local graph semantics is unconditional in the input and
output candidates. It still does not assert that every Def value lies in M. -/
theorem evalInSet_localTransitiveDefinablePowerSetFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localTransitiveDefinablePowerSetFormula ↔
      IsTransitive (w 1) ∧ w 0 = definablePowerSet (w 1) := by
  have hGuard : evalInSet M w Empty.elim (boundedDefCarrier #1) ↔
      IsTransitive (w 1) := by
    exact ((boundedDefCarrier_membershipBounded #1).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw
      (fun j ↦ nomatch j)).trans (eval_boundedDefCarrier #1 w Empty.elim)
  rw [localTransitiveDefinablePowerSetFormula,evalInSet_and_iff,hGuard]
  exact and_congr_right (fun hA ↦
    evalInSet_localDefinablePowerSetFormula hTrans hClosed hEmpty w hw hA)

theorem eval_localTotalDefinablePowerSetFormula (w : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V w ε localTotalDefinablePowerSetFormula ↔
      w 0 = transitiveDefinablePowerSet (w 1) := by
  have hEmpty : Semiformula.Evalm V w ε (membershipBall #0 ⊥) ↔ w 0 = ∅ := by
    simp [mem_ext_iff]
  classical
  simp only [localTotalDefinablePowerSetFormula,LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
    LogicalConnective.Prop.or_eq,LogicalConnective.Prop.and_eq,LogicalConnective.Prop.neg_eq,
    eval_localTransitiveDefinablePowerSetFormula,eval_boundedDefCarrier,Semiterm.val_bvar,hEmpty]
  by_cases hA : IsTransitive (w 1) <;> simp [transitiveDefinablePowerSet,hA]

/-- Local total-graph correctness for arbitrary candidates in the carrier.
This is a graph equivalence, not a local totality assertion: the actual
typed Def value is not presumed to be a member of the carrier. -/
theorem evalInSet_localTotalDefinablePowerSetFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localTotalDefinablePowerSetFormula ↔
      w 0 = transitiveDefinablePowerSet (w 1) := by
  have hDefaultBound : IsMembershipBounded
      (∼ boundedDefCarrier (#1 : Semiterm ℒₛₑₜ Empty 2) ⋏ membershipBall #0 ⊥) :=
    .and (boundedDefCarrier_membershipBounded _).neg (.ball #0 .falsum)
  have hDefaultAbs := hDefaultBound.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw (fun j ↦ nomatch j)
  have hEmptyEval : Semiformula.Evalm V w Empty.elim (membershipBall #0 ⊥) ↔ w 0 = ∅ := by
    simp [mem_ext_iff]
  rw [localTotalDefinablePowerSetFormula,evalInSet_or_iff,
    evalInSet_localTransitiveDefinablePowerSetFormula hTrans hClosed hEmpty w hw,hDefaultAbs]
  classical
  simp only [LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
    LogicalConnective.Prop.and_eq,LogicalConnective.Prop.neg_eq,
    eval_boundedDefCarrier,Semiterm.val_bvar,hEmptyEval]
  by_cases hA : IsTransitive (w 1) <;> simp [transitiveDefinablePowerSet,hA]

theorem evalInSet_localDefinablePowerSetFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (w : Fin 2 → V)
    (hw : ∀ i, w i ∈ constructibleHierarchy δ) (hA : IsTransitive (w 1)) :
    evalInSet (constructibleHierarchy δ) w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  obtain ⟨he,hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  exact evalInSet_localDefinablePowerSetFormula
    (constructibleHierarchy_isTransitive hδ.1) hc he w hw hA

theorem IsInternalSetElementarySubset.collapse_evalInSet_localDefinablePowerSetFormula
    {X T : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hEmpty : (∅ : V) ∈ T) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ T))
    (w : Fin 2 → V) (hw : ∀ i, w i ∈ setMembershipCollapse X) (hA : IsTransitive (w 1)) :
    evalInSet (setMembershipCollapse X) w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed hT hEmpty hClosed
  exact evalInSet_localDefinablePowerSetFormula (setMembershipCollapse_isTransitive X)
    hc he w hw hA

theorem IsInternalSetElementarySubset.collapse_evalInSet_localDefinablePowerSetFormula_of_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (w : Fin 2 → V)
    (hw : ∀ i, w i ∈ setMembershipCollapse X) (hA : IsTransitive (w 1)) :
    evalInSet (setMembershipCollapse X) w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact evalInSet_localDefinablePowerSetFormula (setMembershipCollapse_isTransitive X)
    hc he w hw hA

end LO.FirstOrder.SetTheory
