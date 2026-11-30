module

public import Foundation.FirstOrder.SetTheory.ConstructibleOrderMembership
public import Foundation.FirstOrder.SetTheory.ConstructibleClassWellOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleOrderCofinalClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v

/-- A named earlier stage relation and ordinal followed by the two
endpoints. The pair test is the literal bounded relation-membership graph. -/
def localConstructibleLessBodyFormula : Semisentence ℒₛₑₜ 4 :=
  localConstructibleWellOrderFormula.subst ![#0,#1] ⋏ boundedPairMemGraph #0 #2 #3

/-- The unchanged global coherent comparison, recognized through one
actually available earlier canonical relation rather than an order history. -/
def localConstructibleLessFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ localConstructibleLessBodyFormula)

section Semantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem localClassOrderBody_eval (e : Fin 4 → V) :
    V ⊧/e localConstructibleLessBodyFormula ↔
      (IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1)) ∧
        ⟨e 2,e 3⟩ₖ ∈ e 0 := by
  have hGraph : V ⊧/e (localConstructibleWellOrderFormula.subst ![#0,#1]) ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
    rw [Semiformula.eval_substs]
    exact eval_localConstructibleWellOrderFormula _
  simp only [localConstructibleLessBodyFormula,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,hGraph,eval_boundedPairMemGraph_iff,Semiterm.val_bvar]

theorem eval_localConstructibleLessFormula (e : Fin 2 → V) :
    V ⊧/e localConstructibleLessFormula ↔ constructibleLess (e 0) (e 1) := by
  simp only [localConstructibleLessFormula,Semiformula.eval_ex]
  constructor
  · rintro ⟨α,R,h⟩
    obtain ⟨⟨hα,hR⟩,hPair⟩ := (localClassOrderBody_eval (R :> α :> e)).mp h
    change IsOrdinal α at hα
    change R = constructibleWellOrder α at hR
    change ⟨e 0,e 1⟩ₖ ∈ R at hPair
    exact ⟨α,hα,hR ▸ hPair⟩
  · rintro ⟨α,hα,hPair⟩
    refine ⟨α,constructibleWellOrder α,?_⟩
    exact (localClassOrderBody_eval _).mpr ⟨⟨hα,rfl⟩,hPair⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem localClassOrderBody_local {M : V}
    (hTrans : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleLessBodyFormula ↔
      evalInSet M ![e 0,e 1] Empty.elim localConstructibleWellOrderFormula ∧
        ⟨e 2,e 3⟩ₖ ∈ e 0 := by
  have hGraph : evalInSet M e Empty.elim
      (localConstructibleWellOrderFormula.subst ![#0,#1]) ↔
      evalInSet M ![e 0,e 1] Empty.elim localConstructibleWellOrderFormula := by
    rw [evalInSet_closed_subst M _ _ e he]
    have hEnv : (fun i : Fin 2 ↦
        ((![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ Empty 4) i).valm V e Empty.elim) =
        ![e 0,e 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hPair : evalInSet M e Empty.elim (boundedPairMemGraph #0 #2 #3) ↔
      ⟨e 2,e 3⟩ₖ ∈ e 0 :=
    ((boundedPairMemGraph_membershipBounded _ _ _).evalInSet_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedPairMemGraph_iff e Empty.elim #0 #2 #3)
  rw [localConstructibleLessBodyFormula,evalInSet_and_iff,hGraph,hPair]

/-- Local acceptance is upward sound using actual finite closure,
without an order-history witness or a local ZF model. -/
theorem evalInSet_localConstructibleLessFormula_sound {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleLessFormula →
      constructibleLess (e 0) (e 1) := by
  intro h
  simp only [localConstructibleLessFormula,evalInSet_exs_iff] at h
  obtain ⟨α,hαM,R,hRM,hBody⟩ := h
  obtain ⟨hGraph,hPair⟩ := (localClassOrderBody_local hTrans _
    (Fin.cases hRM (Fin.cases hαM he))).mp hBody
  obtain ⟨hα,hR⟩ := evalInSet_localConstructibleWellOrderFormula_sound hTrans hM hEmpty hNext
    ![R,α] (Fin.cases hRM (Fin.cases hαM (fun i ↦ Fin.elim0 i))) hGraph
  change IsOrdinal α at hα
  change R = constructibleWellOrder α at hR
  change ⟨e 0,e 1⟩ₖ ∈ R at hPair
  exact ⟨α,hα,hR ▸ hPair⟩

/-- Strict closure under the genuine ordinal construction bound supplies
the actual earlier stage relation needed for both directions of comparison.
Named-candidate recognition alone would not supply this witness. -/
theorem evalInSet_localConstructibleLessFormula_boundingClosed_limit {δ : V}
    (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      constructibleLess (e 0) (e 1) := by
  have hTrans := constructibleHierarchy_isTransitive hδ.1
  have hM := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty : (∅ : V) ∈ constructibleHierarchy δ :=
    mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  constructor
  · exact evalInSet_localConstructibleLessFormula_sound hTrans hM hEmpty
      (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  · intro hxy
    obtain ⟨β,hβδ,hy⟩ := (mem_constructibleHierarchy_limit hδ).mp (he 1)
    have hβ := hδ.1.of_mem hβδ
    have hPair := ((constructibleLess_predecessor_iff hβ hy).mp hxy).2
    have hβM := ordinal_subset_constructibleHierarchy hδ.1 β hβδ
    have hRM := constructibleWellOrder_mem_constructibleHierarchy_of_boundingClosed_limit
      hδ hClosed hβδ
    have hGraph := (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit
      hδ ![constructibleWellOrder β,β]
      (Fin.cases hRM (Fin.cases hβM (fun i ↦ Fin.elim0 i)))).mpr ⟨hβ,rfl⟩
    simp only [localConstructibleLessFormula,evalInSet_exs_iff]
    refine ⟨β,hβM,constructibleWellOrder β,hRM,?_⟩
    exact (localClassOrderBody_local hTrans _
      (Fin.cases hRM (Fin.cases hβM he))).mpr ⟨hGraph,hPair⟩

/-- Two bound-closed limit stages agree on every pair named in both.
This is actual comparison absoluteness and requires no local ZF instances. -/
theorem evalInSet_localConstructibleLessFormula_boundingClosed_limits_iff {δ ε : V}
    (hδ : IsLimitOrdinal δ) (hε : IsLimitOrdinal ε)
    (hδClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (hεClosed : ∀ β ∈ ε, constructibleOrderBoundingStage β ∈ ε)
    (e : Fin 2 → V) (heδ : ∀ i, e i ∈ constructibleHierarchy δ)
    (heε : ∀ i, e i ∈ constructibleHierarchy ε) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      evalInSet (constructibleHierarchy ε) e Empty.elim localConstructibleLessFormula :=
  (evalInSet_localConstructibleLessFormula_boundingClosed_limit hδ hδClosed e heδ).trans
    (evalInSet_localConstructibleLessFormula_boundingClosed_limit hε hεClosed e heε).symm

/-- Every constructible pair is compared correctly in arbitrarily late
actual limit stages. The working-bound closure and the required earlier
canonical relations are supplied by the cofinal closure construction. -/
theorem exists_limit_localConstructibleLessFormula
    {x y β : V} (hx : IsConstructible x) (hy : IsConstructible y)
    (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      (∀ γ ∈ δ, constructibleOrderBoundingStage γ ∈ δ) ∧
      x ∈ constructibleHierarchy δ ∧ y ∈ constructibleHierarchy δ ∧
      (evalInSet (constructibleHierarchy δ) ![x,y] Empty.elim
        localConstructibleLessFormula ↔ constructibleLess x y) := by
  have hPair : ∀ z ∈ ({x,y} : V), IsConstructible z := by
    intro z hz
    rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨δ,hδ,hβδ,hSub,hClosed⟩ :=
    exists_constructibleOrderBoundingClosed_limit_of_subset ({x,y} : V) hPair hβ
  have hxδ := hSub x (by simp)
  have hyδ := hSub y (by simp)
  refine ⟨δ,hδ,hβδ,hClosed,hxδ,hyδ,?_⟩
  exact evalInSet_localConstructibleLessFormula_boundingClosed_limit hδ hClosed ![x,y]
    (Fin.cases hxδ (Fin.cases hyδ (fun i ↦ Fin.elim0 i)))

end Semantics

theorem localConstructibleLessFormula_zfEquivalent :
    ZFFormulaEquivalent.{0,v} constructibleLessFormula localConstructibleLessFormula := by
  intro V _ _ _ _ e ε
  have hε : ε = Empty.elim := by funext i; exact Empty.elim i
  rw [hε,eval_constructibleLessFormula,eval_localConstructibleLessFormula]

/-- The unrestricted class comparison remains Sigma-one. No global
Delta-one claim is made for unbounded constructibility or its class order. -/
theorem localConstructibleLessFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 localConstructibleLessFormula :=
  constructibleLessFormula_sigmaOne.of_equivalent localConstructibleLessFormula_zfEquivalent

end LO.FirstOrder.SetTheory
