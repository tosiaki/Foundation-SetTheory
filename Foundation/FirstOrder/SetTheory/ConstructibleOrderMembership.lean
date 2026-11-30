module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleOrderBoundingStages
public import Foundation.FirstOrder.SetTheory.ConstructibleDefOrderMembership

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A pair belongs to one named earlier canonical relation. The arguments
are (earlier relation, earlier ordinal, pair); no final order is named. -/
def localConstructibleOrderUnionBodyFormula : Semisentence ℒₛₑₜ 3 :=
  localConstructibleWellOrderFormula.subst ![#0,#1] ⋏
    .rel Language.Set.Rel.mem ![#2,#0]

/-- A parameter-free union of all locally available canonical orders.
At a limit L stage its ordinal quantifier ranges over exactly that limit. -/
def localConstructibleOrderUnionFormula : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ (∃⁰ localConstructibleOrderUnionBodyFormula)

/-- Restrict the ordinal witness to a named ordinal. The arguments are
(pair,ordinal); the final canonical relation is not an input parameter. -/
def localBoundedConstructibleOrderUnionFormula : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (∃⁰ (localConstructibleOrderUnionBodyFormula.subst ![#0,#1,#2]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem unionBody_local {M : V} (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderUnionBodyFormula ↔
      evalInSet M ![e 0,e 1] Empty.elim localConstructibleWellOrderFormula ∧ e 2 ∈ e 0 := by
  have hGraph : evalInSet M e Empty.elim
      (localConstructibleWellOrderFormula.subst ![#0,#1]) ↔
      evalInSet M ![e 0,e 1] Empty.elim localConstructibleWellOrderFormula := by
    rw [evalInSet_closed_subst M _ _ _ he]
    have hEnv : (fun i : Fin 2 ↦
        ((![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).valm V e Empty.elim) =
        ![e 0,e 1] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  rw [localConstructibleOrderUnionBodyFormula,evalInSet_and_iff,hGraph,evalInSet_rel_iff]
  rfl

/-- Exact local meaning records the actual availability of each earlier
relation. It does not obtain that availability merely from graph recognition. -/
theorem evalInSet_localConstructibleOrderUnionFormula {δ p : V}
    (hδ : IsLimitOrdinal δ) (hp : p ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![p] Empty.elim localConstructibleOrderUnionFormula ↔
      ∃ β ∈ δ, constructibleWellOrder β ∈ constructibleHierarchy δ ∧
        p ∈ constructibleWellOrder β := by
  rw [localConstructibleOrderUnionFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨β,hβM,h⟩
    obtain ⟨R,hRM,h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
    obtain ⟨hGraph,hpR⟩ := (unionBody_local (R :> β :> ![p])
      (Fin.cases hRM (Fin.cases hβM (Fin.cases hp (fun i ↦ Fin.elim0 i))))).mp h
    obtain ⟨hβ,hR⟩ :=
      (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
        ![R,β] (by intro i; fin_cases i <;> assumption)).mp hGraph
    change IsOrdinal β at hβ
    change R = constructibleWellOrder β at hR
    refine ⟨β,(ordinal_mem_constructibleHierarchy_iff hδ.1 hβ).mp hβM,?_,?_⟩
    · exact hR ▸ hRM
    · change p ∈ R at hpR
      exact hR ▸ hpR
  · rintro ⟨β,hβ,hRM,hpR⟩
    have hβM := ordinal_subset_constructibleHierarchy hδ.1 β hβ
    refine ⟨β,hβM,?_⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨constructibleWellOrder β,hRM,?_⟩
    apply (unionBody_local _
      (Fin.cases hRM (Fin.cases hβM (Fin.cases hp (fun i ↦ Fin.elim0 i))))).mpr
    refine ⟨?_,hpR⟩
    exact (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
      ![constructibleWellOrder β,β] (by intro i; fin_cases i <;> assumption)).mpr
      ⟨hδ.1.of_mem hβ,rfl⟩

/-- The bounded union checker has exact meaning on a named ordinal,
without needing the whole collection of earlier order values as a member. -/
theorem evalInSet_localBoundedConstructibleOrderUnionFormula {δ α p : V}
    (hδ : IsLimitOrdinal δ) (hα : IsOrdinal α)
    (hαM : α ∈ constructibleHierarchy δ) (hp : p ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![p,α] Empty.elim
      localBoundedConstructibleOrderUnionFormula ↔
      ∃ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy δ ∧
        p ∈ constructibleWellOrder β := by
  have hTrans := constructibleHierarchy_isTransitive hδ.1
  rw [localBoundedConstructibleOrderUnionFormula,
    evalInSet_membershipBex hTrans ![p,α] (by intro i; fin_cases i <;> assumption)]
  have hBody (β R : V) (hβ : β ∈ α) (hR : R ∈ constructibleHierarchy δ) :
      evalInSet (constructibleHierarchy δ) (R :> β :> ![p,α]) Empty.elim
        (localConstructibleOrderUnionBodyFormula.subst ![#0,#1,#2]) ↔
      evalInSet (constructibleHierarchy δ) ![R,β,p] Empty.elim
        localConstructibleOrderUnionBodyFormula := by
    have hβM := hTrans.transitive α hαM β hβ
    rw [evalInSet_closed_subst _ _ _ _
      (Fin.cases hR (Fin.cases hβM (by intro i; fin_cases i <;> assumption)))]
    have hEnv : (fun i : Fin 3 ↦
        ((![#0,#1,#2] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).valm V
          (R :> β :> ![p,α]) Empty.elim) = ![R,β,p] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  constructor
  · rintro ⟨β,hβ,h⟩
    obtain ⟨R,hRM,h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
    have hβM := hTrans.transitive α hαM β hβ
    obtain ⟨hGraph,hpR⟩ := (unionBody_local ![R,β,p]
      (by intro i; fin_cases i <;> assumption)).mp ((hBody β R hβ hRM).mp h)
    have hR := ((evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit
      hδ ![R,β] (by intro i; fin_cases i <;> assumption)).mp hGraph).2
    change R = constructibleWellOrder β at hR
    exact ⟨β,hβ,hR ▸ hRM,hR ▸ hpR⟩
  · rintro ⟨β,hβ,hRM,hpR⟩
    have hβM := hTrans.transitive α hαM β hβ
    refine ⟨β,hβ,?_⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨constructibleWellOrder β,hRM,?_⟩
    apply (hBody β _ hβ hRM).mpr
    apply (unionBody_local ![constructibleWellOrder β,β,p]
      (by intro i; fin_cases i <;> assumption)).mpr
    refine ⟨?_,hpR⟩
    exact (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
      ![constructibleWellOrder β,β] (by intro i; fin_cases i <;> assumption)).mpr
      ⟨hα.of_mem hβ,rfl⟩

private theorem canonicalOrder_subset_limit {α δ : V}
    (hα : IsOrdinal α) (hδ : IsLimitOrdinal δ) (hαδ : α ⊆ δ) :
    constructibleWellOrder α ⊆ constructibleHierarchy δ := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp
    ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod p hp)
  exact (constructibleHierarchy_limit_godelClosed hδ).kpair
    (constructibleHierarchy_mono hα hδ.1 hαδ x hx)
    (constructibleHierarchy_mono hα hδ.1 hαδ y hy)

/-- At a limit index the canonical relation is definable without naming
that index or the final relation. Only individual earlier-order membership
is assumed; no history of those relations is collected. -/
theorem constructibleWellOrder_mem_definablePowerSet_limit {α : V}
    (hα : IsLimitOrdinal α)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy α) :
    constructibleWellOrder α ∈ definablePowerSet (constructibleHierarchy α) := by
  apply mem_definablePowerSet_of_evalInSet localConstructibleOrderUnionFormula ![]
    (fun i ↦ Fin.elim0 i) (canonicalOrder_subset_limit hα.1 hα (subset_refl α))
  intro p hp
  rw [evalInSet_localConstructibleOrderUnionFormula hα hp,
    mem_constructibleWellOrder_limit_iff hα]
  exact ⟨fun ⟨β,hβ,hp⟩ ↦ ⟨β,hβ,hEarlier β hβ,hp⟩,
    fun ⟨β,hβ,_hR,hp⟩ ↦ ⟨β,hβ,hp⟩⟩

theorem constructibleWellOrder_mem_constructibleHierarchy_succ_limit {α : V}
    (hα : IsLimitOrdinal α)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy α) :
    constructibleWellOrder α ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα.1]
  exact constructibleWellOrder_mem_definablePowerSet_limit hα hEarlier

/-- A named limit index can instead be defined over a later working
limit stage. Earlier orders are only required individually in that stage. -/
theorem constructibleWellOrder_mem_definablePowerSet_working_limit {α δ : V}
    (hα : IsLimitOrdinal α) (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy δ) :
    constructibleWellOrder α ∈ definablePowerSet (constructibleHierarchy δ) := by
  have hαM := ordinal_subset_constructibleHierarchy hδ.1 α hαδ
  apply mem_definablePowerSet_of_evalInSet localBoundedConstructibleOrderUnionFormula ![α]
    (by intro i; fin_cases i; exact hαM)
    (canonicalOrder_subset_limit hα.1 hδ (fun x hx ↦ hδ.1.transitive α hαδ x hx))
  intro p hp
  rw [evalInSet_localBoundedConstructibleOrderUnionFormula hδ hα.1 hαM hp,
    mem_constructibleWellOrder_limit_iff hα]
  exact ⟨fun ⟨β,hβ,hp⟩ ↦ ⟨β,hβ,hEarlier β hβ,hp⟩,
    fun ⟨β,hβ,_hR,hp⟩ ↦ ⟨β,hβ,hp⟩⟩

theorem constructibleWellOrder_mem_constructibleHierarchy_succ_working_limit {α δ : V}
    (hα : IsLimitOrdinal α) (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy δ) :
    constructibleWellOrder α ∈ constructibleHierarchy (succ δ) := by
  rw [constructibleHierarchy_succ hδ.1]
  exact constructibleWellOrder_mem_definablePowerSet_working_limit hα hδ hαδ hEarlier

/-- A uniform genuine L-stage bound for the original canonical relation:
R_alpha belongs to L_(omega*(alpha+1)+1). The proof is native ordinal
induction and uses Def admission, not a rank-to-constructibility inference. -/
theorem constructibleWellOrder_mem_constructibleHierarchy_boundingStage {α : V}
    (hα : IsOrdinal α) :
    constructibleWellOrder α ∈
      constructibleHierarchy (succ (constructibleOrderBoundingStage α)) := by
  have hAll : ∀ α : Ordinal V, constructibleWellOrder α.val ∈
      constructibleHierarchy (succ (constructibleOrderBoundingStage α.val)) := by
    apply transfinite_induction (P := fun α ↦ constructibleWellOrder α ∈
      constructibleHierarchy (succ (constructibleOrderBoundingStage α))) (by definability)
    intro α ih
    have hθ := constructibleOrderBoundingStage_isLimit α.ordinal
    have hαθ := ordinal_mem_constructibleOrderBoundingStage α.ordinal
    have hEarlier : ∀ β ∈ α.val,
        constructibleWellOrder β ∈ constructibleHierarchy (constructibleOrderBoundingStage α.val) := by
      intro β hβ
      have hβOrd := α.ordinal.of_mem hβ
      exact constructibleHierarchy_mono
        (constructibleOrderBoundingStage_isLimit hβOrd).1.succ hθ.1
        (succ_constructibleOrderBoundingStage_subset α.ordinal hβ) _
        (ih ⟨β,hβOrd⟩ (Ordinal.lt_def.mpr hβ))
    by_cases hz : α.val = 0
    · rw [hz,constructibleWellOrder_zero,
        constructibleHierarchy_succ (constructibleOrderBoundingStage_isLimit IsOrdinal.zero).1]
      exact empty_mem_definablePowerSet _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β,hEq⟩ := hs
      have hβ : β ∈ α.val := hEq.symm ▸ mem_succ_self β
      have hβOrd := α.ordinal.of_mem hβ
      have hβθ := hθ.1.transitive α.val hαθ β hβ
      have hStep := constructibleWellOrder_succ_mem_constructibleHierarchy_succ_limit
        hβOrd hθ (hEarlier β hβ) (constructibleHierarchy_mem_of_mem hθ.1 hβθ)
      simpa only [hEq] using hStep
    · exact constructibleWellOrder_mem_constructibleHierarchy_succ_working_limit
        ⟨α.ordinal,hz,hs⟩ hθ hαθ hEarlier
  exact hAll ⟨α,hα⟩

/-- Any actual stage strictly above the supplied bound contains the
canonical order. This is a sufficient bound, not the sharper assertion
that every limit stage above alpha already contains it. -/
theorem constructibleWellOrder_mem_constructibleHierarchy_of_boundingStage_mem {α δ : V}
    (hα : IsOrdinal α) (hδ : IsOrdinal δ)
    (hBound : constructibleOrderBoundingStage α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ :=
  constructibleHierarchy_mono (constructibleOrderBoundingStage_isLimit hα).1.succ hδ
    (by
      letI := (constructibleOrderBoundingStage_isLimit hα).1
      letI := hδ
      exact IsOrdinal.succ_subset_of_mem hBound) _
    (constructibleWellOrder_mem_constructibleHierarchy_boundingStage hα)

/-- Strict closure under the working bound gives actual availability of
all canonical order values below the limit. Mere subset closure is not
silently substituted for the displayed membership premise. -/
theorem constructibleWellOrder_mem_constructibleHierarchy_of_boundingClosed_limit {δ α : V}
    (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ) (hαδ : α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ :=
  constructibleWellOrder_mem_constructibleHierarchy_of_boundingStage_mem
    (hδ.1.of_mem hαδ) hδ.1 (hClosed α hαδ)

/-- On a strictly bound-closed limit stage the actual output is present
and the fixed local graph accepts it. This existence is supplied by the
genuine stage bound, not inferred from named-candidate recognition. -/
theorem evalInSet_localConstructibleWellOrderFormula_actualValue_of_boundingClosed_limit
    {δ α : V} (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (hα : IsOrdinal α) (hαM : α ∈ constructibleHierarchy δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ ∧
      evalInSet (constructibleHierarchy δ) ![constructibleWellOrder α,α]
        Empty.elim localConstructibleWellOrderFormula := by
  have hαδ := (ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp hαM
  have hR := constructibleWellOrder_mem_constructibleHierarchy_of_boundingClosed_limit hδ hClosed hαδ
  refine ⟨hR,?_⟩
  exact (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
    ![constructibleWellOrder α,α] (by intro i; fin_cases i <;> assumption)).mpr ⟨hα,rfl⟩

theorem evalInSet_localConstructibleWellOrderFormula_total_of_boundingClosed_limit
    {δ α : V} (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (hα : IsOrdinal α) (hαM : α ∈ constructibleHierarchy δ) :
    ∃ R ∈ constructibleHierarchy δ,
      evalInSet (constructibleHierarchy δ) ![R,α] Empty.elim localConstructibleWellOrderFormula := by
  obtain ⟨hR,hEval⟩ :=
    evalInSet_localConstructibleWellOrderFormula_actualValue_of_boundingClosed_limit hδ hClosed hα hαM
  exact ⟨constructibleWellOrder α,hR,hEval⟩

end LO.FirstOrder.SetTheory
