module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalDef
public import Foundation.FirstOrder.SetTheory.LevyConstructibleHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The canonical graph of all earlier constructible stages.  Its domain
is exactly the supplied set; ordinal assumptions enter only its recursion laws. -/
noncomputable def constructibleHistory (α : V) : V :=
  classFunctionRestriction constructibleHierarchy constructibleHierarchy.definable α

instance constructibleHistory.definable : ℒₛₑₜ-function₁[V] (constructibleHistory : V → V) :=
  classFunctionRestriction.definable constructibleHierarchy constructibleHierarchy.definable

theorem mem_constructibleHistory {α p : V} :
    p ∈ constructibleHistory α ↔ ∃ β ∈ α, p = ⟨β,constructibleHierarchy β⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_constructibleHistory {α β Y : V} :
    ⟨β,Y⟩ₖ ∈ constructibleHistory α ↔ β ∈ α ∧ Y = constructibleHierarchy β :=
  kpair_mem_classFunctionRestriction

instance constructibleHistory.isFunction (α : V) : IsFunction (constructibleHistory α) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem domain_constructibleHistory (α : V) : domain (constructibleHistory α) = α :=
  domain_classFunctionRestriction _ _ _

/-- The local graph uses only earlier histories (domain alpha), never a
history through alpha whose existence at a limit carrier would be circular. -/
def localConstructibleStepFormula : Semisentence ℒₛₑₜ 2 :=
  levySuccLimitStepFormula (membershipBall #0 ⊥) localTotalDefinablePowerSetFormula

def localConstructibleHierarchyFormula : Semisentence ℒₛₑₜ 2 :=
  levyOrdinalRecursionFormula localConstructibleStepFormula


namespace IsClosedUnderGodelOperations

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Range and restriction witnesses already lie in a primitively closed carrier. -/
theorem localRange {M f : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hf : f ∈ M) : range f ∈ M := by
  simpa only [domain_inverse] using hM.domain (hM.inverse hf)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem localRestriction {M f A : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hf : f ∈ M) (hA : A ∈ M) : f ↾ A ∈ M :=
  hM.inter hf (hM.prod hA (hM.localRange hf))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem localValue {M f i : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hTrans : IsTransitive M) (hf : f ∈ M) [IsFunction f] (hi : i ∈ SetTheory.domain f) :
    value f i ∈ M :=
  hTrans.transitive _ (hM.localRange hf) _ (value_mem_range (IsFunction.mem_function f) hi)

end IsClosedUnderGodelOperations

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem localBounded {M : V} (hM : IsTransitive M) {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim φ ↔ Semiformula.Evalm V e Empty.elim φ :=
  hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    e Empty.elim he (fun i ↦ nomatch i)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem localBall {M : V} (hM : IsTransitive M) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+1)) :
    evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ t.valm V e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have ht : t.valm V e Empty.elim ∈ M := by
    cases t with
    | bvar i => exact he i
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  have hRaw : evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ M, x ∈ t.valm V e Empty.elim → evalInSet M (x :> e) Empty.elim φ := by
    simp only [membershipBall,evalInSet_all_iff,evalInSet_or_iff,evalInSet_nrel_iff]
    simp [Semiformula.eval_nrel,standardStructure,Semiterm.val_bShift,
      ← imp_iff_not_or]
  rw [hRaw]
  exact ⟨fun h x hx ↦ h x (hM.transitive _ ht x hx) hx,fun h x _ hx ↦ h x hx⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem localBex {M : V} (hM : IsTransitive M) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+1)) :
    evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ t.valm V e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have ht : t.valm V e Empty.elim ∈ M := by
    cases t with
    | bvar i => exact he i
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  have hRaw : evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ M, x ∈ t.valm V e Empty.elim ∧ evalInSet M (x :> e) Empty.elim φ := by
    simp only [membershipBex,evalInSet_exs_iff,evalInSet_and_iff,evalInSet_rel_iff]
    simp [Semiformula.eval_rel,standardStructure,Semiterm.val_bShift]
  rw [hRaw]
  exact ⟨fun ⟨x,_hx,hxt,hφ⟩ ↦ ⟨x,hxt,hφ⟩,
    fun ⟨x,hxt,hφ⟩ ↦ ⟨x,hM.transitive _ ht x hxt,hxt,hφ⟩⟩

/-- Local successor/limit step correctness for functional histories.
The ambient carrier need not satisfy ZF. -/
theorem evalInSet_localConstructibleStepFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hf : IsFunction (e 1)) :
    evalInSet M e Empty.elim localConstructibleStepFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 1) := by
  letI := hf
  have hDomain : domain (e 1) ∈ M := hClosed.domain (he 1)
  have hRange : range (e 1) ∈ M := hClosed.localRange (he 1)
  have hBody (D : V) (hD : D ∈ M) (hd : D = domain (e 1)) :
      evalInSet M (D :> e) Empty.elim
        ((levySuccLimitBodyFormula (membershipBall #0 ⊥)
          localTotalDefinablePowerSetFormula).subst ![#1,#2,#0]) ↔
        (D = ∅ ∧ e 0 = ∅) ∨
          (∃ β ∈ D, D = succ β ∧
            e 0 = transitiveDefinablePowerSet (value (e 1) β)) ∨
          (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = ⋃ˢ range (e 1)) := by
    have hEnv : ∀ i, (D :> e) i ∈ M := fun i ↦ Fin.cases hD he i
    rw [evalInSet_closed_subst M _ _ _ hEnv]
    have hSubst : (fun i : Fin 3 ↦
        ((![#1,#2,#0] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) i).valm V (D :> e) Empty.elim) =
        ![e 0,e 1,D] := by funext i; fin_cases i <;> rfl
    rw [hSubst]
    have hw : ∀ i, (![e 0,e 1,D] : Fin 3 → V) i ∈ M := by
      intro i; fin_cases i <;> simp_all
    have hEmptyD : evalInSet M ![e 0,e 1,D] Empty.elim
        (membershipBall #2 ⊥) ↔ D = ∅ := by
      rw [localBounded hTrans (.ball #2 .falsum) _ hw,eval_membershipBall]
      exact isEmpty_iff_eq_empty
    have hInitial : evalInSet M ![e 0,e 1,D] Empty.elim
        ((membershipBall #0 ⊥ : Semisentence ℒₛₑₜ 1).subst ![#0]) ↔ e 0 = ∅ := by
      rw [localBounded hTrans ((IsMembershipBounded.ball #0 .falsum).rew _) _ hw]
      simp only [Semiformula.eval_substs,eval_membershipBall,Semiterm.val_bvar]
      exact isEmpty_iff_eq_empty
    have hNonempty : evalInSet M ![e 0,e 1,D] Empty.elim
        (∼ membershipBall #2 ⊥) ↔ D ≠ ∅ := by
      rw [localBounded hTrans ((IsMembershipBounded.ball #2 .falsum).neg) _ hw]
      simp only [LogicalConnective.HomClass.map_neg,eval_membershipBall]
      exact not_congr isEmpty_iff_eq_empty
    have hNoSucc : evalInSet M ![e 0,e 1,D] Empty.elim
        (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0)) ↔
          ∀ β ∈ D, D ≠ succ β := by
      rw [localBounded hTrans (.ball #2 (boundedInsertGraph_membershipBounded _ _ _).neg) _ hw]
      simp only [eval_membershipBall,LogicalConnective.HomClass.map_neg,
        eval_boundedInsertGraph_iff,Semiterm.val_bvar,Matrix.cons_val_zero]
      rfl
    have hSucc : evalInSet M ![e 0,e 1,D] Empty.elim
        (levySuccLimitSuccessorFormula localTotalDefinablePowerSetFormula) ↔
          ∃ β ∈ D, D = succ β ∧
            e 0 = transitiveDefinablePowerSet (value (e 1) β) := by
      rw [levySuccLimitSuccessorFormula,localBex hTrans _ hw]
      apply exists_congr
      intro β
      apply and_congr_right
      intro hb
      have hβ : β ∈ M := hTrans.transitive D hD β hb
      have hval : value (e 1) β ∈ M := hClosed.localValue hTrans (he 1) (hd ▸ hb)
      have hβenv : ∀ i, (β :> ![e 0,e 1,D]) i ∈ M :=
        fun i ↦ Fin.cases hβ hw i
      have hIns : evalInSet M (β :> ![e 0,e 1,D]) Empty.elim
          (boundedInsertGraph #3 #0 #0) ↔ D = succ β := by
        rw [localBounded hTrans (boundedInsertGraph_membershipBounded _ _ _) _ hβenv,
          eval_boundedInsertGraph_iff]
        rfl
      rw [evalInSet_and_iff,hIns]
      apply and_congr_right
      intro _h
      rw [evalInSet_exs_iff]
      have hAt (z : V) (hz : z ∈ M) :
          evalInSet M (z :> β :> ![e 0,e 1,D]) Empty.elim
            (boundedValueGraph #0 #3 #1 ⋏ localTotalDefinablePowerSetFormula.subst ![#2,#0]) ↔
              z = value (e 1) β ∧ e 0 = transitiveDefinablePowerSet z := by
        have hze : ∀ i, (z :> β :> ![e 0,e 1,D]) i ∈ M :=
          fun i ↦ Fin.cases hz hβenv i
        rw [evalInSet_and_iff,
          localBounded hTrans (boundedValueGraph_membershipBounded _ _ _) _ hze,
          eval_boundedValueGraph_iff,evalInSet_closed_subst M _ _ _ hze,
          evalInSet_localTotalDefinablePowerSetFormula hTrans hClosed hEmpty _]
        · rfl
        · intro i; fin_cases i <;> simp_all
      constructor
      · rintro ⟨z,hz,h⟩
        obtain ⟨rfl,h⟩ := (hAt z hz).mp h
        exact h
      · intro h
        exact ⟨value (e 1) β,hval,(hAt _ hval).mpr ⟨rfl,h⟩⟩
    have hLimit : evalInSet M ![e 0,e 1,D] Empty.elim
        (∃⁰ (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)) ↔
          e 0 = ⋃ˢ range (e 1) := by
      rw [evalInSet_exs_iff]
      have hAt (B : V) (hB : B ∈ M) :
          evalInSet M (B :> ![e 0,e 1,D]) Empty.elim
            (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0) ↔
          B = range (e 1) ∧ e 0 = ⋃ˢ B := by
        have hb : ∀ i, (B :> ![e 0,e 1,D]) i ∈ M :=
          fun i ↦ Fin.cases hB hw i
        rw [evalInSet_and_iff,
          localBounded hTrans (boundedRangeGraph_membershipBounded _ _) _ hb,
          localBounded hTrans (boundedSUnionGraph_membershipBounded _ _) _ hb,
          eval_boundedRangeGraph_iff,eval_boundedSUnionGraph_iff]
        rfl
      constructor
      · rintro ⟨B,hB,h⟩
        obtain ⟨rfl,h⟩ := (hAt B hB).mp h
        exact h
      · intro h
        exact ⟨range (e 1),hRange,(hAt _ hRange).mpr ⟨rfl,h⟩⟩
    simp only [levySuccLimitBodyFormula,evalInSet_or_iff,evalInSet_and_iff,
      hEmptyD,hInitial,hSucc,hNonempty,hNoSucc,hLimit]
  have hEnv (D : V) (hD : D ∈ M) : ∀ i, (D :> e) i ∈ M :=
    fun i ↦ Fin.cases hD he i
  have hDom (D : V) (hD : D ∈ M) :
      evalInSet M (D :> e) Empty.elim (boundedDomainGraph #0 #2) ↔
        D = domain (e 1) := by
    rw [localBounded hTrans (boundedDomainGraph_membershipBounded _ _) _ (hEnv D hD),
      eval_boundedDomainGraph_iff]
    rfl
  rw [localConstructibleStepFormula,levySuccLimitStepFormula,evalInSet_exs_iff]
  have hRaw : (∃ D ∈ M, evalInSet M (D :> e) Empty.elim
      (boundedDomainGraph #0 #2 ⋏ (levySuccLimitBodyFormula (membershipBall #0 ⊥)
        localTotalDefinablePowerSetFormula).subst ![#1,#2,#0])) ↔
      (domain (e 1) = ∅ ∧ e 0 = ∅) ∨
        (∃ β ∈ domain (e 1), domain (e 1) = succ β ∧
          e 0 = transitiveDefinablePowerSet (value (e 1) β)) ∨
        (domain (e 1) ≠ ∅ ∧ (∀ β ∈ domain (e 1), domain (e 1) ≠ succ β) ∧
          e 0 = ⋃ˢ range (e 1)) := by
    constructor
    · rintro ⟨D,hD,hAnd⟩
      obtain ⟨hd,hb⟩ := (evalInSet_and_iff _ _ _ _ _).mp hAnd
      have hd := (hDom D hD).mp hd
      exact hd ▸ (hBody D hD hd).mp hb
    · intro hb
      exact ⟨domain (e 1),hDomain,(hDom _ hDomain).mpr rfl,
        (hBody _ hDomain rfl).mpr hb⟩
  rw [hRaw,IsOrdinal.succLimitRecursionStep_eq_iff]
  have hb (β : V) (h : domain (e 1) = succ β) : β ∈ domain (e 1) :=
    h.symm ▸ mem_succ_self β
  constructor
  · rintro (h | ⟨β,_hβ,hd,hy⟩ | ⟨hne,hn,hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β,hd,hy⟩)
    · exact Or.inr (Or.inr ⟨hne,fun β hd ↦ hn β (hb β hd) hd,hy⟩)
  · rintro (h | ⟨β,hd,hy⟩ | ⟨hne,hn,hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β,hb β hd,hd,hy⟩)
    · exact Or.inr (Or.inr ⟨hne,fun β _ ↦ hn β,hy⟩)


/-- Canonical histories agree with the actual recursion certificate for the
typed Def step at every native ordinal. -/
theorem constructibleHistory_eq_recursionFunction {α : V} (hα : IsOrdinal α) :
    constructibleHistory α = IsOrdinal.recursionFunctionOrDefault
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) α := by
  let G : V → V := IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet
  have hG := IsOrdinal.succLimitRecursionStep_definable (∅ : V)
    transitiveDefinablePowerSet transitiveDefinablePowerSet.definable
  have hf := IsOrdinal.recursionFunctionOrDefault_notDefaultBranch_on G hG ⟨α,hα⟩
  symm
  apply classFunctionRestriction_eq_of_graph constructibleHierarchy.definable hf.1 hf.2.1
  intro β hβ y
  exact (IsOrdinal.kpair_mem_recursionFunctionOrDefault_iff_eq_transfiniteRecursionValueFn_of_mem
    G hG hα hβ).trans (by rw [transitiveDefRecursion_eq_constructibleHierarchy (hα.of_mem hβ)])

theorem constructibleHistory_recursionGraph {α : V} (hα : IsOrdinal α) :
    IsOrdinal.IsRecursionFunctionGraph
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet)
      α (constructibleHistory α) := by
  rw [constructibleHistory_eq_recursionFunction hα]
  exact IsOrdinal.recursionFunctionOrDefault_notDefaultBranch_on _
    (IsOrdinal.succLimitRecursionStep_definable ∅ transitiveDefinablePowerSet
      transitiveDefinablePowerSet.definable) ⟨α,hα⟩

theorem constructibleHistory_step {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α = IsOrdinal.SuccLimitRecursionStep ∅
      transitiveDefinablePowerSet (constructibleHistory α) := by
  rw [constructibleHistory_eq_recursionFunction hα,
    ← transitiveDefRecursion_eq_constructibleHierarchy hα]
  rfl

private theorem localConstructibleStage {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hf : IsFunction (e 1)) (hi : e 0 ∈ domain (e 1)) :
    evalInSet M e Empty.elim (levyRecursionStageFormula localConstructibleStepFormula) ↔
      value (e 1) (e 0) = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet
        ((e 1) ↾ (e 0)) := by
  letI := hf
  have hv : value (e 1) (e 0) ∈ M := hClosed.localValue hTrans (he 1) hi
  have hr : (e 1) ↾ (e 0) ∈ M := hClosed.localRestriction (he 1) (he 0)
  have hEnv (z r : V) (hz : z ∈ M) (hr : r ∈ M) :
      ∀ i, (r :> z :> e) i ∈ M :=
    fun i ↦ Fin.cases hr (fun j ↦ Fin.cases hz he j) i
  have hValue (z r : V) (hz : z ∈ M) (hr : r ∈ M) :
      evalInSet M (r :> z :> e) Empty.elim (boundedValueGraph #1 #3 #2) ↔
        z = value (e 1) (e 0) := by
    rw [localBounded hTrans (boundedValueGraph_membershipBounded _ _ _) _ (hEnv z r hz hr),
      eval_boundedValueGraph_iff]
    rfl
  have hRestrict (z r : V) (hz : z ∈ M) (hr : r ∈ M) :
      evalInSet M (r :> z :> e) Empty.elim (boundedRestrictionGraph #0 #3 #2) ↔
        r = (e 1) ↾ (e 0) := by
    rw [localBounded hTrans (boundedRestrictionGraph_membershipBounded _ _ _) _ (hEnv z r hz hr),
      eval_boundedRestrictionGraph_iff]
    rfl
  have hStep (z r : V) (hz : z ∈ M) (hr : r ∈ M) (hfr : IsFunction r) :
      evalInSet M (r :> z :> e) Empty.elim (localConstructibleStepFormula.subst ![#1,#0]) ↔
        z = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet r := by
    rw [evalInSet_closed_subst M _ _ _ (hEnv z r hz hr)]
    exact evalInSet_localConstructibleStepFormula hTrans hClosed hEmpty _
      (by intro i; fin_cases i <;> assumption) hfr
  rw [levyRecursionStageFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨r,hr,h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
    obtain ⟨hzv,hrr,hstep⟩ := h
    have hzeq := (hValue z r hz hr).mp hzv
    have hreq := (hRestrict z r hz hr).mp hrr
    have hfr : IsFunction r := hreq.symm ▸ IsFunction.restrict _ _
    have hs := (hStep z r hz hr hfr).mp hstep
    rw [hreq] at hs
    exact hzeq.symm.trans hs
  · intro h
    refine ⟨value (e 1) (e 0),hv,?_⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨(e 1) ↾ (e 0),hr,?_⟩
    exact ⟨(hValue _ _ hv hr).mpr rfl,(hRestrict _ _ hv hr).mpr rfl,
      (hStep _ _ hv hr (IsFunction.restrict _ _)).mpr h⟩

/-- A fixed local history checker has exactly its ambient recursion meaning
on candidates in a transitive primitive-closed carrier. -/
theorem evalInSet_localConstructibleHistoryFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (levyRecursionHistoryFormula localConstructibleStepFormula) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1) (e 0) := by
  have hEnv (B : V) (hB : B ∈ M) : ∀ i, (B :> e) i ∈ M :=
    fun i ↦ Fin.cases hB he i
  have hFunction (B : V) (hB : B ∈ M) :
      evalInSet M (B :> e) Empty.elim (boundedFunctionGraph #1 #2 #0) ↔
        e 0 ∈ B ^ e 1 := by
    rw [localBounded hTrans (boundedFunctionGraph_membershipBounded _ _ _) _ (hEnv B hB),
      eval_boundedFunctionGraph_iff]
    rfl
  have hStage (B β : V) (hB : B ∈ M) (hβ : β ∈ e 1)
      (hf : IsFunction (e 0)) (hd : domain (e 0) = e 1) :
      evalInSet M (β :> B :> e) Empty.elim
        ((levyRecursionStageFormula localConstructibleStepFormula).subst ![#0,#2]) ↔
        value (e 0) β = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet
          ((e 0) ↾ β) := by
    have hb : β ∈ M := hTrans.transitive _ (he 1) β hβ
    have henv : ∀ i, (β :> B :> e) i ∈ M :=
      fun i ↦ Fin.cases hb (hEnv B hB) i
    rw [evalInSet_closed_subst M _ _ _ henv]
    exact localConstructibleStage hTrans hClosed hEmpty _
      (by intro i; fin_cases i; exact hb; exact he 0) hf (hd ▸ hβ)
  rw [levyRecursionHistoryFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨B,hB,h⟩
    obtain ⟨hfun,hall⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
    have hfunMem := (hFunction B hB).mp hfun
    have hf := IsFunction.of_mem hfunMem
    have hd := domain_eq_of_mem_function hfunMem
    apply (ordinalRecursionHistory_iff _ _ _).mp
    refine ⟨B,hfunMem,?_⟩
    have hAll := (localBall hTrans _ (hEnv B hB) #2
      ((levyRecursionStageFormula localConstructibleStepFormula).subst ![#0,#2])).mp hall
    intro β hβ
    exact (hStage B β hB hβ hf hd).mp (hAll β hβ)
  · intro h
    have hf := h.1
    letI := hf
    have hRange : range (e 0) ∈ M := hClosed.localRange (he 0)
    have hfun : e 0 ∈ range (e 0) ^ e 1 := by
      simpa only [h.2.1] using IsFunction.mem_function (e 0)
    have hsteps := (ordinalRecursionHistory_iff _ _ _).mpr h
    obtain ⟨B,_hB,hSteps⟩ := hsteps
    refine ⟨range (e 0),hRange,(hFunction _ hRange).mpr hfun,?_⟩
    apply (localBall hTrans _ (hEnv _ hRange) #2
      ((levyRecursionStageFormula localConstructibleStepFormula).subst ![#0,#2])).mpr
    intro β hβ
    exact (hStage _ β hRange hβ hf h.2.1).mpr (hSteps β hβ)


/-- Exact ambient semantics of the fixed local step syntax. -/
theorem eval_localConstructibleStepFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε localConstructibleStepFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 1) := by
  apply eval_levySuccLimitStepFormula _ _ (∅ : V) transitiveDefinablePowerSet ε
  · intro w
    simpa only [eval_membershipBall,Semiterm.val_bvar] using
      (isEmpty_iff_eq_empty (x := w 0))
  · exact fun w ↦ eval_localTotalDefinablePowerSetFormula w ε

/-- The local checker is a genuine fixed graph formula, with the same
ambient values as the pre-existing constructible hierarchy. -/
theorem eval_localConstructibleHierarchyFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε localConstructibleHierarchyFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  rw [localConstructibleHierarchyFormula,eval_levyOrdinalRecursionFormula
    localConstructibleStepFormula
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) ε
    (fun w ↦ eval_localConstructibleStepFormula w ε) e]
  change (IsOrdinal (e 1) ∧ e 0 = IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1)) ↔ _
  exact and_congr_right (fun hα ↦ by
    rw [transitiveDefRecursion_eq_constructibleHierarchy hα])

private theorem localConstructibleValue {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (levyRecursionValueFormula localConstructibleStepFormula) ↔
      ∃ f ∈ M, IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1) f ∧
        e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet f := by
  have hEnv (f : V) (hf : f ∈ M) : ∀ i, (f :> e) i ∈ M :=
    fun i ↦ Fin.cases hf he i
  have hHistory (f : V) (hf : f ∈ M) :
      evalInSet M (f :> e) Empty.elim
        ((levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0,#2]) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1) f := by
    rw [evalInSet_closed_subst M _ _ _ (hEnv f hf)]
    exact evalInSet_localConstructibleHistoryFormula hTrans hClosed hEmpty _
      (by intro i; fin_cases i; exact hf; exact he 1)
  have hStep (f : V) (hf : f ∈ M) (hfun : IsFunction f) :
      evalInSet M (f :> e) Empty.elim (localConstructibleStepFormula.subst ![#1,#0]) ↔
        e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet f := by
    rw [evalInSet_closed_subst M _ _ _ (hEnv f hf)]
    exact evalInSet_localConstructibleStepFormula hTrans hClosed hEmpty _
      (by intro i; fin_cases i; exact he 0; exact hf) hfun
  rw [levyRecursionValueFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨hh,hs⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
    have hGraph := (hHistory f hf).mp hh
    exact ⟨f,hf,hGraph,(hStep f hf hGraph.1).mp hs⟩
  · rintro ⟨f,hf,hGraph,hs⟩
    exact ⟨f,hf,(hHistory f hf).mpr hGraph,(hStep f hf hGraph.1).mpr hs⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem localConstructibleOrdinal {M : V} (hTrans : IsTransitive M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim
      (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → Empty) ▹
        IsOrdinal.dfn) ↔ IsOrdinal (e 1) := by
  rw [localBounded hTrans (isOrdinal_membershipBounded.rew _) _ he,
    Semiformula.eval_map]
  exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) (fun _ : Fin 1 ↦ e 1)

/-- Local hierarchy certificates are sound in every transitive carrier
closed under the ten primitives. No local ZF or history-existence premise
is used for this implication. -/
theorem evalInSet_localConstructibleHierarchyFormula_sound {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleHierarchyFormula →
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  intro h
  obtain ⟨hord,hvalue⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
  have hα := (localConstructibleOrdinal hTrans e he).mp hord
  obtain ⟨f,_hf,hGraph,hy⟩ := (localConstructibleValue hTrans hClosed hEmpty e he).mp hvalue
  have hEq := (IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet)
    (IsOrdinal.succLimitRecursionStep_definable (∅ : V) transitiveDefinablePowerSet
      transitiveDefinablePowerSet.definable) hα).mp ⟨f,hGraph,hy⟩
  exact ⟨hα,hEq.trans (transitiveDefRecursion_eq_constructibleHierarchy hα)⟩

/-- Completeness requires only the canonical earlier history to be an
actual member of the carrier, not a whole operation hull or local ZF. -/
theorem evalInSet_localConstructibleHierarchyFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hHistory : constructibleHistory (e 1) ∈ M) :
    evalInSet M e Empty.elim localConstructibleHierarchyFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  constructor
  · exact evalInSet_localConstructibleHierarchyFormula_sound hTrans hClosed hEmpty e he
  · rintro ⟨hα,hy⟩
    apply (evalInSet_and_iff _ _ _ _ _).mpr
    refine ⟨(localConstructibleOrdinal hTrans e he).mpr hα,?_⟩
    apply (localConstructibleValue hTrans hClosed hEmpty e he).mpr
    exact ⟨constructibleHistory (e 1),hHistory,constructibleHistory_recursionGraph hα,
      hy.trans (constructibleHistory_step hα)⟩

end LO.FirstOrder.SetTheory
