module

public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability
public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed number of successor operations on an arbitrary native input.
Every intermediate predecessor is bounded by its claimed successor. -/
def boundedInternalSetFixedContextGraph {ξ : Type*} {m : ℕ} :
    ℕ → Semiterm ℒₛₑₜ ξ m → Semiterm ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m
  | 0,y,x => .rel Language.Eq.eq ![y,x]
  | k+1,y,x => membershipBex y
      (boundedInternalSetFixedContextGraph k #0 (Rew.bShift x) ⋏
        boundedInsertGraph (Rew.bShift y) #0 #0)

theorem boundedInternalSetFixedContextGraph_membershipBounded {ξ : Type*} {m : ℕ}
    (k : ℕ) (y x : Semiterm ℒₛₑₜ ξ m) :
    IsMembershipBounded (boundedInternalSetFixedContextGraph k y x) := by
  induction k generalizing m with
  | zero => exact .rel _ _
  | succ k ih => exact .bex y (.and (ih _ _) (boundedInsertGraph_membershipBounded _ _ _))

/-- One fixed head row. Arguments f,K,L,R; both numeral indices and the
actual tagged output are independently checked inside their named bounds. -/
def boundedInternalSetPrefixHeadClause (j s : ℕ) : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (membershipBex #3 (membershipBex #5
    (boundedNumeralGraph j #2 ⋏
      (boundedNumeralGraph s #1 ⋏
        (boundedTaggedKPairGraph 0 #0 #1 ⋏ boundedPairMemGraph #3 #2 #0)))))

theorem boundedInternalSetPrefixHeadClause_membershipBounded (j s : ℕ) :
    IsMembershipBounded (boundedInternalSetPrefixHeadClause j s) :=
  .bex #1 (.bex #3 (.bex #5
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _))))))

/-- Every native tail index gets its two fixed successor shifts checked.
Arguments f,n,K,L,R; no entire term carrier is a certificate parameter. -/
def boundedInternalSetPrefixTailClause (k l : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBall #1 (membershipBex #3 (membershipBex #5 (membershipBex #7
    (boundedInternalSetFixedContextGraph k #2 #3 ⋏
      (boundedInternalSetFixedContextGraph l #1 #3 ⋏
        (boundedTaggedKPairGraph 0 #0 #1 ⋏ boundedPairMemGraph #4 #2 #0))))))

theorem boundedInternalSetPrefixTailClause_membershipBounded (k l : ℕ) :
    IsMembershipBounded (boundedInternalSetPrefixTailClause k l) :=
  .ball #1 (.bex #3 (.bex #5 (.bex #7
    (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
      (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _)))))))

private theorem prefix_matrix_conj_bounded {k m : ℕ} {φ : Fin k → Semisentence ℒₛₑₜ m}
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.conj φ) := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (hφ 0) (ih (fun i ↦ hφ i.succ))

/-- Exact prefix-reindexing map certificate. Arguments f,n,K,L,R.
Only the fixed finite prefix and its reindexing are external; the tail n
is native. K and L are checked source and target contexts, respectively. -/
def boundedInternalSetPrefixTermMap {k l : ℕ} (σ : Fin k → Fin l) : Semisentence ℒₛₑₜ 5 :=
  boundedNaturalGraph #1 ⋏
    (boundedInternalSetFixedContextGraph k #2 #1 ⋏
      (boundedInternalSetFixedContextGraph l #3 #1 ⋏
        (boundedRangeGraph #4 #0 ⋏
          (boundedFunctionGraph #0 #2 #4 ⋏
            ((Matrix.conj fun i : Fin k ↦ boundedInternalSetPrefixHeadClause i.val (σ i).val).subst
              ![#0,#2,#3,#4] ⋏ boundedInternalSetPrefixTailClause k l)))))

theorem boundedInternalSetPrefixTermMap_membershipBounded {k l : ℕ} (σ : Fin k → Fin l) :
    IsMembershipBounded (boundedInternalSetPrefixTermMap σ) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
      (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
        (.and (boundedRangeGraph_membershipBounded _ _)
          (.and (boundedFunctionGraph_membershipBounded _ _ _)
            (.and ((prefix_matrix_conj_bounded
              (fun _ ↦ boundedInternalSetPrefixHeadClause_membershipBounded _ _)).subst _)
              (boundedInternalSetPrefixTailClause_membershipBounded _ _))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetFixedContextGraph_iff {ξ : Type*} {m : ℕ} (k : ℕ)
    (y x : Semiterm ℒₛₑₜ ξ m) (e : Fin m → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFixedContextGraph k y x) ↔
      y.valm V e ε = internalSetNativeContext k (x.valm V e ε) := by
  induction k generalizing m with
  | zero => simp [boundedInternalSetFixedContextGraph,internalSetNativeContext]
  | succ k ih =>
    have hRaw : Semiformula.Evalm V e ε (boundedInternalSetFixedContextGraph (k+1) y x) ↔
        ∃ u ∈ y.valm V e ε, u = internalSetNativeContext k (x.valm V e ε) ∧
          y.valm V e ε = succ u := by
      simp [boundedInternalSetFixedContextGraph,ih,eval_boundedInsertGraph_iff,SetTheory.succ]
    rw [hRaw]
    constructor
    · rintro ⟨u,_hu,rfl,h⟩
      exact h
    · intro h
      exact ⟨_,h ▸ mem_succ_self _,rfl,h⟩

private theorem eval_prefix_head (j s : ℕ) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetPrefixHeadClause j s) ↔
      (j : V) ∈ e 1 ∧ (s : V) ∈ e 2 ∧ internalSetBvar (s : V) ∈ e 3 ∧
        (⟨(j : V),internalSetBvar (s : V)⟩ₖ : V) ∈ e 0 := by
  simp [boundedInternalSetPrefixHeadClause,eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedPairMemGraph_iff,internalSetBvar,cast_zero_def]

private theorem eval_prefix_tail (k l : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetPrefixTailClause k l) ↔
      ∀ i ∈ e 1, internalSetNativeContext k i ∈ e 2 ∧ internalSetNativeContext l i ∈ e 3 ∧
        internalSetBvar (internalSetNativeContext l i) ∈ e 4 ∧
          (⟨internalSetNativeContext k i,internalSetBvar (internalSetNativeContext l i)⟩ₖ : V) ∈ e 0 := by
  simp [boundedInternalSetPrefixTailClause,eval_boundedInternalSetFixedContextGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedPairMemGraph_iff,internalSetBvar,cast_zero_def]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_prefix_matrix_conj {k m : ℕ} (φ : Fin k → Semisentence ℒₛₑₜ m)
    (e : Fin m → V) : V ⊧/e (Matrix.conj φ) ↔ ∀ i, V ⊧/e (φ i) := by
  induction k with
  | zero => simp [Matrix.conj]
  | succ k ih => simp [Matrix.conj,ih,Fin.forall_fin_succ,Matrix.vecTail]

@[simp] theorem eval_boundedInternalSetPrefixTermMap_iff {k l : ℕ}
    (σ : Fin k → Fin l) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetPrefixTermMap σ) ↔
      e 1 ∈ (ω : V) ∧ e 2 = internalSetNativeContext k (e 1) ∧
        e 3 = internalSetNativeContext l (e 1) ∧ e 4 = range (e 0) ∧ e 0 ∈ (e 4) ^ (e 2) ∧
          (∀ i : Fin k, (i.val : V) ∈ e 2 ∧ ((σ i).val : V) ∈ e 3 ∧
            internalSetBvar ((σ i).val : V) ∈ e 4 ∧
              (⟨(i.val : V),internalSetBvar ((σ i).val : V)⟩ₖ : V) ∈ e 0) ∧
          ∀ i ∈ e 1, internalSetNativeContext k i ∈ e 2 ∧ internalSetNativeContext l i ∈ e 3 ∧
            internalSetBvar (internalSetNativeContext l i) ∈ e 4 ∧
              (⟨internalSetNativeContext k i,internalSetBvar (internalSetNativeContext l i)⟩ₖ : V) ∈ e 0 := by
  have hHeads : V ⊧/e
      ((Matrix.conj fun i : Fin k ↦ boundedInternalSetPrefixHeadClause i.val (σ i).val).subst
        ![#0,#2,#3,#4]) ↔
      ∀ i : Fin k, (i.val : V) ∈ e 2 ∧ ((σ i).val : V) ∈ e 3 ∧
        internalSetBvar ((σ i).val : V) ∈ e 4 ∧
          (⟨(i.val : V),internalSetBvar ((σ i).val : V)⟩ₖ : V) ∈ e 0 := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#0,#2,#3,#4] i : Semiterm ℒₛₑₜ Empty 5).valm V e Empty.elim) =
        ![e 0,e 2,e 3,e 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
    rw [eval_prefix_matrix_conj]
    exact forall_congr' (fun i ↦ eval_prefix_head i.val (σ i).val _)
  simp only [boundedInternalSetPrefixTermMap,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedNaturalGraph_iff,
    eval_boundedInternalSetFixedContextGraph_iff,eval_boundedRangeGraph_iff,
    eval_boundedFunctionGraph_iff,hHeads,eval_prefix_tail,Semiterm.val_bvar]
 
private theorem prefix_context_mem {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (k : ℕ) :
    internalSetNativeContext k i ∈ internalSetNativeContext k n := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    change succ (internalSetNativeContext k i) ∈ succ (internalSetNativeContext k n)
    letI := IsOrdinal.nat (internalSetNativeContext_mem_omega hn k)
    letI := IsOrdinal.nat (internalSetNativeContext_mem_omega
      (IsOrdinal.ω.transitive n hn i hi) k)
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem ih))

private theorem prefix_context_index_cases {n j : V} (hn : n ∈ (ω : V)) (k : ℕ)
    (hj : j ∈ internalSetNativeContext k n) :
    (∃ i : Fin k, j = (i.val : V)) ∨ ∃ i ∈ n, j = internalSetNativeContext k i := by
  induction k generalizing j with
  | zero => exact Or.inr ⟨j,hj,rfl⟩
  | succ k ih =>
    change j ∈ succ (internalSetNativeContext k n) at hj
    rcases internalAssignmentIndex_cases (internalSetNativeContext_mem_omega hn k) hj with
      rfl | ⟨a,ha,rfl⟩
    · exact Or.inl ⟨0,by simp only [Fin.val_zero,cast_zero_def]⟩
    · rcases ih ha with ⟨i,hi⟩ | ⟨i,hi,he⟩
      · left
        refine ⟨i.succ,?_⟩
        simpa only [Fin.val_succ,num_succ_def] using congrArg succ hi
      · exact Or.inr ⟨i,hi,congrArg succ he⟩

private theorem termMapPrefix_eq_assignmentPrefix (X m n b : V) {k : ℕ} (t : Fin k → V) :
    internalSetTermMapPrefix X m n t b =
      internalAssignmentPrefix (internalSetTerms X m) n t b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change assignmentPrepend _ _ _ (internalSetTermMapPrefix X m n (fun i ↦ t i.succ) b) = _
    rw [ih]
    rfl

private theorem assignmentPrefix_tail_value {A n v : V} (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) {i : V} (hi : i ∈ n) :
    (internalAssignmentPrefix A n w v) ‘ (internalSetNativeContext k i) = v ‘ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (assignmentPrepend A (internalSetNativeContext k n) (w 0)
      (internalAssignmentPrefix A n (fun j ↦ w j.succ) v)) ‘
        (succ (internalSetNativeContext k i)) = _
    rw [assignmentPrepend_succ (internalAssignmentPrefix_valid hv (fun j ↦ hw j.succ))
      (hw 0) (prefix_context_mem hv.1 hi k)]
    exact ih (fun j ↦ hw j.succ)

variable [V ⊧ₘ* 𝗭𝗙]

/-- The unchanged inline bound-term map used by native prefix substitution. -/
noncomputable def internalSetPrefixTermMap {k l : ℕ} (X n : V) (σ : Fin k → Fin l) : V :=
  internalSetTermMapPrefix X (internalSetNativeContext l n) n
    (fun i ↦ internalSetBvar ((σ i).val : V))
    (internalSetNativeMapLift X n l (internalSetBoundIdentity n))

instance internalSetPrefixTermMap.definable {k l : ℕ} (σ : Fin k → Fin l) :
    ℒₛₑₜ-function₂[V] (fun X n ↦ internalSetPrefixTermMap X n σ) := by
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext l) :=
    internalSetNativeContext_function_definable l
  letI : ℒₛₑₜ-function₃[V] (fun X n b ↦ internalSetNativeMapLift X n l b) :=
    internalSetNativeMapLift_function_definable l
  exact internalSetTermMapPrefix_function_definable _ _ _ _ _
    (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalSetNativeContext l) (.projection 1))
    (.projection 1)
    (Language.DefinableFunction₃.comp (F := fun X n b ↦ internalSetNativeMapLift X n l b)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 1)))
    (fun _ ↦ .const _)

theorem internalSetPrefixTermMap_mem_function {k l : ℕ} (σ : Fin k → Fin l)
    {X n : V} (hn : n ∈ (ω : V)) :
    internalSetPrefixTermMap X n σ ∈
      internalSetTerms X (internalSetNativeContext l n) ^ internalSetNativeContext k n :=
  internalSetTermMapPrefix_mem_function hn
    (internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l)
    (fun i ↦ isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn l,internalSetNativeContext_prefixIndex hn (σ i)⟩)

theorem internalSetPrefixTermMap_head_value {k l : ℕ} (σ : Fin k → Fin l)
    {X n : V} (hn : n ∈ (ω : V)) (i : Fin k) :
    (internalSetPrefixTermMap X n σ) ‘ (i.val : V) = internalSetBvar ((σ i).val : V) := by
  unfold internalSetPrefixTermMap
  rw [termMapPrefix_eq_assignmentPrefix]
  exact internalAssignmentPrefix_value
    ⟨hn,internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l⟩
    (fun j ↦ mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn l,internalSetNativeContext_prefixIndex hn (σ j)⟩)) i

private theorem nativeMapLift_identity_value {X n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (l : ℕ) :
    (internalSetNativeMapLift X n l (internalSetBoundIdentity n)) ‘ i =
      internalSetBvar (internalSetNativeContext l i) := by
  induction l with
  | zero => exact internalSetBoundIdentity_value hi
  | succ l ih =>
    change (internalSetShiftMap X (internalSetNativeContext l n)
      (internalSetNativeMapLift X n l (internalSetBoundIdentity n))) ‘ i =
        internalSetBvar (succ (internalSetNativeContext l i))
    rw [internalSetShiftMap_value
      (internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l) hi,
      ih,internalSetTermShift_bvar]

theorem internalSetPrefixTermMap_tail_value {k l : ℕ} (σ : Fin k → Fin l)
    {X n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetPrefixTermMap X n σ) ‘ (internalSetNativeContext k i) =
      internalSetBvar (internalSetNativeContext l i) := by
  unfold internalSetPrefixTermMap
  rw [termMapPrefix_eq_assignmentPrefix,
    assignmentPrefix_tail_value
      ⟨hn,internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l⟩
      (fun j ↦ mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega hn l,internalSetNativeContext_prefixIndex hn (σ j)⟩)) hi]
  exact nativeMapLift_identity_value hn hi l

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem prefix_function_eq_of_values {f g D A B : V}
    (hf : f ∈ A ^ D) (hg : g ∈ B ^ D) (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g :=
  nativeFunction_eq_of_values
    (mem_function_of_mem_function_of_subset hf (fun _ hx ↦ mem_union_iff.mpr (.inl hx)))
    (mem_function_of_mem_function_of_subset hg (fun _ hx ↦ mem_union_iff.mpr (.inr hx))) h

theorem boundedInternalSetPrefixTermMap_sound {k l : ℕ} (σ : Fin k → Fin l)
    {X f n K L R : V} (h : V ⊧/![f,n,K,L,R] (boundedInternalSetPrefixTermMap σ)) :
    n ∈ (ω : V) ∧ K = internalSetNativeContext k n ∧ L = internalSetNativeContext l n ∧
      f = internalSetPrefixTermMap X n σ := by
  have hData := (eval_boundedInternalSetPrefixTermMap_iff σ _).mp h
  change n ∈ (ω : V) ∧ K = internalSetNativeContext k n ∧
    L = internalSetNativeContext l n ∧ R = range f ∧ f ∈ R ^ K ∧
    (∀ i : Fin k, (i.val : V) ∈ K ∧ ((σ i).val : V) ∈ L ∧
      internalSetBvar ((σ i).val : V) ∈ R ∧
        (⟨(i.val : V),internalSetBvar ((σ i).val : V)⟩ₖ : V) ∈ f) ∧
    (∀ i ∈ n, internalSetNativeContext k i ∈ K ∧ internalSetNativeContext l i ∈ L ∧
      internalSetBvar (internalSetNativeContext l i) ∈ R ∧
        (⟨internalSetNativeContext k i,internalSetBvar (internalSetNativeContext l i)⟩ₖ : V) ∈ f)
    at hData
  obtain ⟨hn,rfl,rfl,_hRange,hf,hHeads,hTail⟩ := hData
  refine ⟨hn,rfl,rfl,?_⟩
  apply prefix_function_eq_of_values hf (internalSetPrefixTermMap_mem_function σ hn)
  intro j hj
  rcases prefix_context_index_cases hn k hj with ⟨i,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [value_eq_of_kpair_mem hf (hHeads i).2.2.2,internalSetPrefixTermMap_head_value σ hn]
  · rw [value_eq_of_kpair_mem hf (hTail i hi).2.2.2,internalSetPrefixTermMap_tail_value σ hn hi]

theorem boundedInternalSetPrefixTermMap_complete {k l : ℕ} (σ : Fin k → Fin l)
    {X n : V} (hn : n ∈ (ω : V)) :
    V ⊧/![internalSetPrefixTermMap X n σ,n,internalSetNativeContext k n,
      internalSetNativeContext l n,range (internalSetPrefixTermMap X n σ)]
        (boundedInternalSetPrefixTermMap σ) := by
  let f := internalSetPrefixTermMap X n σ
  have hf := internalSetPrefixTermMap_mem_function (X := X) σ hn
  letI : IsFunction f := IsFunction.of_mem hf
  have hRow {j : V} (hj : j ∈ internalSetNativeContext k n) :
      (⟨j,f ‘ j⟩ₖ : V) ∈ f :=
    (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hf).symm ▸ hj)).mp rfl
  apply (eval_boundedInternalSetPrefixTermMap_iff σ _).mpr
  refine ⟨hn,rfl,rfl,rfl,mem_function_range_of_mem_function hf,?_,?_⟩
  · intro i
    have hs := internalSetNativeContext_prefixIndex hn i
    have ht := internalSetNativeContext_prefixIndex hn (σ i)
    have h := hRow hs
    rw [internalSetPrefixTermMap_head_value σ hn] at h
    exact ⟨hs,ht,mem_range_of_kpair_mem h,h⟩
  · intro i hi
    have hs := prefix_context_mem hn hi k
    have ht := prefix_context_mem hn hi l
    have h := hRow hs
    rw [internalSetPrefixTermMap_tail_value σ hn hi] at h
    exact ⟨hs,ht,mem_range_of_kpair_mem h,h⟩

private theorem prefix_map_hf_values {k l : ℕ} (σ : Fin k → Fin l) {X n : V}
    (hn : n ∈ (ω : V)) :
    ∀ j ∈ domain (internalSetPrefixTermMap X n σ),
      (internalSetPrefixTermMap X n σ) ‘ j ∈ cumulativeHierarchy (ω : V) := by
  intro j hj
  have hj' : j ∈ internalSetNativeContext k n :=
    domain_eq_of_mem_function (internalSetPrefixTermMap_mem_function σ hn) ▸ hj
  rcases prefix_context_index_cases hn k hj' with ⟨i,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [internalSetPrefixTermMap_head_value σ hn]
    exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (σ i).val))
  · rw [internalSetPrefixTermMap_tail_value σ hn hi]
    exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega
        (internalSetNativeContext_mem_omega (IsOrdinal.ω.transitive n hn i hi) l))

/-- The actual bound-only prefix map is HF independently of its free-name
set. Native n can be externally nonstandard. -/
theorem internalSetPrefixTermMap_mem_cumulativeHierarchy_omega {k l : ℕ}
    (σ : Fin k → Fin l) {X n : V} (hn : n ∈ (ω : V)) :
    internalSetPrefixTermMap X n σ ∈ cumulativeHierarchy (ω : V) := by
  have hf := internalSetPrefixTermMap_mem_function (X := X) σ hn
  have hDomain : domain (internalSetPrefixTermMap X n σ) ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn k)
  exact (IsFunction.of_mem hf).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    hDomain (isFinite_of_mem_cumulativeHierarchy_omega hDomain) (prefix_map_hf_values σ hn)

theorem internalSetPrefixTermMap_range_mem_cumulativeHierarchy_omega {k l : ℕ}
    (σ : Fin k → Fin l) {X n : V} (hn : n ∈ (ω : V)) :
    range (internalSetPrefixTermMap X n σ) ∈ cumulativeHierarchy (ω : V) := by
  have hf := internalSetPrefixTermMap_mem_function (X := X) σ hn
  have hDomain : domain (internalSetPrefixTermMap X n σ) ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn k)
  exact (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    (isFinite_of_mem_cumulativeHierarchy_omega hDomain) (prefix_map_hf_values σ hn)

end LO.FirstOrder.SetTheory

