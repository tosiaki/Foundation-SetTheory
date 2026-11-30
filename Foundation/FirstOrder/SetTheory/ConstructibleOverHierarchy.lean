module

public import Foundation.FirstOrder.SetTheory.DefinablePowerSet
public import Foundation.FirstOrder.SetTheory.OrdinalPart
public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import Foundation.FirstOrder.SetTheory.Rank
public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.ConstructibleClass
public import Foundation.FirstOrder.SetTheory.ContinuousTransitiveFormulaReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Constructible Hierarchy over a Transitive Closure `L(A)`

We first develop the general constructible hierarchy `constructibleFromHierarchy T α` starting
from an arbitrary seed set `T`:
- `L_0(T) = T`,
- `L_{α+1}(T) = Def(L_α(T))`,
- `L_δ(T) = ⋃_{β < δ} L_β(T)` for limit ordinals `δ`,

and prove that whenever `T` is transitive:
- every stage `L_α(T)` is transitive,
- the stages form a cumulative continuous transitive chain containing `T` as a subset of `L_0(T)`
  and as a member of `L_1(T)`,
- every ordinal `α` satisfies `α ⊆ L_α(T)` and `α ∈ L_{α+1}(T)`,
- the union class `IsConstructibleFrom T` is transitive and satisfies Lévy reflection.

We then define the standard constructible hierarchy over an arbitrary set `A`,
`constructibleOverHierarchy A α := constructibleFromHierarchy (transitiveClosure {A}) α`,
whose initial stage is the transitive closure of `{A}` (`insert A (transitiveClosure A)`, the
smallest transitive set containing `A` as a member). Thus for **every** set `A` (without
requiring `A` to be transitive):
- every stage `L_α(A)` is transitive and the class `L(A)` is transitive,
- `A ∈ L_0(A) ⊆ L(A)`, `A ⊆ L_0(A)`, and `transitiveClosure A ∈ L_1(A) ⊆ L(A)`.

In addition, specializing `constructibleFromHierarchy` to `T = transitiveClosure A` directly
gives transitivity and all stage properties for the hierarchy starting at `transitiveClosure A`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Transitive Closure of `{A}` -/

theorem transitiveClosure_singleton_eq_insert (A : V) :
    transitiveClosure (SetTheory.singleton A) = insert A (transitiveClosure A) := by
  have hInsTrans : IsTransitive (insert A (transitiveClosure A)) := by
    refine ⟨?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with hEq | hxTC
    · rw [hEq] at hy
      exact mem_insert.mpr (Or.inr (subset_transitiveClosure A y hy))
    · exact mem_insert.mpr (Or.inr ((transitiveClosure.isTransitive A).transitive x hxTC y hy))
  apply subset_antisymm
  · apply transitiveClosure_minimal hInsTrans
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact mem_insert.mpr (Or.inl rfl)
  · have hAMem : A ∈ transitiveClosure (SetTheory.singleton A) :=
      subset_transitiveClosure (SetTheory.singleton A) A (mem_singleton_iff.mpr rfl)
    have hASub : A ⊆ transitiveClosure (SetTheory.singleton A) :=
      (transitiveClosure.isTransitive (SetTheory.singleton A)).transitive A hAMem
    have hTCSub : transitiveClosure A ⊆ transitiveClosure (SetTheory.singleton A) :=
      transitiveClosure_minimal inferInstance hASub
    intro x hx
    rcases mem_insert.mp hx with rfl | hxTC
    · exact hAMem
    · exact hTCSub x hxTC

theorem mem_transitiveClosure_singleton_self (A : V) :
    A ∈ transitiveClosure (SetTheory.singleton A) :=
  subset_transitiveClosure (SetTheory.singleton A) A (mem_singleton_iff.mpr rfl)

theorem subset_transitiveClosure_singleton (A : V) :
    A ⊆ transitiveClosure (SetTheory.singleton A) :=
  (transitiveClosure.isTransitive (SetTheory.singleton A)).transitive A
    (mem_transitiveClosure_singleton_self A)

theorem transitiveClosure_subset_transitiveClosure_singleton (A : V) :
    transitiveClosure A ⊆ transitiveClosure (SetTheory.singleton A) :=
  transitiveClosure_minimal inferInstance (subset_transitiveClosure_singleton A)

theorem rank_mem_rank_of_mem_transitiveClosure {A x : V} (hx : x ∈ transitiveClosure A) :
    rank x ∈ rank A := by
  have hStep : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate A n, rank y ∈ rank A := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate A n, rank y ∈ rank A) (by definability)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact rank_lt_of_mem hy
    · intro n hn ih y hy
      rw [unionIterate_succ A hn] at hy
      obtain ⟨z, hzn, hyz⟩ := mem_sUnion_iff.mp hy
      exact (rank_isOrdinal A).transitive (rank z) (ih z hzn) (rank y) (rank_lt_of_mem hyz)
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  exact hStep n hn x hxn

theorem not_mem_transitiveClosure_self (A : V) : A ∉ transitiveClosure A := fun h ↦
  mem_irrefl (rank A) (rank_mem_rank_of_mem_transitiveClosure h)

/-! ### Constructible Hierarchy Starting from a Seed Set `T` -/

/-- The constructible hierarchy starting from an arbitrary initial set `T`:
`L_0(T) = T`, `L_{α+1}(T) = Def(L_α(T))`, and `L_δ(T) = ⋃_{β < δ} L_β(T)` at limits. -/
noncomputable def constructibleFromHierarchy (T α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep T definablePowerSet) α

instance constructibleFromHierarchy.definable_two :
    ℒₛₑₜ-function₂[V] constructibleFromHierarchy :=
  IsOrdinal.transfiniteRecursionValueFnVar_definable
    (Φ := fun T ↦ IsOrdinal.SuccLimitRecursionStep T definablePowerSet)
    (IsOrdinal.succLimitRecursionStep_definable_varInit definablePowerSet definablePowerSet.definable)

instance constructibleFromHierarchy.definable (T : V) :
    ℒₛₑₜ-function₁[V] (constructibleFromHierarchy T) := by
  definability

@[simp] theorem constructibleFromHierarchy_zero (T : V) :
    constructibleFromHierarchy T (0 : V) = T :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    T definablePowerSet definablePowerSet.definable

theorem constructibleFromHierarchy_succ (T : V) {α : V} (hα : IsOrdinal α) :
    constructibleFromHierarchy T (succ α) = definablePowerSet (constructibleFromHierarchy T α) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    T definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleFromHierarchy_limit (T : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ constructibleFromHierarchy T α ↔ ∃ β ∈ α, x ∈ constructibleFromHierarchy T β :=
  IsOrdinal.mem_succLimitRecursionValue_limit
    T definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleFromHierarchy_succ (T : V) {α x : V} (hα : IsOrdinal α) :
    x ∈ constructibleFromHierarchy T (succ α) ↔
      IsSetDefinableSubset (constructibleFromHierarchy T α) x := by
  rw [constructibleFromHierarchy_succ T hα]
  exact mem_definablePowerSet

@[simp] theorem constructibleFromHierarchy_empty (α : V) :
    constructibleFromHierarchy (∅ : V) α = constructibleHierarchy α := rfl

/-- When the initial seed `T` is transitive, every stage `L_α(T)` is transitive. -/
theorem constructibleFromHierarchy_isTransitive {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    IsTransitive (constructibleFromHierarchy T α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (constructibleFromHierarchy T α.val) := by
    apply transfinite_induction
      (P := fun α ↦ IsTransitive (constructibleFromHierarchy T α)) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleFromHierarchy_zero]
      exact hT
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, constructibleFromHierarchy_succ T ho]
      exact definablePowerSet_isTransitive (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb))
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := (mem_constructibleFromHierarchy_limit T hl).mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_constructibleFromHierarchy_limit T hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem constructibleFromHierarchy_subset_succ {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T (succ α) := by
  rw [constructibleFromHierarchy_succ T hα]
  exact (constructibleFromHierarchy_isTransitive hT hα).subset_definablePowerSet

theorem constructibleFromHierarchy_succ_subset_power (T : V) {α : V} (hα : IsOrdinal α) :
    constructibleFromHierarchy T (succ α) ⊆ ℘ (constructibleFromHierarchy T α) := by
  rw [constructibleFromHierarchy_succ T hα]
  exact definablePowerSet_subset_power _

theorem constructibleFromHierarchy_subset_of_mem {T α β : V}
    (hT : IsTransitive T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val,
      constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β.val := by
    apply transfinite_induction
      (P := fun β ↦ ∀ α ∈ β, constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β)
      (by definability)
    intro β ih α hα
    by_cases hz : β.val = 0
    · rw [hz] at hα
      exact (not_mem_empty hα).elim
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he] at hα ⊢
      rcases mem_succ_iff.mp hα with rfl | hαγ
      · exact constructibleFromHierarchy_subset_succ hT ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (constructibleFromHierarchy_subset_succ hT ho)
    · have hl : IsLimitOrdinal β.val := ⟨β.ordinal, hz, hs⟩
      exact fun x hx ↦ (mem_constructibleFromHierarchy_limit T hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem constructibleFromHierarchy_mono {T α β : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β := by
  letI := hα
  letI := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact constructibleFromHierarchy_subset_of_mem hT hβ hm

theorem constructibleFromHierarchy_mem_succ (T : V) {α : V} (hα : IsOrdinal α) :
    constructibleFromHierarchy T α ∈ constructibleFromHierarchy T (succ α) := by
  rw [constructibleFromHierarchy_succ T hα]
  exact mem_definablePowerSet_self _

theorem constructibleFromHierarchy_mem_of_mem {T α β : V}
    (hT : IsTransitive T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleFromHierarchy T α ∈ constructibleFromHierarchy T β := by
  letI := hβ
  letI := hβ.of_mem hαβ
  exact constructibleFromHierarchy_mono hT (IsOrdinal.succ (α := α)) hβ
    (IsOrdinal.succ_subset_of_mem hαβ) _ (constructibleFromHierarchy_mem_succ T inferInstance)

theorem constructibleFromHierarchy_ssubset_of_mem {T α β : V}
    (hT : IsTransitive T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleFromHierarchy T α ⊊ constructibleFromHierarchy T β := by
  refine ⟨constructibleFromHierarchy_subset_of_mem hT hβ hαβ, ?_⟩
  intro he
  have hm := constructibleFromHierarchy_mem_of_mem hT hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

theorem subset_constructibleFromHierarchy {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    T ⊆ constructibleFromHierarchy T α := by
  simpa only [constructibleFromHierarchy_zero] using
    constructibleFromHierarchy_mono hT IsOrdinal.zero hα (by rw [zero_def]; exact empty_subset α)

theorem mem_constructibleFromHierarchy_succ_zero (T : V) :
    T ∈ constructibleFromHierarchy T (succ (0 : V)) := by
  simpa only [constructibleFromHierarchy_zero] using
    constructibleFromHierarchy_mem_succ T (IsOrdinal.zero (V := V))

/-- For any transitive set `M` and ordinal `β ⊆ M`, `β` already belongs to `Def(M)`:
either `β ∈ M ⊆ Def(M)`, or `β = ordinalPart M ∈ Def(M)`. -/
private theorem ordinal_mem_definablePowerSet_of_subset {M β : V}
    (hM : IsTransitive M) (hβ : IsOrdinal β) (hSub : β ⊆ M) :
    β ∈ definablePowerSet M := by
  by_cases hβM : β ∈ M
  · exact hM.subset_definablePowerSet β hβM
  · have hPart : ordinalPart M = β := by
      apply mem_ext
      intro γ
      rw [mem_ordinalPart]
      constructor
      · rintro ⟨hγM, hγ⟩
        letI := hγ
        letI := hβ
        rcases IsOrdinal.mem_trichotomy (α := γ) (β := β) with hLt | rfl | hGt
        · exact hLt
        · exact (hβM hγM).elim
        · exact (hβM (hM.transitive γ hγM β hGt)).elim
      · intro hγβ
        exact ⟨hSub γ hγβ, hβ.of_mem hγβ⟩
    simpa only [hPart] using hM.ordinalPart_mem_definablePowerSet

/-- Every ordinal `α` is a subset of `L_α(T)` for any transitive seed `T`. -/
theorem ordinal_subset_constructibleFromHierarchy {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    α ⊆ constructibleFromHierarchy T α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ constructibleFromHierarchy T α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ⊆ constructibleFromHierarchy T α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, zero_def]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      have hTrans := constructibleFromHierarchy_isTransitive hT hβ
      have hβNext : β ∈ definablePowerSet (constructibleFromHierarchy T β) :=
        ordinal_mem_definablePowerSet_of_subset hTrans hβ hPrev
      rw [he, constructibleFromHierarchy_succ T hβ]
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · exact hβNext
      · exact hTrans.subset_definablePowerSet x (hPrev x hx)
    · have hLimit : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      intro x hx
      have hxOrd := α.ordinal.of_mem hx
      have hsx := hLimit.succ_mem hx
      exact (mem_constructibleFromHierarchy_limit T hLimit).mpr
        ⟨succ x, hsx, ih ⟨succ x, hxOrd.succ⟩ (Ordinal.lt_def.mpr hsx) x (mem_succ_self x)⟩
  exact hall ⟨α, hα⟩

/-- Every ordinal `α` belongs to `L_{α+1}(T)` for any transitive seed `T`. -/
theorem ordinal_mem_constructibleFromHierarchy_succ {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    α ∈ constructibleFromHierarchy T (succ α) :=
  ordinal_subset_constructibleFromHierarchy hT hα.succ α (mem_succ_self α)

theorem constructibleFromHierarchy_isContinuousTransitiveChain {T : V} (hT : IsTransitive T) :
    IsContinuousTransitiveChain (constructibleFromHierarchy T) :=
  ⟨fun _ hα ↦ constructibleFromHierarchy_isTransitive hT hα,
    fun _ _ hα hβ h ↦ constructibleFromHierarchy_mono hT hα hβ h,
    fun _ hδ _ ↦ mem_constructibleFromHierarchy_limit T hδ⟩

/-! ### The Class `L(T)` Generated from a Seed `T` -/

/-- Membership in the class `L(T) = ⋃_{α ∈ Ord} L_α(T)`. -/
def IsConstructibleFrom (T x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ constructibleFromHierarchy T α

instance IsConstructibleFrom.definable (T : V) :
    ℒₛₑₜ-predicate[V] (IsConstructibleFrom T) :=
  ordinalChainUnion.definable (constructibleFromHierarchy T)
    (constructibleFromHierarchy.definable T)

def constructibleFromClass (T : V) : Set V := {x | IsConstructibleFrom T x}

/-- The induced membership structure on `L(T)`. -/
abbrev ConstructibleFrom (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (T : V) := {x : V // IsConstructibleFrom T x}

instance constructibleFromSetStructure (T : V) :
    SetStructure (ConstructibleFrom V T) :=
  submodel (constructibleFromClass T)

@[simp] theorem constructibleFrom_mem_iff {T : V} {x y : ConstructibleFrom V T} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem isConstructibleFrom_of_mem_constructibleFromHierarchy {T α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleFromHierarchy T α) :
    IsConstructibleFrom T x := ⟨α, hα, hx⟩

/-- For any transitive seed `T`, the class `L(T)` is transitive. -/
theorem constructibleFromClass_isTransitive {T : V} (hT : IsTransitive T) :
    IsTransitiveClass (IsConstructibleFrom T) :=
  (constructibleFromHierarchy_isContinuousTransitiveChain hT).transitive_union

theorem IsConstructibleFrom.mem {T x y : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) (hy : y ∈ x) :
    IsConstructibleFrom T y := constructibleFromClass_isTransitive hT x hx y hy

theorem isConstructibleFrom_self (T : V) : IsConstructibleFrom T T :=
  ⟨succ (0 : V), (IsOrdinal.zero (V := V)).succ, mem_constructibleFromHierarchy_succ_zero T⟩

theorem subset_isConstructibleFrom (T : V) : ∀ x ∈ T, IsConstructibleFrom T x :=
  fun x hx ↦ ⟨(0 : V), IsOrdinal.zero, by simpa only [constructibleFromHierarchy_zero] using hx⟩

theorem isConstructibleFrom_of_isOrdinal {T α : V} (hT : IsTransitive T) (hα : IsOrdinal α) :
    IsConstructibleFrom T α :=
  ⟨succ α, hα.succ, ordinal_mem_constructibleFromHierarchy_succ hT hα⟩

theorem isConstructibleFrom_empty {T : V} (hT : IsTransitive T) :
    IsConstructibleFrom T (∅ : V) :=
  isConstructibleFrom_of_isOrdinal hT (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance constructibleFromNonempty (T : V) : Nonempty (ConstructibleFrom V T) :=
  ⟨⟨T, isConstructibleFrom_self T⟩⟩

theorem isConstructibleFrom_omega {T : V} (hT : IsTransitive T) :
    IsConstructibleFrom T (ω : V) :=
  isConstructibleFrom_of_isOrdinal hT inferInstance

theorem isConstructibleFrom_constructibleFromHierarchy (T : V) {α : V} (hα : IsOrdinal α) :
    IsConstructibleFrom T (constructibleFromHierarchy T α) :=
  ⟨succ α, hα.succ, constructibleFromHierarchy_mem_succ T hα⟩

theorem exists_constructibleFromHierarchy_stage_of_subset {T X : V}
    (hT : IsTransitive T) (hX : ∀ x ∈ X, IsConstructibleFrom T x) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ constructibleFromHierarchy T α :=
  (constructibleFromHierarchy_isContinuousTransitiveChain hT).exists_stage_of_subset_union
    (constructibleFromHierarchy.definable T) hX

theorem exists_constructibleFromHierarchy_stage_of_finite {T : V} (hT : IsTransitive T) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsConstructibleFrom T (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ constructibleFromHierarchy T α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α, hα, hHead⟩ := he 0
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β, hMax, ?_⟩
    intro i
    exact Fin.cases
      (constructibleFromHierarchy_mono hT hα hMax (subset_union_left α β) _ hHead)
      (fun j ↦ constructibleFromHierarchy_mono hT hβ hMax (subset_union_right α β) _ (hTail j)) i

theorem exists_constructibleFromHierarchy_stage_for_params {T : V} (hT : IsTransitive T) {n : ℕ}
    (X : V) (hX : IsConstructibleFrom T X) (e : Fin n → V) (he : ∀ i, IsConstructibleFrom T (e i)) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleFromHierarchy T α ∧
      ∀ i, e i ∈ constructibleFromHierarchy T α := by
  obtain ⟨α, hα, h⟩ := exists_constructibleFromHierarchy_stage_of_finite hT (X :> e)
    (fun i ↦ Fin.cases hX he i)
  exact ⟨α, hα, h 0, fun i ↦ h i.succ⟩

theorem exists_constructibleFromHierarchy_reflecting_formula_family_limit {T : V}
    (hT : IsTransitive T) (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsConstructibleFrom T x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleFromHierarchy T δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (IsConstructibleFrom T)
        (constructibleFromHierarchy T δ) p.formula :=
  (constructibleFromHierarchy_isContinuousTransitiveChain hT).exists_reflecting_formula_family_limit_of_subset_union
    (constructibleFromHierarchy.definable T) ps X hβ hX

theorem constructibleFrom_eval_iff (T : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → ConstructibleFrom V T) :
    ((ConstructibleFrom V T) ⊧/e φ) ↔
      evalInClass (IsConstructibleFrom T) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (constructibleFromClass T) φ e

theorem constructibleFrom_modelsSentence_iff (T : V) (σ : Sentence ℒₛₑₜ) :
    ((ConstructibleFrom V T) ⊧ₘ σ) ↔ evalInClass (IsConstructibleFrom T) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using
    constructibleFrom_eval_iff T σ ![]

/-! ### The Standard Hierarchy `L(A)` Starting from `TC({A})` -/

/-- The constructible hierarchy `L_α(A)` starting from the transitive closure of `{A}`
(`insert A (transitiveClosure A)`), so that `A ∈ L_0(A)` for every set `A`. -/
noncomputable def constructibleOverHierarchy (A α : V) : V :=
  constructibleFromHierarchy (transitiveClosure (SetTheory.singleton A)) α

instance constructibleOverHierarchy.definable_two :
    ℒₛₑₜ-function₂[V] constructibleOverHierarchy := by
  unfold constructibleOverHierarchy
  definability

instance constructibleOverHierarchy.definable (A : V) :
    ℒₛₑₜ-function₁[V] (constructibleOverHierarchy A) := by
  unfold constructibleOverHierarchy
  definability

@[simp] theorem constructibleOverHierarchy_zero (A : V) :
    constructibleOverHierarchy A (0 : V) = transitiveClosure (SetTheory.singleton A) :=
  constructibleFromHierarchy_zero _

theorem constructibleOverHierarchy_zero_eq_insert (A : V) :
    constructibleOverHierarchy A (0 : V) = insert A (transitiveClosure A) := by
  rw [constructibleOverHierarchy_zero, transitiveClosure_singleton_eq_insert]

theorem constructibleOverHierarchy_succ (A : V) {α : V} (hα : IsOrdinal α) :
    constructibleOverHierarchy A (succ α) = definablePowerSet (constructibleOverHierarchy A α) :=
  constructibleFromHierarchy_succ _ hα

theorem mem_constructibleOverHierarchy_limit (A : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ constructibleOverHierarchy A α ↔ ∃ β ∈ α, x ∈ constructibleOverHierarchy A β :=
  mem_constructibleFromHierarchy_limit _ hα

/-- Every stage `L_α(A)` is transitive. -/
theorem constructibleOverHierarchy_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (constructibleOverHierarchy A α) :=
  constructibleFromHierarchy_isTransitive (transitiveClosure.isTransitive _) hα

theorem constructibleOverHierarchy_mono (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleOverHierarchy A α ⊆ constructibleOverHierarchy A β :=
  constructibleFromHierarchy_mono (transitiveClosure.isTransitive _) hα hβ hαβ

theorem mem_constructibleOverHierarchy_zero_self (A : V) :
    A ∈ constructibleOverHierarchy A (0 : V) := by
  rw [constructibleOverHierarchy_zero]
  exact mem_transitiveClosure_singleton_self A

theorem mem_constructibleOverHierarchy_self (A : V) {α : V} (hα : IsOrdinal α) :
    A ∈ constructibleOverHierarchy A α :=
  subset_constructibleFromHierarchy (transitiveClosure.isTransitive _) hα A
    (mem_transitiveClosure_singleton_self A)

theorem transitiveClosure_mem_constructibleOverHierarchy_succ_zero (A : V) :
    transitiveClosure A ∈ constructibleOverHierarchy A (succ (0 : V)) := by
  rw [constructibleOverHierarchy_succ A IsOrdinal.zero, constructibleOverHierarchy_zero]
  let φ : Semisentence ℒₛₑₜ 2 := .nrel Language.Set.Rel.eq ![#0, #1]
  apply mem_definablePowerSet_of_evalInSet φ ![A]
    (Fin.cases (mem_transitiveClosure_singleton_self A) (fun i ↦ Fin.elim0 i))
    (transitiveClosure_subset_transitiveClosure_singleton A)
  intro x hx
  rw [transitiveClosure_singleton_eq_insert] at hx
  simp only [φ, evalInSet_nrel_iff]
  change x ∈ transitiveClosure A ↔ x ≠ A
  constructor
  · intro hxTC hEq
    exact not_mem_transitiveClosure_self A (hEq ▸ hxTC)
  · intro hNe
    rcases mem_insert.mp hx with hEq | hxTC
    · exact (hNe hEq).elim
    · exact hxTC

/-- Membership in `L(A) = ⋃_{α ∈ Ord} L_α(A)`. -/
def IsConstructibleOver (A x : V) : Prop :=
  IsConstructibleFrom (transitiveClosure (SetTheory.singleton A)) x

instance IsConstructibleOver.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsConstructibleOver A) :=
  IsConstructibleFrom.definable _

def constructibleOverClass (A : V) : Set V := {x | IsConstructibleOver A x}

/-- The induced membership structure on `L(A)`. -/
abbrev ConstructibleOver (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (A : V) := {x : V // IsConstructibleOver A x}

instance constructibleOverSetStructure (A : V) :
    SetStructure (ConstructibleOver V A) :=
  submodel (constructibleOverClass A)

/-- `L(A)` is a transitive class. -/
theorem constructibleOverClass_isTransitive (A : V) :
    IsTransitiveClass (IsConstructibleOver A) :=
  constructibleFromClass_isTransitive (transitiveClosure.isTransitive _)

theorem IsConstructibleOver.mem {A x y : V} (hx : IsConstructibleOver A x) (hy : y ∈ x) :
    IsConstructibleOver A y := constructibleOverClass_isTransitive A x hx y hy

/-- `L(A)` contains `A` as an element (`A ∈ L_0(A) ⊆ L(A)`). -/
theorem isConstructibleOver_self (A : V) : IsConstructibleOver A A :=
  ⟨(0 : V), IsOrdinal.zero, mem_constructibleOverHierarchy_zero_self A⟩

instance constructibleOverNonempty (A : V) : Nonempty (ConstructibleOver V A) :=
  ⟨⟨A, isConstructibleOver_self A⟩⟩

/-- Every element of `A` belongs to `L(A)`. -/
theorem subset_isConstructibleOver (A : V) : ∀ x ∈ A, IsConstructibleOver A x :=
  fun _ hx ↦ (isConstructibleOver_self A).mem hx

/-- `transitiveClosure A` belongs to `L(A)` (already at stage `1`). -/
theorem isConstructibleOver_transitiveClosure (A : V) :
    IsConstructibleOver A (transitiveClosure A) :=
  ⟨succ (0 : V), (IsOrdinal.zero (V := V)).succ,
    transitiveClosure_mem_constructibleOverHierarchy_succ_zero A⟩

/-- Every ordinal belongs to `L(A)`. -/
theorem isConstructibleOver_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsConstructibleOver A α :=
  isConstructibleFrom_of_isOrdinal (transitiveClosure.isTransitive _) hα

/-! ### Direct Specializations for Starting Literally at `transitiveClosure A` -/

theorem constructibleFrom_transitiveClosure_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (constructibleFromHierarchy (transitiveClosure A) α) :=
  constructibleFromHierarchy_isTransitive (transitiveClosure.isTransitive A) hα

theorem constructibleFromClass_transitiveClosure_isTransitive (A : V) :
    IsTransitiveClass (IsConstructibleFrom (transitiveClosure A)) :=
  constructibleFromClass_isTransitive (transitiveClosure.isTransitive A)

theorem subset_isConstructibleFrom_transitiveClosure (A : V) :
    ∀ x ∈ A, IsConstructibleFrom (transitiveClosure A) x :=
  fun x hx ↦ subset_isConstructibleFrom (transitiveClosure A) x (subset_transitiveClosure A x hx)

theorem isConstructibleFrom_transitiveClosure_self_of_isTransitive {A : V} (hA : IsTransitive A) :
    IsConstructibleFrom (transitiveClosure A) A := by
  rw [transitiveClosure_eq_self hA]
  exact isConstructibleFrom_self A

end LO.FirstOrder.SetTheory
