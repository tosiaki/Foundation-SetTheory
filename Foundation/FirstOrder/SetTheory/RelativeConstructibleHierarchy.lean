module

public import Foundation.FirstOrder.SetTheory.RelativeDefinablePowerSet
public import Foundation.FirstOrder.SetTheory.ConstructibleClass
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private instance relativeDefinablePowerSet_fixed_definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeDefinablePowerSet A) :=
  Language.DefinableFunction₂.comp (F := relativeDefinablePowerSet)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)

/-- The relative constructible hierarchy `L_α[A]`, iterating `Def_A` at successor
ordinals and taking unions at limit ordinals. -/
noncomputable def relativeConstructibleHierarchy (A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ (relativeDefinablePowerSet A)) α

instance relativeConstructibleHierarchy.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleHierarchy A) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable ∅ (relativeDefinablePowerSet A)
      (relativeDefinablePowerSet_fixed_definable A))

@[simp] theorem relativeConstructibleHierarchy_zero (A : V) :
    relativeConstructibleHierarchy A (0 : V) = ∅ :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ∅ (relativeDefinablePowerSet A) (relativeDefinablePowerSet_fixed_definable A)

theorem relativeConstructibleHierarchy_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A (succ α) =
      relativeDefinablePowerSet A (relativeConstructibleHierarchy A α) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ∅ (relativeDefinablePowerSet A) (relativeDefinablePowerSet_fixed_definable A) hα

theorem mem_relativeConstructibleHierarchy_limit (A : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ relativeConstructibleHierarchy A α ↔
      ∃ β ∈ α, x ∈ relativeConstructibleHierarchy A β :=
  IsOrdinal.mem_succLimitRecursionValue_limit
    ∅ (relativeDefinablePowerSet A) (relativeDefinablePowerSet_fixed_definable A) hα

theorem relativeConstructibleHierarchy_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (relativeConstructibleHierarchy A α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (relativeConstructibleHierarchy A α.val) := by
    apply transfinite_induction
      (P := fun α ↦ IsTransitive (relativeConstructibleHierarchy A α)) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero]
      infer_instance
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, relativeConstructibleHierarchy_succ A ho]
      exact relativeDefinablePowerSet_isTransitive (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb))
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := (mem_relativeConstructibleHierarchy_limit A hl).mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_relativeConstructibleHierarchy_limit A hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem relativeConstructibleHierarchy_subset_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  exact (relativeConstructibleHierarchy_isTransitive A hα).subset_relativeDefinablePowerSet

theorem relativeConstructibleHierarchy_succ_subset_power (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A (succ α) ⊆ ℘ (relativeConstructibleHierarchy A α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  exact relativeDefinablePowerSet_subset_power A _

theorem relativeConstructibleHierarchy_subset_of_mem (A : V) {α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val,
      relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β.val := by
    apply transfinite_induction
      (P := fun β ↦ ∀ α ∈ β,
        relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β)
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
      · exact relativeConstructibleHierarchy_subset_succ A ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (relativeConstructibleHierarchy_subset_succ A ho)
    · have hl : IsLimitOrdinal β.val := ⟨β.ordinal, hz, hs⟩
      exact fun x hx ↦ (mem_relativeConstructibleHierarchy_limit A hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem relativeConstructibleHierarchy_mono (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β := by
  letI := hα
  letI := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact relativeConstructibleHierarchy_subset_of_mem A hβ hm

theorem relativeConstructibleHierarchy_mem_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  exact mem_relativeDefinablePowerSet_self (relativeConstructibleHierarchy_isTransitive A hα)

theorem relativeConstructibleHierarchy_mem_of_mem (A : V) {α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    relativeConstructibleHierarchy A α ∈ relativeConstructibleHierarchy A β := by
  letI := hβ
  letI := hβ.of_mem hαβ
  exact relativeConstructibleHierarchy_mono A (IsOrdinal.succ (α := α)) hβ
    (IsOrdinal.succ_subset_of_mem hαβ) _ (relativeConstructibleHierarchy_mem_succ A inferInstance)

theorem relativeConstructibleHierarchy_ssubset_of_mem (A : V) {α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    relativeConstructibleHierarchy A α ⊊ relativeConstructibleHierarchy A β := by
  refine ⟨relativeConstructibleHierarchy_subset_of_mem A hβ hαβ, ?_⟩
  intro he
  have hm := relativeConstructibleHierarchy_mem_of_mem A hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

/-- Relative constructible stages never outrun the cumulative hierarchy. -/
theorem relativeConstructibleHierarchy_subset_cumulativeHierarchy (A : V) {α : V}
    (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α ⊆ cumulativeHierarchy α := by
  have hall : ∀ α : Ordinal V,
      relativeConstructibleHierarchy A α.val ⊆ cumulativeHierarchy α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy A α ⊆ cumulativeHierarchy α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, cumulativeHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hPrev := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      rw [he, relativeConstructibleHierarchy_succ A ho, cumulativeHierarchy_succ ho]
      intro x hx
      exact mem_power_iff.mpr
        (subset_trans (mem_relativeDefinablePowerSet.mp hx).2 hPrev)
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      intro x hx
      obtain ⟨β, hb, hxβ⟩ := (mem_relativeConstructibleHierarchy_limit A hl).mp hx
      exact (mem_cumulativeHierarchy_limit hl).mpr
        ⟨β, hb, ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) x hxβ⟩
  exact hall ⟨α, hα⟩

/-- With empty predicate `A = ∅`, `L_α[∅] = L_α`. -/
theorem relativeConstructibleHierarchy_empty {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy (∅ : V) α = constructibleHierarchy α := by
  have hall : ∀ α : Ordinal V,
      relativeConstructibleHierarchy (∅ : V) α.val = constructibleHierarchy α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy (∅ : V) α = constructibleHierarchy α)
      (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, constructibleHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      rw [he, relativeConstructibleHierarchy_succ ∅ hβ, constructibleHierarchy_succ hβ, hPrev]
      exact relativeDefinablePowerSet_empty (constructibleHierarchy_isTransitive hβ)
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      apply mem_ext
      intro x
      rw [mem_relativeConstructibleHierarchy_limit ∅ hl, mem_constructibleHierarchy_limit hl]
      constructor
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) ▸ hxβ⟩
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, (ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)).symm ▸ hxβ⟩
  exact hall ⟨α, hα⟩

private theorem ordinal_mem_relativeConstructibleHierarchy_imp (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hβα : β ∈ relativeConstructibleHierarchy A α) :
    β ∈ α := by
  have hRank := rank_mem_of_mem_cumulativeHierarchy hα
    (relativeConstructibleHierarchy_subset_cumulativeHierarchy A hα β hβα)
  rwa [rank_ordinal hβ] at hRank

private theorem ordinalPart_relativeConstructibleHierarchy_of_subset (A : V) {α : V}
    (hα : IsOrdinal α) (hSub : α ⊆ relativeConstructibleHierarchy A α) :
    ordinalPart (relativeConstructibleHierarchy A α) = α := by
  apply mem_ext
  intro β
  rw [mem_ordinalPart]
  exact ⟨fun h ↦ ordinal_mem_relativeConstructibleHierarchy_imp A hα h.2 h.1,
    fun h ↦ ⟨hSub β h, hα.of_mem h⟩⟩

theorem ordinal_subset_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    α ⊆ relativeConstructibleHierarchy A α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ relativeConstructibleHierarchy A α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ⊆ relativeConstructibleHierarchy A α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      have hPart := ordinalPart_relativeConstructibleHierarchy_of_subset A hβ hPrev
      have hTrans := relativeConstructibleHierarchy_isTransitive A hβ
      have hβDef : β ∈ definablePowerSet (relativeConstructibleHierarchy A β) := by
        simpa only [hPart] using hTrans.ordinalPart_mem_definablePowerSet
      have hβNext : β ∈ relativeDefinablePowerSet A (relativeConstructibleHierarchy A β) :=
        definablePowerSet_subset_relativeDefinablePowerSet hTrans β hβDef
      rw [he, relativeConstructibleHierarchy_succ A hβ]
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · exact hβNext
      · exact hTrans.subset_relativeDefinablePowerSet x (hPrev x hx)
    · have hLimit : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      intro x hx
      have hxOrd := α.ordinal.of_mem hx
      have hsx := hLimit.succ_mem hx
      exact (mem_relativeConstructibleHierarchy_limit A hLimit).mpr
        ⟨succ x, hsx, ih ⟨succ x, hxOrd.succ⟩ (Ordinal.lt_def.mpr hsx) x (mem_succ_self x)⟩
  exact hall ⟨α, hα⟩

theorem ordinalPart_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    ordinalPart (relativeConstructibleHierarchy A α) = α :=
  ordinalPart_relativeConstructibleHierarchy_of_subset A hα
    (ordinal_subset_relativeConstructibleHierarchy A hα)

theorem ordinal_mem_relativeConstructibleHierarchy_iff (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ relativeConstructibleHierarchy A α ↔ β ∈ α :=
  ⟨ordinal_mem_relativeConstructibleHierarchy_imp A hα hβ,
    fun h ↦ ordinal_subset_relativeConstructibleHierarchy A hα β h⟩

theorem ordinal_mem_relativeConstructibleHierarchy_succ (A : V) {α : V} (hα : IsOrdinal α) :
    α ∈ relativeConstructibleHierarchy A (succ α) :=
  (ordinal_mem_relativeConstructibleHierarchy_iff A hα.succ hα).mpr (mem_succ_self α)

theorem rank_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    rank (relativeConstructibleHierarchy A α) = α := by
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy hα
      (relativeConstructibleHierarchy_subset_cumulativeHierarchy A hα)
  · have hRank := rank_mono (ordinal_subset_relativeConstructibleHierarchy A hα)
    rwa [rank_ordinal hα] at hRank

/-- Every finite stage `L_n[A]` equals `V_n` for `n ∈ ω`. -/
theorem relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega (A : V) {n : V}
    (hn : n ∈ (ω : V)) : relativeConstructibleHierarchy A n = cumulativeHierarchy n := by
  have hP : ℒₛₑₜ-predicate[V]
      (fun n ↦ relativeConstructibleHierarchy A n = cumulativeHierarchy n) :=
    Language.DefinableRel.comp (P := Eq) (relativeConstructibleHierarchy.definable A)
      cumulativeHierarchy.definable
  apply naturalNumber_induction
    (P := fun n ↦ relativeConstructibleHierarchy A n = cumulativeHierarchy n) hP ?_ ?_ n hn
  · rw [relativeConstructibleHierarchy_zero, cumulativeHierarchy_zero]
  · intro i hi ih
    rw [relativeConstructibleHierarchy_succ A (IsOrdinal.nat hi), ih,
      (cumulativeHierarchy_isTransitive (IsOrdinal.nat hi)).relativeDefinablePowerSet_eq_power_of_finite
        (isFinite_cumulativeHierarchy_of_mem_omega hi),
      cumulativeHierarchy_succ (IsOrdinal.nat hi)]

/-- `L_ω[A] = V_ω`. -/
theorem relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy (A : V) :
    relativeConstructibleHierarchy A (ω : V) = cumulativeHierarchy (ω : V) := by
  apply mem_ext
  intro x
  rw [mem_relativeConstructibleHierarchy_limit A isLimitOrdinal_omega,
    mem_cumulativeHierarchy_limit isLimitOrdinal_omega]
  constructor
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, (relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hn) ▸ hx⟩
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, (relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hn).symm ▸ hx⟩

theorem relativeConstructibleHierarchy_isContinuousTransitiveChain (A : V) :
    IsContinuousTransitiveChain (relativeConstructibleHierarchy A) :=
  ⟨fun _ hα ↦ relativeConstructibleHierarchy_isTransitive A hα,
    fun _ _ hα hβ h ↦ relativeConstructibleHierarchy_mono A hα hβ h,
    fun _ hδ _ ↦ mem_relativeConstructibleHierarchy_limit A hδ⟩

/-- Membership in the class `L[A] = ⋃_{α ∈ Ord} L_α[A]`. -/
def IsRelativeConstructible (A x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ relativeConstructibleHierarchy A α

instance IsRelativeConstructible.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsRelativeConstructible A) :=
  ordinalChainUnion.definable (relativeConstructibleHierarchy A)
    (relativeConstructibleHierarchy.definable A)

def relativeConstructibleClass (A : V) : Set V := {x | IsRelativeConstructible A x}

/-- The induced membership structure on `L[A]`. -/
abbrev RelativeConstructible (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (A : V) := {x : V // IsRelativeConstructible A x}

instance relativeConstructibleSetStructure (A : V) :
    SetStructure (RelativeConstructible V A) :=
  submodel (relativeConstructibleClass A)

@[simp] theorem relativeConstructible_mem_iff {A : V} {x y : RelativeConstructible V A} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem isRelativeConstructible_of_mem_relativeConstructibleHierarchy {A α x : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α) :
    IsRelativeConstructible A x := ⟨α, hα, hx⟩

theorem relativeConstructibleClass_isTransitive (A : V) :
    IsTransitiveClass (IsRelativeConstructible A) :=
  (relativeConstructibleHierarchy_isContinuousTransitiveChain A).transitive_union

theorem IsRelativeConstructible.mem {A x y : V} (hx : IsRelativeConstructible A x) (hy : y ∈ x) :
    IsRelativeConstructible A y := relativeConstructibleClass_isTransitive A x hx y hy

theorem isRelativeConstructible_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsRelativeConstructible A α :=
  ⟨succ α, hα.succ, ordinal_mem_relativeConstructibleHierarchy_succ A hα⟩

@[simp] theorem isRelativeConstructible_empty (A : V) : IsRelativeConstructible A (∅ : V) :=
  isRelativeConstructible_of_isOrdinal A (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance relativeConstructibleNonempty (A : V) : Nonempty (RelativeConstructible V A) :=
  ⟨⟨∅, isRelativeConstructible_empty A⟩⟩

theorem isRelativeConstructible_omega (A : V) : IsRelativeConstructible A (ω : V) :=
  isRelativeConstructible_of_isOrdinal A inferInstance

theorem isRelativeConstructible_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    IsRelativeConstructible A (relativeConstructibleHierarchy A α) :=
  ⟨succ α, hα.succ, relativeConstructibleHierarchy_mem_succ A hα⟩

theorem exists_relativeConstructibleHierarchy_stage_of_subset (A : V) {X : V}
    (hX : ∀ x ∈ X, IsRelativeConstructible A x) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ relativeConstructibleHierarchy A α :=
  (relativeConstructibleHierarchy_isContinuousTransitiveChain A).exists_stage_of_subset_union
    (relativeConstructibleHierarchy.definable A) hX

theorem exists_relativeConstructibleHierarchy_stage_of_finite (A : V) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsRelativeConstructible A (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ relativeConstructibleHierarchy A α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α, hα, hHead⟩ := he 0
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β, hMax, ?_⟩
    intro i
    exact Fin.cases
      (relativeConstructibleHierarchy_mono A hα hMax (subset_union_left α β) _ hHead)
      (fun j ↦ relativeConstructibleHierarchy_mono A hβ hMax (subset_union_right α β) _ (hTail j)) i

theorem exists_relativeConstructibleHierarchy_stage_for_params (A : V) {n : ℕ} (X : V)
    (hX : IsRelativeConstructible A X) (e : Fin n → V) (he : ∀ i, IsRelativeConstructible A (e i)) :
    ∃ α : V, IsOrdinal α ∧ X ∈ relativeConstructibleHierarchy A α ∧
      ∀ i, e i ∈ relativeConstructibleHierarchy A α := by
  obtain ⟨α, hα, h⟩ := exists_relativeConstructibleHierarchy_stage_of_finite A (X :> e)
    (fun i ↦ Fin.cases hX he i)
  exact ⟨α, hα, h 0, fun i ↦ h i.succ⟩

theorem exists_relativeConstructibleHierarchy_reflecting_formula_family_limit (A : V)
    (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsRelativeConstructible A x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ relativeConstructibleHierarchy A δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (IsRelativeConstructible A)
        (relativeConstructibleHierarchy A δ) p.formula :=
  (relativeConstructibleHierarchy_isContinuousTransitiveChain A).exists_reflecting_formula_family_limit_of_subset_union
    (relativeConstructibleHierarchy.definable A) ps X hβ hX

theorem relativeConstructible_eval_iff (A : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → RelativeConstructible V A) :
    ((RelativeConstructible V A) ⊧/e φ) ↔
      evalInClass (IsRelativeConstructible A) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (relativeConstructibleClass A) φ e

theorem relativeConstructible_modelsSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    ((RelativeConstructible V A) ⊧ₘ σ) ↔ evalInClass (IsRelativeConstructible A) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using
    relativeConstructible_eval_iff A σ ![]

/-! ### Trace Normalization and Absorption (`A ∩ L[A]`) -/

/-- The trace `A ∩ L[A]` of the predicate set `A` inside `L[A]`. -/
noncomputable def relativeConstructibleTrace (A : V) : V :=
  sep A (IsRelativeConstructible A) (IsRelativeConstructible.definable A)

@[simp] theorem mem_relativeConstructibleTrace {A x : V} :
    x ∈ relativeConstructibleTrace A ↔ x ∈ A ∧ IsRelativeConstructible A x :=
  mem_sep_iff

theorem relativeConstructibleTrace_subset (A : V) : relativeConstructibleTrace A ⊆ A := sep_subset

/-- At every ordinal stage `α`, `A ∩ L_α[A] = (A ∩ L[A]) ∩ L_α[A]`. -/
theorem inter_relativeConstructibleHierarchy_eq_trace (A : V) {α : V} (hα : IsOrdinal α) :
    A ∩ relativeConstructibleHierarchy A α =
      relativeConstructibleTrace A ∩ relativeConstructibleHierarchy A α := by
  apply mem_ext
  intro x
  simp only [mem_inter_iff, mem_relativeConstructibleTrace]
  exact ⟨fun ⟨hxA, hxL⟩ ↦ ⟨⟨hxA, ⟨α, hα, hxL⟩⟩, hxL⟩, fun ⟨⟨hxA, _⟩, hxL⟩ ↦ ⟨hxA, hxL⟩⟩

/-- Every stage `L_α[A]` coincides with `L_α[A ∩ L[A]]`. At successor stages the two sets
have the same intersection with `L_β[A]`, so `Def_A(L_β[A]) = Def_{A ∩ L[A]}(L_β[A])`. -/
theorem relativeConstructibleHierarchy_trace_eq (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α =
      relativeConstructibleHierarchy (relativeConstructibleTrace A) α := by
  have hall : ∀ α : Ordinal V,
      relativeConstructibleHierarchy A α.val =
        relativeConstructibleHierarchy (relativeConstructibleTrace A) α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy A α =
        relativeConstructibleHierarchy (relativeConstructibleTrace A) α) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, relativeConstructibleHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      rw [he, relativeConstructibleHierarchy_succ A hβ,
        relativeConstructibleHierarchy_succ (relativeConstructibleTrace A) hβ, ← hPrev]
      exact relativeDefinablePowerSet_congr (inter_relativeConstructibleHierarchy_eq_trace A hβ)
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      apply mem_ext
      intro x
      rw [mem_relativeConstructibleHierarchy_limit A hl,
        mem_relativeConstructibleHierarchy_limit (relativeConstructibleTrace A) hl]
      constructor
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) ▸ hxβ⟩
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, (ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)).symm ▸ hxβ⟩
  exact hall ⟨α, hα⟩

/-- `L[A] = L[A ∩ L[A]]`. -/
theorem isRelativeConstructible_trace_iff (A x : V) :
    IsRelativeConstructible A x ↔ IsRelativeConstructible (relativeConstructibleTrace A) x := by
  constructor
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, hα, relativeConstructibleHierarchy_trace_eq A hα ▸ hx⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, hα, (relativeConstructibleHierarchy_trace_eq A hα).symm ▸ hx⟩

/-- There is a stage `α` where `A ∩ L[A] = A ∩ L_α[A]`. -/
theorem exists_stage_trace_eq (A : V) :
    ∃ α : V, IsOrdinal α ∧
      relativeConstructibleTrace A = A ∩ relativeConstructibleHierarchy A α := by
  obtain ⟨α, hα, hSub⟩ := exists_relativeConstructibleHierarchy_stage_of_subset A
    (X := relativeConstructibleTrace A) (fun _ hx ↦ (mem_relativeConstructibleTrace.mp hx).2)
  refine ⟨α, hα, ?_⟩
  apply mem_ext
  intro x
  simp only [mem_relativeConstructibleTrace, mem_inter_iff]
  exact ⟨fun hx ↦ ⟨hx.1, hSub x (mem_relativeConstructibleTrace.mpr hx)⟩,
    fun ⟨hxA, hxL⟩ ↦ ⟨hxA, ⟨α, hα, hxL⟩⟩⟩

/-- The trace `A ∩ L[A]` belongs to the successor of a stage capturing it, hence belongs
to `L[A]` (and equally to `L[A ∩ L[A]]`). -/
theorem exists_stage_trace_mem (A : V) :
    ∃ α : V, IsOrdinal α ∧
      relativeConstructibleTrace A ∈ relativeConstructibleHierarchy A (succ α) := by
  obtain ⟨α, hα, hEq⟩ := exists_stage_trace_eq A
  refine ⟨α, hα, ?_⟩
  rw [relativeConstructibleHierarchy_succ A hα, hEq]
  exact inter_mem_relativeDefinablePowerSet (relativeConstructibleHierarchy_isTransitive A hα)

theorem isRelativeConstructible_trace (A : V) :
    IsRelativeConstructible A (relativeConstructibleTrace A) := by
  obtain ⟨α, hα, hMem⟩ := exists_stage_trace_mem A
  exact ⟨succ α, hα.succ, hMem⟩

theorem isRelativeConstructible_trace_self (A : V) :
    IsRelativeConstructible (relativeConstructibleTrace A) (relativeConstructibleTrace A) :=
  (isRelativeConstructible_trace_iff A _).mp (isRelativeConstructible_trace A)

/-! ### Stage-Closed Characterization of Limit Stages `L_δ[A]` -/

/-- Structural criterion for a transitive set `M` to be a limit stage `L_δ[A]`. -/
def IsRelativeConstructibleStageClosed (A M : V) : Prop :=
  (∀ α ∈ M, IsOrdinal α → relativeConstructibleHierarchy A α ∈ M) ∧
  (∀ x ∈ M, ∃ α ∈ M, IsOrdinal α ∧ x ∈ relativeConstructibleHierarchy A α)

theorem isRelativeConstructibleStageClosed_limit (A : V) {δ : V} (hδ : IsLimitOrdinal δ) :
    IsRelativeConstructibleStageClosed A (relativeConstructibleHierarchy A δ) := by
  constructor
  · intro β hβ hβOrd
    exact relativeConstructibleHierarchy_mem_of_mem A hδ.1
      ((ordinal_mem_relativeConstructibleHierarchy_iff A hδ.1 hβOrd).mp hβ)
  · intro x hx
    obtain ⟨β, hβδ, hxβ⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hx
    exact ⟨β, ordinal_subset_relativeConstructibleHierarchy A hδ.1 β hβδ,
      hδ.1.of_mem hβδ, hxβ⟩

theorem IsRelativeConstructibleStageClosed.height_zero_or_limit {A M : V}
    (h : IsRelativeConstructibleStageClosed A M) (hM : IsTransitive M) :
    ordinalPart M = (0 : V) ∨ IsLimitOrdinal (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  by_cases hz : ordinalPart M = (0 : V)
  · exact Or.inl hz
  · refine Or.inr ⟨hβ, hz, ?_⟩
    rintro ⟨γ, hSucc⟩
    have hγβ : γ ∈ ordinalPart M := hSucc.symm ▸ mem_succ_self γ
    obtain ⟨hγM, hγ⟩ := mem_ordinalPart.mp hγβ
    have hLγ := h.1 γ hγM hγ
    obtain ⟨δ, hδM, hδ, hLγδ⟩ := h.2 _ hLγ
    have hγδ : γ ∈ δ := by
      have hr := rank_lt_of_mem hLγδ
      rwa [rank_relativeConstructibleHierarchy A hγ,
        rank_relativeConstructibleHierarchy A hδ] at hr
    have hδβ := mem_ordinalPart.mpr ⟨hδM, hδ⟩
    rw [hSucc] at hδβ
    rcases mem_succ_iff.mp hδβ with rfl | hδγ
    · exact mem_irrefl _ hγδ
    · exact mem_irrefl γ (hγ.transitive δ hδγ γ hγδ)

theorem IsRelativeConstructibleStageClosed.eq_relativeConstructibleHierarchy {A M : V}
    (h : IsRelativeConstructibleStageClosed A M) (hM : IsTransitive M) :
    M = relativeConstructibleHierarchy A (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  apply mem_ext
  intro x
  constructor
  · intro hx
    obtain ⟨α, hαM, hα, hxα⟩ := h.2 x hx
    exact relativeConstructibleHierarchy_subset_of_mem A hβ
      (mem_ordinalPart.mpr ⟨hαM, hα⟩) x hxα
  · intro hx
    rcases h.height_zero_or_limit hM with hz | hLimit
    · rw [hz, relativeConstructibleHierarchy_zero] at hx
      exact False.elim (not_mem_empty hx)
    · obtain ⟨α, hαβ, hxα⟩ := (mem_relativeConstructibleHierarchy_limit A hLimit).mp hx
      obtain ⟨hαM, hα⟩ := mem_ordinalPart.mp hαβ
      exact hM.transitive _ (h.1 α hαM hα) x hxα

theorem IsRelativeConstructibleStageClosed.exists_limit_of_nonempty {A M : V}
    (h : IsRelativeConstructibleStageClosed A M) (hM : IsTransitive M) (hNonempty : M ≠ ∅) :
    ∃ δ : V, IsLimitOrdinal δ ∧ M = relativeConstructibleHierarchy A δ := by
  refine ⟨ordinalPart M, ?_, h.eq_relativeConstructibleHierarchy hM⟩
  rcases h.height_zero_or_limit hM with hz | hLimit
  · exfalso
    have hEq := h.eq_relativeConstructibleHierarchy hM
    rw [hz, relativeConstructibleHierarchy_zero] at hEq
    exact hNonempty hEq
  · exact hLimit

end LO.FirstOrder.SetTheory
