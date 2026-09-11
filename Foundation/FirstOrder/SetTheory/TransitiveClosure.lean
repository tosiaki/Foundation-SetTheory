module

public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Iterated union, restricted below to internal natural-number indices.
The zeroth stage is the original set, not its union. -/
noncomputable def unionIterate (X n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (IsOrdinal.SuccLimitRecursionStep X sUnion) n

instance unionIterate.definable : ℒₛₑₜ-function₂[V] unionIterate :=
  IsOrdinal.transfiniteRecursionValueFnVar_definable
    (Φ := fun X ↦ IsOrdinal.SuccLimitRecursionStep X sUnion)
    (IsOrdinal.succLimitRecursionStep_definable_varInit sUnion sUnion.definable)

instance unionIterate.definable_right (X : V) : ℒₛₑₜ-function₁[V] (unionIterate X) := by
  definability

@[simp] lemma unionIterate_zero (X : V) : unionIterate X 0 = X :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn X sUnion sUnion.definable

lemma unionIterate_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    unionIterate X (succ n) = ⋃ˢ unionIterate X n :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    X sUnion sUnion.definable (IsOrdinal.of_mem hn)

/-- Replacement collects the entire internal ω-sequence of iterated unions. -/
noncomputable def unionIterateStages (X : V) : V :=
  repl ω (fun n Y ↦ Y = unionIterate X n) (by definability)
    (fun n ↦ ⟨unionIterate X n, rfl, fun _ h ↦ h⟩)

@[simp] lemma mem_unionIterateStages {X Y : V} :
    Y ∈ unionIterateStages X ↔ ∃ n ∈ (ω : V), Y = unionIterate X n := mem_repl_iff

instance unionIterateStages.definable : ℒₛₑₜ-function₁[V] unionIterateStages := by
  have he : (fun Y X : V ↦ Y = unionIterateStages X) =
      (fun Y X : V ↦ ∀ z : V, z ∈ Y ↔ ∃ n ∈ (ω : V), z = unionIterate X n) := by
    funext Y X
    exact propext (by simp [mem_ext_iff])
  show ℒₛₑₜ-relation[V] (fun Y X : V ↦ Y = unionIterateStages X)
  rw [he]
  definability

/-- The smallest transitive superset of X, constructed as ⋃ {⋃ⁿ X | n ∈ ω}. -/
noncomputable def transitiveClosure (X : V) : V := ⋃ˢ unionIterateStages X

instance transitiveClosure.definable : ℒₛₑₜ-function₁[V] transitiveClosure := by
  unfold transitiveClosure
  definability

lemma mem_transitiveClosure {X x : V} :
    x ∈ transitiveClosure X ↔ ∃ n ∈ (ω : V), x ∈ unionIterate X n := by
  simp only [transitiveClosure, mem_sUnion_iff, mem_unionIterateStages]
  constructor
  · rintro ⟨Y, ⟨n, hn, rfl⟩, hx⟩
    exact ⟨n, hn, hx⟩
  · rintro ⟨n, hn, hx⟩
    exact ⟨_, ⟨n, hn, rfl⟩, hx⟩

lemma unionIterate_subset_transitiveClosure (X : V) {n : V} (hn : n ∈ (ω : V)) :
    unionIterate X n ⊆ transitiveClosure X :=
  fun _ hx ↦ mem_transitiveClosure.mpr ⟨n, hn, hx⟩

theorem subset_transitiveClosure (X : V) : X ⊆ transitiveClosure X := by
  simpa using unionIterate_subset_transitiveClosure X zero_mem_ω

instance transitiveClosure.isTransitive (X : V) : IsTransitive (transitiveClosure X) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  apply mem_transitiveClosure.mpr
  refine ⟨succ n, ω_succ_closed hn, ?_⟩
  rw [unionIterate_succ X hn]
  exact mem_sUnion_iff.mpr ⟨x, hxn, hy⟩

lemma unionIterate_subset_of_isTransitive {X T : V} (hT : IsTransitive T) (hXT : X ⊆ T) :
    ∀ n ∈ (ω : V), unionIterate X n ⊆ T := by
  apply naturalNumber_induction (P := fun n ↦ unionIterate X n ⊆ T) (by definability)
  · simpa using hXT
  · intro n hn ih x hx
    rw [unionIterate_succ X hn] at hx
    obtain ⟨y, hy, hx⟩ := mem_sUnion_iff.mp hx
    exact hT.transitive y (ih y hy) x hx

theorem transitiveClosure_minimal {X T : V} (hT : IsTransitive T) (hXT : X ⊆ T) :
    transitiveClosure X ⊆ T := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  exact unionIterate_subset_of_isTransitive hT hXT n hn x hxn

theorem transitiveClosure_subset_iff {X T : V} (hT : IsTransitive T) :
    transitiveClosure X ⊆ T ↔ X ⊆ T :=
  ⟨fun h ↦ subset_trans (subset_transitiveClosure X) h, transitiveClosure_minimal hT⟩

theorem transitiveClosure_mono {X Y : V} (hXY : X ⊆ Y) :
    transitiveClosure X ⊆ transitiveClosure Y :=
  transitiveClosure_minimal inferInstance (subset_trans hXY (subset_transitiveClosure Y))

theorem transitiveClosure_eq_self {X : V} (hX : IsTransitive X) : transitiveClosure X = X :=
  subset_antisymm (transitiveClosure_minimal hX (subset_refl X)) (subset_transitiveClosure X)

@[simp] theorem transitiveClosure_idempotent (X : V) :
    transitiveClosure (transitiveClosure X) = transitiveClosure X :=
  transitiveClosure_eq_self inferInstance

@[simp] theorem transitiveClosure_empty : transitiveClosure (∅ : V) = ∅ :=
  transitiveClosure_eq_self inferInstance

end LO.FirstOrder.SetTheory
