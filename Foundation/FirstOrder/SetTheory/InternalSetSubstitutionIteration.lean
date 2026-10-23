module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionLift
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Successor/limit recursion remains jointly definable when both its seed
and its successor operation depend on the same native parameter. -/
theorem IsOrdinal.succLimitRecursionStep_parameter_definable
    (initial : V → V) (step : V → V → V)
    (hInitial : ℒₛₑₜ-function₁[V] initial) (hStep : ℒₛₑₜ-function₂[V] step) :
    ℒₛₑₜ-function₂[V]
      (fun q r ↦ IsOrdinal.SuccLimitRecursionStep (initial q) (step q) r) := by
  letI := hInitial
  letI := hStep
  have hd : ℒₛₑₜ-relation₃[V] (fun y q r ↦
      (domain r = ∅ ∧ y = initial q) ∨
      (∃ β, domain r = succ β ∧ y = step q (r ‘ β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = ⋃ˢ range r)) := by
    definability
  apply hd.of_iff
  intro v
  exact IsOrdinal.succLimitRecursionStep_eq_iff (initial (v 1)) (step (v 1)) (v 2) (v 0)

/-- One binder lift of the native context/bound-map/free-map state. -/
noncomputable def internalSetSubstStateStep (Y s : V) : V :=
  ⟨succ (kpair.π₁ s),
    ⟨internalSetBoundLift Y (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s)),
      internalSetShiftMap Y (kpair.π₁ s) (kpair.π₂ (kpair.π₂ s))⟩ₖ⟩ₖ

instance internalSetSubstStateStep.definable : ℒₛₑₜ-function₂[V] internalSetSubstStateStep := by
  unfold internalSetSubstStateStep
  definability

/-- The packed parameter is `⟨Y, ⟨m, ⟨b, f⟩⟩⟩`. Only native successor
stages are used by substitution; the standard ordinal-recursion operation
also supplies its totalized behavior at all other arguments. -/
noncomputable def internalSetSubstIterationStep (q r : V) : V :=
  IsOrdinal.SuccLimitRecursionStep (kpair.π₂ q) (internalSetSubstStateStep (kpair.π₁ q)) r

instance internalSetSubstIterationStep.definable :
    ℒₛₑₜ-function₂[V] internalSetSubstIterationStep :=
  IsOrdinal.succLimitRecursionStep_parameter_definable kpair.π₂
    (fun q s ↦ internalSetSubstStateStep (kpair.π₁ q) s) (by definability) (by definability)

/-- Substitution data after an internally finite number of binder lifts.
This is internal ordinal recursion, not an external natural-number loop. -/
noncomputable def internalSetSubstState (Y m b f k : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnVar internalSetSubstIterationStep
    ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ k

instance internalSetSubstState.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstState (V := V)) := by
  letI hRec : ℒₛₑₜ-function₂[V]
      (IsOrdinal.transfiniteRecursionValueFnVar internalSetSubstIterationStep) :=
    IsOrdinal.transfiniteRecursionValueFnVar_definable
      (internalSetSubstIterationStep (V := V)) internalSetSubstIterationStep.definable
  unfold internalSetSubstState
  exact Language.DefinableFunction₂.comp
    (F := IsOrdinal.transfiniteRecursionValueFnVar internalSetSubstIterationStep)
    (by definability) (Language.DefinableFunction.projection 4)

noncomputable def internalSetSubstContextAt (Y m b f k : V) : V :=
  kpair.π₁ (internalSetSubstState Y m b f k)

noncomputable def internalSetSubstBoundAt (Y m b f k : V) : V :=
  kpair.π₁ (kpair.π₂ (internalSetSubstState Y m b f k))

noncomputable def internalSetSubstFreeAt (Y m b f k : V) : V :=
  kpair.π₂ (kpair.π₂ (internalSetSubstState Y m b f k))

instance internalSetSubstContextAt.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstContextAt (V := V)) := by
  unfold internalSetSubstContextAt
  exact Language.DefinableFunction₁.comp (F := kpair.π₁) internalSetSubstState.definable

instance internalSetSubstBoundAt.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstBoundAt (V := V)) := by
  unfold internalSetSubstBoundAt
  exact Language.DefinableFunction₁.comp (F := kpair.π₁)
    (Language.DefinableFunction₁.comp (F := kpair.π₂) internalSetSubstState.definable)

instance internalSetSubstFreeAt.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstFreeAt (V := V)) := by
  unfold internalSetSubstFreeAt
  exact Language.DefinableFunction₁.comp (F := kpair.π₂)
    (Language.DefinableFunction₁.comp (F := kpair.π₂) internalSetSubstState.definable)

variable [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem internalSetSubstState_zero (Y m b f : V) :
    internalSetSubstState Y m b f 0 = ⟨m, ⟨b, f⟩ₖ⟩ₖ := by
  unfold internalSetSubstState IsOrdinal.transfiniteRecursionValueFnVar
    internalSetSubstIterationStep
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
    IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
      (⟨m, ⟨b, f⟩ₖ⟩ₖ : V) (internalSetSubstStateStep Y) (by definability)

theorem internalSetSubstState_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstState Y m b f (succ k) =
      internalSetSubstStateStep Y (internalSetSubstState Y m b f k) := by
  unfold internalSetSubstState IsOrdinal.transfiniteRecursionValueFnVar
    internalSetSubstIterationStep
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
      (⟨m, ⟨b, f⟩ₖ⟩ₖ : V) (internalSetSubstStateStep Y) (by definability) (IsOrdinal.nat hk)

@[simp] theorem internalSetSubstContextAt_zero (Y m b f : V) :
    internalSetSubstContextAt Y m b f 0 = m := by
  simp only [internalSetSubstContextAt, internalSetSubstState_zero, kpair.π₁_kpair]

@[simp] theorem internalSetSubstBoundAt_zero (Y m b f : V) :
    internalSetSubstBoundAt Y m b f 0 = b := by
  simp only [internalSetSubstBoundAt, internalSetSubstState_zero,
    kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem internalSetSubstFreeAt_zero (Y m b f : V) :
    internalSetSubstFreeAt Y m b f 0 = f := by
  simp only [internalSetSubstFreeAt, internalSetSubstState_zero, kpair.π₂_kpair]

theorem internalSetSubstContextAt_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstContextAt Y m b f (succ k) =
      succ (internalSetSubstContextAt Y m b f k) := by
  simp only [internalSetSubstContextAt, internalSetSubstState_succ Y m b f hk,
    internalSetSubstStateStep, kpair.π₁_kpair]

theorem internalSetSubstBoundAt_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstBoundAt Y m b f (succ k) =
      internalSetBoundLift Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstBoundAt Y m b f k) := by
  simp only [internalSetSubstBoundAt, internalSetSubstContextAt,
    internalSetSubstState_succ Y m b f hk, internalSetSubstStateStep,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetSubstFreeAt_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstFreeAt Y m b f (succ k) =
      internalSetShiftMap Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstFreeAt Y m b f k) := by
  simp only [internalSetSubstFreeAt, internalSetSubstContextAt,
    internalSetSubstState_succ Y m b f hk, internalSetSubstStateStep,
    kpair.π₂_kpair]

theorem internalSetSubstContextAt_mem_omega {Y m b f k : V}
    (hm : m ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstContextAt Y m b f k ∈ (ω : V) := by
  have hContext : ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
    Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
      (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
      (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
      (Language.DefinableFunction.projection 0)
  letI hMem : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  have hPredicate : ℒₛₑₜ-predicate[V]
      (fun k ↦ internalSetSubstContextAt Y m b f k ∈ (ω : V)) :=
    Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
      hContext (Language.DefinableFunction.const (ω : V))
  apply naturalNumber_induction
    (P := fun k ↦ internalSetSubstContextAt Y m b f k ∈ (ω : V)) hPredicate ?_ ?_ k hk
  · simpa only [internalSetSubstContextAt_zero] using hm
  · intro i hi ih
    rw [internalSetSubstContextAt_succ Y m b f hi]
    exact ω_succ_closed ih

end LO.FirstOrder.SetTheory
