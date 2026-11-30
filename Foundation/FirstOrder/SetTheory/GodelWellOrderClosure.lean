module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderStepSemantics
public import Foundation.FirstOrder.SetTheory.LevyDefinablePowerSet

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneously enlarge the carrier and append the newly generated
points in their least-code order. No well-order guard enters this raw map. -/
noncomputable def godelOrderingStateStep (p : V) : V :=
  ⟨godelClosureStep (kpair.π₁ p),godelOrderingStep (kpair.π₂ p) (kpair.π₁ p)⟩ₖ

instance godelOrderingStateStep.definable : ℒₛₑₜ-function₁[V] godelOrderingStateStep := by
  unfold godelOrderingStateStep
  definability

/-- The entire native-omega history of ordered closure rounds. -/
noncomputable def godelOrderingStates (R S : V) : V :=
  omegaClassIteration godelOrderingStateStep godelOrderingStateStep.definable ⟨S,R⟩ₖ

instance godelOrderingStates.definable : ℒₛₑₜ-function₂[V] godelOrderingStates := by
  letI := omegaClassIteration.definable (godelOrderingStateStep : V → V)
    godelOrderingStateStep.definable
  unfold godelOrderingStates
  definability

theorem godelOrderingStates_spec (R S : V) :
    IsOmegaClassIteration godelOrderingStateStep ⟨S,R⟩ₖ (godelOrderingStates R S) :=
  omegaClassIteration_spec _ _ _

noncomputable def godelOrderingState (R S n : V) : V := (godelOrderingStates R S) ‘ n

instance godelOrderingState.definable : ℒₛₑₜ-function₃[V] godelOrderingState := by
  unfold godelOrderingState
  definability

@[simp] theorem godelOrderingState_zero (R S : V) : godelOrderingState R S 0 = ⟨S,R⟩ₖ :=
  (godelOrderingStates_spec R S).2.2.1

theorem godelOrderingState_succ (R S : V) {n : V} (hn : n ∈ (ω : V)) :
    godelOrderingState R S (succ n) =
      godelOrderingStateStep (godelOrderingState R S n) :=
  (godelOrderingStates_spec R S).2.2.2 n hn

/-- Native induction identifies every carrier, including internal finite
indices not represented by an external Lean natural number. -/
theorem godelOrderingState_carrier (R S : V) {n : V} (hn : n ∈ (ω : V)) :
    kpair.π₁ (godelOrderingState R S n) = godelClosureStage S n := by
  apply naturalNumber_induction (P := fun n ↦
    kpair.π₁ (godelOrderingState R S n) = godelClosureStage S n) (by definability)
    (by simp) ?_ n hn
  intro m hm ih
  simp only [godelOrderingState_succ R S hm,godelOrderingStateStep,kpair.π₁_kpair,
    godelClosureStage_succ S hm,ih]

theorem godelOrderingState_eq_pair (R S : V) {n : V} (hn : n ∈ (ω : V)) :
    godelOrderingState R S n =
      ⟨godelClosureStage S n,kpair.π₂ (godelOrderingState R S n)⟩ₖ := by
  apply naturalNumber_induction (P := fun n ↦ godelOrderingState R S n =
    ⟨godelClosureStage S n,kpair.π₂ (godelOrderingState R S n)⟩ₖ) (by definability)
    (by simp) ?_ n hn
  intro m hm _ih
  simp only [godelOrderingState_succ R S hm,godelOrderingStateStep,kpair.π₂_kpair,
    godelClosureStage_succ S hm,godelOrderingState_carrier R S hm]

theorem godelOrderingState_isWellOrderOn {R S n : V} (hR : IsWellOrderOn R S)
    (hn : n ∈ (ω : V)) :
    IsWellOrderOn (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
  apply naturalNumber_induction (P := fun n ↦
    IsWellOrderOn (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
    (by definability) (by simpa using hR) ?_ n hn
  intro m hm ih
  simpa only [godelOrderingState_succ R S hm,godelOrderingStateStep,kpair.π₂_kpair,
    godelClosureStage_succ S hm,godelOrderingState_carrier R S hm] using
    godelOrderingStep_isWellOrderOn ih

theorem godelOrderingState_endExtension_succ {R S n : V} (hR : IsWellOrderOn R S)
    (hn : n ∈ (ω : V)) :
    IsOrderEndExtension (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n)
      (kpair.π₂ (godelOrderingState R S (succ n))) (godelClosureStage S (succ n)) := by
  simpa only [godelOrderingState_succ R S hn,godelOrderingStateStep,kpair.π₂_kpair,
    godelClosureStage_succ S hn,godelOrderingState_carrier R S hn] using
    godelOrderingStep_endExtension (godelOrderingState_isWellOrderOn hR hn).1.subset_prod

theorem godelOrderingState_endExtension {R S m n : V} (hR : IsWellOrderOn R S)
    (hn : n ∈ (ω : V)) (hmn : m ∈ n) :
    IsOrderEndExtension (kpair.π₂ (godelOrderingState R S m)) (godelClosureStage S m)
      (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
  have hAll : ∀ n ∈ (ω : V), ∀ m ∈ n,
      IsOrderEndExtension (kpair.π₂ (godelOrderingState R S m)) (godelClosureStage S m)
        (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
    apply naturalNumber_induction (P := fun n ↦ ∀ m ∈ n,
      IsOrderEndExtension (kpair.π₂ (godelOrderingState R S m)) (godelClosureStage S m)
        (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n)) (by definability)
    · intro m hm
      exact (not_mem_empty hm).elim
    · intro n hn ih m hm
      rcases mem_succ_iff.mp hm with rfl | hm
      · exact godelOrderingState_endExtension_succ hR hn
      · exact (ih m hm).trans (godelOrderingState_endExtension_succ hR hn)
  exact hAll n hn m hmn

noncomputable def godelOrderingHullFamily (R S : V) : V := range (godelOrderingStates R S)

instance godelOrderingHullFamily.definable : ℒₛₑₜ-function₂[V] godelOrderingHullFamily := by
  unfold godelOrderingHullFamily
  definability

theorem mem_godelOrderingHullFamily {R S p : V} :
    p ∈ godelOrderingHullFamily R S ↔
      ∃ n ∈ (ω : V), p = godelOrderingState R S n := by
  have hSpec := godelOrderingStates_spec R S
  letI := hSpec.1
  have hf : godelOrderingStates R S ∈ range (godelOrderingStates R S) ^ (ω : V) := by
    rw [← hSpec.2.1]
    exact IsFunction.mem_function _
  constructor
  · intro hp
    obtain ⟨n,hnp⟩ := mem_range_iff.mp hp
    exact ⟨n,hSpec.2.1 ▸ mem_domain_of_kpair_mem hnp,(value_eq_of_kpair_mem hf hnp).symm⟩
  · rintro ⟨n,hn,rfl⟩
    exact value_mem_range hf hn

theorem kpair_mem_godelOrderingHullFamily {R S X T : V} :
    ⟨X,T⟩ₖ ∈ godelOrderingHullFamily R S ↔
      ∃ n ∈ (ω : V), X = godelClosureStage S n ∧
        T = kpair.π₂ (godelOrderingState R S n) := by
  rw [mem_godelOrderingHullFamily]
  constructor
  · rintro ⟨n,hn,h⟩
    have he := kpair_inj (h.trans (godelOrderingState_eq_pair R S hn))
    exact ⟨n,hn,he⟩
  · rintro ⟨n,hn,rfl,rfl⟩
    exact ⟨n,hn,(godelOrderingState_eq_pair R S hn).symm⟩

theorem godelOrderingHullFamily_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S)
    {X T : V} (hXT : ⟨X,T⟩ₖ ∈ godelOrderingHullFamily R S) : IsWellOrderOn T X := by
  obtain ⟨n,hn,rfl,rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
  exact godelOrderingState_isWellOrderOn hR hn

theorem godelOrderingHullFamily_directed {R S : V} (hR : IsWellOrderOn R S)
    {X T : V} (hXT : ⟨X,T⟩ₖ ∈ godelOrderingHullFamily R S)
    {Y U : V} (hYU : ⟨Y,U⟩ₖ ∈ godelOrderingHullFamily R S) :
    ∃ Z W : V, ⟨Z,W⟩ₖ ∈ godelOrderingHullFamily R S ∧
      IsOrderEndExtension T X W Z ∧ IsOrderEndExtension U Y W Z := by
  obtain ⟨m,hm,rfl,rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
  obtain ⟨n,hn,rfl,rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hYU
  letI := IsOrdinal.nat hm
  letI := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := m) (β := n) with hmn | rfl | hnm
  · exact ⟨_,_,kpair_mem_godelOrderingHullFamily.mpr ⟨n,hn,rfl,rfl⟩,
      godelOrderingState_endExtension hR hn hmn,IsOrderEndExtension.refl _ _⟩
  · exact ⟨_,_,kpair_mem_godelOrderingHullFamily.mpr ⟨m,hm,rfl,rfl⟩,
      IsOrderEndExtension.refl _ _,IsOrderEndExtension.refl _ _⟩
  · exact ⟨_,_,kpair_mem_godelOrderingHullFamily.mpr ⟨m,hm,rfl,rfl⟩,
      IsOrderEndExtension.refl _ _,godelOrderingState_endExtension hR hm hnm⟩

theorem godelOrderingHullFamily_carrier (R S : V) :
    wellOrderFamilyCarrier (godelOrderingHullFamily R S) = godelClosure S := by
  apply mem_ext
  intro z
  rw [mem_wellOrderFamilyCarrier,mem_godelClosure]
  constructor
  · rintro ⟨X,T,hXT,hz⟩
    obtain ⟨n,hn,rfl,_hT⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
    exact ⟨n,hn,hz⟩
  · rintro ⟨n,hn,hz⟩
    exact ⟨_,_,kpair_mem_godelOrderingHullFamily.mpr ⟨n,hn,rfl,rfl⟩,hz⟩

/-- The canonical ordered whole-omega hull, defined on all raw seeds. -/
noncomputable def godelOrderingHullOrder (R S : V) : V :=
  wellOrderFamilyRelation (godelOrderingHullFamily R S)

instance godelOrderingHullOrder.definable : ℒₛₑₜ-function₂[V] godelOrderingHullOrder := by
  unfold godelOrderingHullOrder
  definability

theorem godelOrderingHullOrder_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S) :
    IsWellOrderOn (godelOrderingHullOrder R S) (godelClosure S) := by
  rw [← godelOrderingHullFamily_carrier R S]
  exact wellOrderFamily_isWellOrderOn
    (fun _ _ h ↦ godelOrderingHullFamily_isWellOrderOn hR h)
    (fun _ _ h _ _ k ↦ godelOrderingHullFamily_directed hR h k)

theorem godelOrderingHullOrder_endExtension {R S : V} (hR : IsWellOrderOn R S) :
    IsOrderEndExtension R S (godelOrderingHullOrder R S) (godelClosure S) := by
  have hSeed : ⟨S,R⟩ₖ ∈ godelOrderingHullFamily R S := by
    apply mem_godelOrderingHullFamily.mpr
    exact ⟨0,zero_mem_ω,(godelOrderingState_zero R S).symm⟩
  have h := wellOrderFamily_endExtension
    (fun _ _ h ↦ godelOrderingHullFamily_isWellOrderOn hR h)
    (fun _ _ h _ _ k ↦ godelOrderingHullFamily_directed hR h k) hSeed
  rwa [godelOrderingHullFamily_carrier R S] at h

/-- Restrict the ordered primitive hull to the typed definable power
set. The definition has no well-order validity test on the old relation. -/
noncomputable def godelDefinablePowerSetOrder (R A : V) : V :=
  godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A}) ∩
    (transitiveDefinablePowerSet A ×ˢ transitiveDefinablePowerSet A)

instance godelDefinablePowerSetOrder.definable :
    ℒₛₑₜ-function₂[V] godelDefinablePowerSetOrder := by
  unfold godelDefinablePowerSetOrder
  definability

theorem godelDefinablePowerSetOrder_isWellOrderOn {R A : V}
    (hA : IsTransitive A) (hR : IsWellOrderOn R A) :
    IsWellOrderOn (godelDefinablePowerSetOrder R A) (transitiveDefinablePowerSet A) := by
  unfold godelDefinablePowerSetOrder
  rw [transitiveDefinablePowerSet_of_transitive hA]
  exact (godelOrderingHullOrder_isWellOrderOn
    (godelOrderingSeedOrder_isWellOrderOn hR)).restrictTo (definablePowerSet_subset_godelClosure A)

/-- The old order is still an initial segment after restricting the
ordered primitive hull to Def(A). Transitivity supplies A ⊆ Def(A). -/
theorem godelDefinablePowerSetOrder_endExtension {R A : V}
    (hA : IsTransitive A) (hR : IsWellOrderOn R A) :
    IsOrderEndExtension R A (godelDefinablePowerSetOrder R A)
      (transitiveDefinablePowerSet A) := by
  have hSeed := godelOrderingSeedOrder_isWellOrderOn hR
  have hEnd := (godelOrderingSeedOrder_endExtension hR.1.subset_prod).trans
    (godelOrderingHullOrder_endExtension hSeed)
  unfold godelDefinablePowerSetOrder
  rw [transitiveDefinablePowerSet_of_transitive hA]
  exact hEnd.restrict_target hR.1.subset_prod hA.subset_definablePowerSet
    (definablePowerSet_subset_godelClosure A)

end LO.FirstOrder.SetTheory
