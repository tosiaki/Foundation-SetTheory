module

public import Foundation.FirstOrder.SetTheory.GeneralSuccLimitRecursion
public import Foundation.FirstOrder.SetTheory.GodelWellOrderClosure
public import Foundation.FirstOrder.SetTheory.ConstructibleChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Successor state: the native definable power set and its canonical
least-depth Gödel order. The raw definition has no well-order guard. -/
noncomputable def constructibleOrderingSuccessor (p : V) : V :=
  ⟨transitiveDefinablePowerSet (kpair.π₁ p),
    godelDefinablePowerSetOrder (kpair.π₂ p) (kpair.π₁ p)⟩ₖ

instance constructibleOrderingSuccessor.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingSuccessor := by
  unfold constructibleOrderingSuccessor
  definability

/-- At limits, take the componentwise unions of the preceding states. -/
noncomputable def constructibleOrderingLimit (F : V) : V :=
  ⟨wellOrderFamilyCarrier F,wellOrderFamilyRelation F⟩ₖ

instance constructibleOrderingLimit.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingLimit := by
  unfold constructibleOrderingLimit
  definability

noncomputable def constructibleOrderingStep (r : V) : V :=
  generalSuccLimitStep ⟨∅,∅⟩ₖ constructibleOrderingSuccessor constructibleOrderingLimit r

instance constructibleOrderingStep.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingStep :=
  generalSuccLimitStep.definable _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable

/-- Native ordinal recursion simultaneously constructs the carrier and
its order. Off-ordinal default values have no intended interpretation. -/
noncomputable def constructibleOrderingState (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn constructibleOrderingStep α

instance constructibleOrderingState.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingState :=
  IsOrdinal.transfiniteRecursionValueFn_definable _ constructibleOrderingStep.definable

noncomputable def constructibleWellOrder (α : V) : V :=
  kpair.π₂ (constructibleOrderingState α)

instance constructibleWellOrder.definable :
    ℒₛₑₜ-function₁[V] constructibleWellOrder := by
  unfold constructibleWellOrder
  definability

noncomputable def constructibleOrderingHistory (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnReplacementGraph
    constructibleOrderingStep constructibleOrderingStep.definable α

instance constructibleOrderingHistory.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingHistory := by
  unfold constructibleOrderingHistory
  exact IsOrdinal.transfiniteRecursionValueFnReplacementGraph_definable _ _

@[simp] theorem constructibleOrderingState_zero :
    constructibleOrderingState (0 : V) = ⟨∅,∅⟩ₖ :=
  generalSuccLimitValue_zero _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable

theorem constructibleOrderingState_succ {α : V} (hα : IsOrdinal α) :
    constructibleOrderingState (succ α) =
      constructibleOrderingSuccessor (constructibleOrderingState α) :=
  generalSuccLimitValue_succ _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable hα

theorem constructibleOrderingState_limit {α : V} (hα : IsLimitOrdinal α) :
    constructibleOrderingState α =
      constructibleOrderingLimit (range (constructibleOrderingHistory α)) :=
  generalSuccLimitValue_limit _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable hα

theorem mem_range_constructibleOrderingHistory {α p : V} :
    p ∈ range (constructibleOrderingHistory α) ↔
      ∃ β ∈ α, p = constructibleOrderingState β := by
  unfold constructibleOrderingHistory constructibleOrderingState
  exact mem_range_transfiniteRecursionValueFnReplacementGraph
    (constructibleOrderingStep : V → V) constructibleOrderingStep.definable α p

/-- The first coordinate is the existing native L hierarchy; no second
hierarchy of externally standard formula codes is introduced. -/
theorem constructibleOrderingState_eq_pair {α : V} (hα : IsOrdinal α) :
    constructibleOrderingState α = ⟨constructibleHierarchy α,constructibleWellOrder α⟩ₖ := by
  have hAll : ∀ α : Ordinal V, constructibleOrderingState α.val =
      ⟨constructibleHierarchy α.val,constructibleWellOrder α.val⟩ₖ := by
    apply transfinite_induction (P := fun α ↦ constructibleOrderingState α =
      ⟨constructibleHierarchy α,constructibleWellOrder α⟩ₖ) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · simp [hz,constructibleWellOrder]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β,he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hp := ih ⟨β,ho⟩ (Ordinal.lt_def.mpr hb)
      have hv : constructibleOrderingState (succ β) =
          ⟨constructibleHierarchy (succ β),
            godelDefinablePowerSetOrder (constructibleWellOrder β) (constructibleHierarchy β)⟩ₖ := by
        rw [constructibleOrderingState_succ ho,hp]
        simp only [constructibleOrderingSuccessor,kpair.π₁_kpair,kpair.π₂_kpair,
          constructibleHierarchy_succ ho,
          transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive ho)]
      rw [he,hv]
      simp only [constructibleWellOrder,hv,kpair.π₂_kpair]
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal,hz,hs⟩
      have hc : wellOrderFamilyCarrier (range (constructibleOrderingHistory α.val)) =
          constructibleHierarchy α.val := by
        apply mem_ext
        intro x
        rw [mem_wellOrderFamilyCarrier,mem_constructibleHierarchy_limit hl]
        constructor
        · rintro ⟨X,R,hXR,hx⟩
          obtain ⟨β,hb,he⟩ := mem_range_constructibleOrderingHistory.mp hXR
          have hp := ih ⟨β,α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          have heX := (kpair_inj (he.trans hp)).1
          exact ⟨β,hb,heX ▸ hx⟩
        · rintro ⟨β,hb,hx⟩
          have hp := ih ⟨β,α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          exact ⟨_,_,mem_range_constructibleOrderingHistory.mpr ⟨β,hb,hp.symm⟩,hx⟩
      rw [constructibleOrderingState_limit hl]
      simp only [constructibleOrderingLimit,constructibleWellOrder,
        constructibleOrderingState_limit hl,kpair.π₂_kpair,hc]
  exact hAll ⟨α,hα⟩

theorem constructibleWellOrder_zero : constructibleWellOrder (0 : V) = ∅ := by
  simp [constructibleWellOrder]

theorem constructibleWellOrder_succ {α : V} (hα : IsOrdinal α) :
    constructibleWellOrder (succ α) =
      godelDefinablePowerSetOrder (constructibleWellOrder α) (constructibleHierarchy α) := by
  unfold constructibleWellOrder
  rw [constructibleOrderingState_succ hα,constructibleOrderingState_eq_pair hα]
  simp only [constructibleOrderingSuccessor,kpair.π₁_kpair,kpair.π₂_kpair]

theorem constructibleWellOrder_limit {α : V} (hα : IsLimitOrdinal α) :
    constructibleWellOrder α =
      wellOrderFamilyRelation (range (constructibleOrderingHistory α)) := by
  unfold constructibleWellOrder
  rw [constructibleOrderingState_limit hα]
  simp only [constructibleOrderingLimit,kpair.π₂_kpair]

theorem kpair_mem_range_constructibleOrderingHistory {α X R : V} (hα : IsOrdinal α) :
    ⟨X,R⟩ₖ ∈ range (constructibleOrderingHistory α) ↔
      ∃ β ∈ α, X = constructibleHierarchy β ∧ R = constructibleWellOrder β := by
  rw [mem_range_constructibleOrderingHistory]
  constructor
  · rintro ⟨β,hb,he⟩
    exact ⟨β,hb,kpair_inj (he.trans (constructibleOrderingState_eq_pair (hα.of_mem hb)))⟩
  · rintro ⟨β,hb,rfl,rfl⟩
    exact ⟨β,hb,(constructibleOrderingState_eq_pair (hα.of_mem hb)).symm⟩

theorem constructibleOrderingHistory_limit_carrier {α : V} (hα : IsLimitOrdinal α) :
    wellOrderFamilyCarrier (range (constructibleOrderingHistory α)) =
      constructibleHierarchy α := by
  have hp := constructibleOrderingState_eq_pair hα.1
  rw [constructibleOrderingState_limit hα] at hp
  exact (kpair_inj hp).1

/-- Simultaneous induction proves well-ordering and coherence. At a
limit, the preceding orders form a directed family of initial segments. -/
theorem constructibleWellOrder_spec {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (constructibleWellOrder α) (constructibleHierarchy α) ∧
      ∀ β ∈ α, IsOrderEndExtension (constructibleWellOrder β) (constructibleHierarchy β)
        (constructibleWellOrder α) (constructibleHierarchy α) := by
  have hAll : ∀ α : Ordinal V,
      IsWellOrderOn (constructibleWellOrder α.val) (constructibleHierarchy α.val) ∧
        ∀ β ∈ α.val, IsOrderEndExtension (constructibleWellOrder β) (constructibleHierarchy β)
          (constructibleWellOrder α.val) (constructibleHierarchy α.val) := by
    apply transfinite_induction (P := fun α ↦
      IsWellOrderOn (constructibleWellOrder α) (constructibleHierarchy α) ∧
        ∀ β ∈ α, IsOrderEndExtension (constructibleWellOrder β) (constructibleHierarchy β)
          (constructibleWellOrder α) (constructibleHierarchy α)) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz,constructibleWellOrder_zero,constructibleHierarchy_zero]
      exact ⟨empty_isWellOrderOn,fun _ h ↦ (not_mem_empty h).elim⟩
    by_cases hs : ∃ γ, α.val = succ γ
    · obtain ⟨γ,he⟩ := hs
      have hg : γ ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hg
      have hPrev := ih ⟨γ,ho⟩ (Ordinal.lt_def.mpr hg)
      have ht := constructibleHierarchy_isTransitive ho
      have hWO := godelDefinablePowerSetOrder_isWellOrderOn ht hPrev.1
      have hEnd := godelDefinablePowerSetOrder_endExtension ht hPrev.1
      rw [transitiveDefinablePowerSet_of_transitive ht,← constructibleWellOrder_succ ho,
        ← constructibleHierarchy_succ ho] at hWO hEnd
      rw [he]
      refine ⟨hWO,?_⟩
      intro β hb
      rcases mem_succ_iff.mp hb with rfl | hb
      · exact hEnd
      · exact (hPrev.2 β hb).trans hEnd
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal,hz,hs⟩
      let F := range (constructibleOrderingHistory α.val)
      have hWO : ∀ X R : V, ⟨X,R⟩ₖ ∈ F → IsWellOrderOn R X := by
        intro X R h
        obtain ⟨β,hb,rfl,rfl⟩ := (kpair_mem_range_constructibleOrderingHistory α.ordinal).mp h
        exact (ih ⟨β,α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)).1
      have hDir : ∀ X R : V, ⟨X,R⟩ₖ ∈ F → ∀ Y S : V, ⟨Y,S⟩ₖ ∈ F →
          ∃ Z T : V, ⟨Z,T⟩ₖ ∈ F ∧ IsOrderEndExtension R X T Z ∧
            IsOrderEndExtension S Y T Z := by
        intro X R h Y S k
        obtain ⟨β,hb,rfl,rfl⟩ := (kpair_mem_range_constructibleOrderingHistory α.ordinal).mp h
        obtain ⟨γ,hg,rfl,rfl⟩ := (kpair_mem_range_constructibleOrderingHistory α.ordinal).mp k
        letI := α.ordinal.of_mem hb
        letI := α.ordinal.of_mem hg
        rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hbg | rfl | hgb
        · exact ⟨_,_,k,(ih ⟨γ,inferInstance⟩ (Ordinal.lt_def.mpr hg)).2 β hbg,
            IsOrderEndExtension.refl _ _⟩
        · exact ⟨_,_,h,IsOrderEndExtension.refl _ _,IsOrderEndExtension.refl _ _⟩
        · exact ⟨_,_,h,IsOrderEndExtension.refl _ _,
            (ih ⟨β,inferInstance⟩ (Ordinal.lt_def.mpr hb)).2 γ hgb⟩
      have hC : wellOrderFamilyCarrier F = constructibleHierarchy α.val :=
        constructibleOrderingHistory_limit_carrier hl
      have hR : wellOrderFamilyRelation F = constructibleWellOrder α.val :=
        (constructibleWellOrder_limit hl).symm
      refine ⟨?_,?_⟩
      · simpa only [hC,hR] using wellOrderFamily_isWellOrderOn hWO hDir
      · intro β hb
        have hm : ⟨constructibleHierarchy β,constructibleWellOrder β⟩ₖ ∈ F :=
          (kpair_mem_range_constructibleOrderingHistory α.ordinal).mpr ⟨β,hb,rfl,rfl⟩
        simpa only [hC,hR] using wellOrderFamily_endExtension hWO hDir hm
  exact hAll ⟨α,hα⟩

theorem constructibleWellOrder_isWellOrderOn {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (constructibleWellOrder α) (constructibleHierarchy α) :=
  (constructibleWellOrder_spec hα).1

theorem constructibleWellOrder_endExtension {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    IsOrderEndExtension (constructibleWellOrder α) (constructibleHierarchy α)
      (constructibleWellOrder β) (constructibleHierarchy β) :=
  (constructibleWellOrder_spec hβ).2 α hαβ

theorem constructibleHierarchy_isWellOrderable {α : V} (hα : IsOrdinal α) :
    IsWellOrderable (constructibleHierarchy α) :=
  ⟨constructibleWellOrder α,constructibleWellOrder_isWellOrderOn hα⟩

end LO.FirstOrder.SetTheory
