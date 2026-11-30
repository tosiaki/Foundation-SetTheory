module

public import Foundation.FirstOrder.SetTheory.RelativeConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.LevyRelativeConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.GeneralSuccLimitRecursion
public import Foundation.FirstOrder.SetTheory.GodelWellOrderClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

section AdjoinTop

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Append one element `x` at the top of a well-order `(M, R)` when `x ∉ M`, leaving
`(M, R)` unchanged when `x ∈ M`. -/
noncomputable def wellOrderAdjoinTop (R M x : V) : V :=
  R ∪ (M ×ˢ (({x} : V) \ M))

instance wellOrderAdjoinTop.definable : ℒₛₑₜ-function₃[V] (wellOrderAdjoinTop (V := V)) := by
  unfold wellOrderAdjoinTop
  definability

theorem kpair_mem_wellOrderAdjoinTop {R M x a b : V} :
    ⟨a, b⟩ₖ ∈ wellOrderAdjoinTop R M x ↔
      ⟨a, b⟩ₖ ∈ R ∨ (a ∈ M ∧ b = x ∧ x ∉ M) := by
  simp only [wellOrderAdjoinTop, mem_union_iff, kpair_mem_iff, mem_sdiff_iff, mem_singleton_iff]
  constructor
  · rintro (h | ⟨ha, rfl, hnot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, rfl, hnot⟩
  · rintro (h | ⟨ha, rfl, hnot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, rfl, hnot⟩

theorem wellOrderAdjoinTop_isWellOrderOn {R M x : V} (hR : IsWellOrderOn R M) :
    IsWellOrderOn (wellOrderAdjoinTop R M x) (M ∪ ({x} : V)) := by
  by_cases hx : x ∈ M
  · have hEqM : M ∪ ({x} : V) = M := by
      apply mem_ext; intro z
      simp only [mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hz ↦ hz ▸ hx), Or.inl⟩
    have hEqR : wellOrderAdjoinTop R M x = R := by
      apply mem_ext; intro p
      simp only [wellOrderAdjoinTop, mem_union_iff, mem_prod_iff, mem_sdiff_iff, mem_singleton_iff]
      constructor
      · rintro (hp | ⟨_, _, _, ⟨rfl, hnot⟩, _⟩)
        · exact hp
        · exact False.elim (hnot hx)
      · exact Or.inl
    rw [hEqM, hEqR]
    exact hR
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases mem_union_iff.mp hp with hpR | hpTop
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (hR.1.subset_prod p hpR)
        exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inl ha), mem_union_iff.mpr (Or.inl hb)⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hpTop
        have hbx : b = x := mem_singleton_iff.mp (mem_sdiff_iff.mp hb).1
        exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inl ha),
          mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr hbx))⟩
    · intro a ha haa
      rcases kpair_mem_wellOrderAdjoinTop.mp haa with hRaa | ⟨haM, rfl, hnot⟩
      · exact hR.1.irrefl (kpair_mem_iff.mp (hR.1.subset_prod _ hRaa)).1 hRaa
      · exact hnot haM
    · intro a _ b _ c _ hab hbc
      rcases kpair_mem_wellOrderAdjoinTop.mp hab with hRab | ⟨haM, rfl, _⟩
      · rcases kpair_mem_wellOrderAdjoinTop.mp hbc with hRbc | ⟨_, rfl, hnot⟩
        · have haM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRab)).1
          have hbM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRab)).2
          have hcM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRbc)).2
          exact kpair_mem_wellOrderAdjoinTop.mpr (Or.inl (hR.1.trans haM hbM hcM hRab hRbc))
        · have haM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRab)).1
          exact kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨haM, rfl, hnot⟩)
      · rcases kpair_mem_wellOrderAdjoinTop.mp hbc with hRbc | ⟨hxM, _, _⟩
        · exact False.elim (hx (kpair_mem_iff.mp (hR.1.subset_prod _ hRbc)).1)
        · exact False.elim (hx hxM)
    · intro a ha b hb
      rcases mem_union_iff.mp ha with haM | haX <;>
        rcases mem_union_iff.mp hb with hbM | hbX
      · rcases hR.1.trichotomy haM hbM with h | rfl | h
        · exact Or.inl (kpair_mem_wellOrderAdjoinTop.mpr (Or.inl h))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inl h)))
      · rw [mem_singleton_iff.mp hbX]
        exact Or.inl (kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨haM, rfl, hx⟩))
      · rw [mem_singleton_iff.mp haX]
        exact Or.inr (Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨hbM, rfl, hx⟩)))
      · rw [mem_singleton_iff.mp haX, mem_singleton_iff.mp hbX]
        exact Or.inr (Or.inl rfl)
    · intro S hSMx hSNe
      by_cases hInter : S ∩ M = ∅
      · refine ⟨x, ?_, ?_⟩
        · obtain ⟨s, hs⟩ := ne_empty_iff_isNonempty.mp hSNe
          rcases mem_union_iff.mp (hSMx s hs) with hsM | hsX
          · exact False.elim (not_mem_empty (hInter ▸ mem_inter_iff.mpr ⟨hs, hsM⟩))
          · exact mem_singleton_iff.mp hsX ▸ hs
        · intro a ha
          rcases mem_union_iff.mp (hSMx a ha) with haM | haX
          · exact False.elim (not_mem_empty (hInter ▸ mem_inter_iff.mpr ⟨ha, haM⟩))
          · exact Or.inl (mem_singleton_iff.mp haX)
      · obtain ⟨m, hm, hLeast⟩ := hR.2 (S ∩ M) (fun _ h ↦ (mem_inter_iff.mp h).2) hInter
        obtain ⟨hmS, hmM⟩ := mem_inter_iff.mp hm
        refine ⟨m, hmS, fun a ha ↦ ?_⟩
        rcases mem_union_iff.mp (hSMx a ha) with haM | haX
        · rcases hLeast a (mem_inter_iff.mpr ⟨ha, haM⟩) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inl hlt))
        · rw [mem_singleton_iff.mp haX]
          exact Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨hmM, rfl, hx⟩))

theorem wellOrderAdjoinTop_endExtension {R M x : V} (hSub : R ⊆ M ×ˢ M) :
    IsOrderEndExtension R M (wellOrderAdjoinTop R M x) (M ∪ ({x} : V)) := by
  refine ⟨subset_union_left M _, subset_union_left R _, ?_, ?_⟩
  · intro a ha b hb
    rw [kpair_mem_wellOrderAdjoinTop]
    constructor
    · rintro (h | ⟨_, rfl, hnot⟩)
      · exact h
      · exact False.elim (hnot hb)
    · exact Or.inl
  · intro a _ b _ hba
    rcases kpair_mem_wellOrderAdjoinTop.mp hba with hRba | ⟨hbM, _, _⟩
    · exact (kpair_mem_iff.mp (hSub _ hRba)).1
    · exact hbM

end AdjoinTop

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Canonical successor well-order on `Def_A(M)`, obtained by adjoining `A ∩ M` on top
of `(M, R)`, applying `godelDefinablePowerSetOrder` on `M ∪ {A ∩ M}`, and restricting
to `Def_A(M) ⊆ Def(M ∪ {A ∩ M})`. -/
noncomputable def relativeGodelDefOrder (A R M : V) : V :=
  godelDefinablePowerSetOrder (wellOrderAdjoinTop R M (A ∩ M)) (M ∪ ({A ∩ M} : V)) ∩
    (transitiveRelativeDefinablePowerSet A M ×ˢ transitiveRelativeDefinablePowerSet A M)

instance relativeGodelDefOrder_fixed_definable (A : V) :
    ℒₛₑₜ-function₂[V] (relativeGodelDefOrder A) := by
  unfold relativeGodelDefOrder
  definability

theorem relativeGodelDefOrder_isWellOrderOn {A R M : V}
    (hM : IsTransitive M) (hR : IsWellOrderOn R M) :
    IsWellOrderOn (relativeGodelDefOrder A R M) (transitiveRelativeDefinablePowerSet A M) := by
  have hN := adjoinInter_isTransitive (A := A) hM
  have hWO := godelDefinablePowerSetOrder_isWellOrderOn hN (wellOrderAdjoinTop_isWellOrderOn hR)
  rw [transitiveDefinablePowerSet_of_transitive hN] at hWO
  unfold relativeGodelDefOrder
  rw [transitiveRelativeDefinablePowerSet_of_transitive hM]
  exact hWO.restrictTo (fun B hB ↦ (mem_relativeDefinablePowerSet.mp hB).1)

theorem relativeGodelDefOrder_endExtension {A R M : V}
    (hM : IsTransitive M) (hR : IsWellOrderOn R M) :
    IsOrderEndExtension R M (relativeGodelDefOrder A R M)
      (transitiveRelativeDefinablePowerSet A M) := by
  have hN := adjoinInter_isTransitive (A := A) hM
  have hTop := wellOrderAdjoinTop_isWellOrderOn (x := A ∩ M) hR
  have hEnd1 := wellOrderAdjoinTop_endExtension (x := A ∩ M) hR.1.subset_prod
  have hEnd2 := godelDefinablePowerSetOrder_endExtension hN hTop
  rw [transitiveDefinablePowerSet_of_transitive hN] at hEnd2
  have hEnd := hEnd1.trans hEnd2
  unfold relativeGodelDefOrder
  rw [transitiveRelativeDefinablePowerSet_of_transitive hM]
  exact hEnd.restrict_target hR.1.subset_prod hM.subset_relativeDefinablePowerSet
    (fun B hB ↦ (mem_relativeDefinablePowerSet.mp hB).1)

/-! ### Simultaneous Transfinite Recursion for Stage Well-Orders of `L[A]` -/

noncomputable def relativeConstructibleOrderingSuccessor (A p : V) : V :=
  ⟨transitiveRelativeDefinablePowerSet A (kpair.π₁ p),
    relativeGodelDefOrder A (kpair.π₂ p) (kpair.π₁ p)⟩ₖ

instance relativeConstructibleOrderingSuccessor.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingSuccessor A) := by
  unfold relativeConstructibleOrderingSuccessor
  definability

noncomputable def relativeConstructibleOrderingLimit (F : V) : V :=
  ⟨wellOrderFamilyCarrier F, wellOrderFamilyRelation F⟩ₖ

instance relativeConstructibleOrderingLimit.definable :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingLimit (V := V)) := by
  unfold relativeConstructibleOrderingLimit
  definability

noncomputable def relativeConstructibleOrderingStep (A r : V) : V :=
  generalSuccLimitStep ⟨∅, ∅⟩ₖ
    (relativeConstructibleOrderingSuccessor A) relativeConstructibleOrderingLimit r

instance relativeConstructibleOrderingStep.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingStep A) :=
  generalSuccLimitStep.definable _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable

noncomputable def relativeConstructibleOrderingState (A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (relativeConstructibleOrderingStep A) α

instance relativeConstructibleOrderingState.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingState A) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (relativeConstructibleOrderingStep.definable A)

/-- The canonical well-order `<_{L[A]}` restricted to the stage `L_α[A]`. -/
noncomputable def relativeConstructibleWellOrder (A α : V) : V :=
  kpair.π₂ (relativeConstructibleOrderingState A α)

instance relativeConstructibleWellOrder.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleWellOrder A) := by
  unfold relativeConstructibleWellOrder
  definability

noncomputable def relativeConstructibleOrderingHistory (A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnReplacementGraph
    (relativeConstructibleOrderingStep A)
    (relativeConstructibleOrderingStep.definable A) α

@[simp] theorem relativeConstructibleOrderingState_zero (A : V) :
    relativeConstructibleOrderingState A (0 : V) = ⟨∅, ∅⟩ₖ :=
  generalSuccLimitValue_zero _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable

theorem relativeConstructibleOrderingState_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleOrderingState A (succ α) =
      relativeConstructibleOrderingSuccessor A (relativeConstructibleOrderingState A α) :=
  generalSuccLimitValue_succ _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable hα

theorem relativeConstructibleOrderingState_limit (A : V) {α : V} (hα : IsLimitOrdinal α) :
    relativeConstructibleOrderingState A α =
      relativeConstructibleOrderingLimit (range (relativeConstructibleOrderingHistory A α)) :=
  generalSuccLimitValue_limit _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable hα

theorem mem_range_relativeConstructibleOrderingHistory (A : V) {α p : V} :
    p ∈ range (relativeConstructibleOrderingHistory A α) ↔
      ∃ β ∈ α, p = relativeConstructibleOrderingState A β := by
  unfold relativeConstructibleOrderingHistory relativeConstructibleOrderingState
  exact mem_range_transfiniteRecursionValueFnReplacementGraph
    (relativeConstructibleOrderingStep A)
    (relativeConstructibleOrderingStep.definable A) α p

theorem relativeConstructibleOrderingState_eq_pair (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleOrderingState A α =
      ⟨relativeConstructibleHierarchy A α, relativeConstructibleWellOrder A α⟩ₖ := by
  have hAll : ∀ α : Ordinal V, relativeConstructibleOrderingState A α.val =
      ⟨relativeConstructibleHierarchy A α.val, relativeConstructibleWellOrder A α.val⟩ₖ := by
    apply transfinite_induction (P := fun α ↦ relativeConstructibleOrderingState A α =
      ⟨relativeConstructibleHierarchy A α, relativeConstructibleWellOrder A α⟩ₖ) (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · simp [hz, relativeConstructibleWellOrder]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hp := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      have hv : relativeConstructibleOrderingState A (succ β) =
          ⟨relativeConstructibleHierarchy A (succ β),
            relativeGodelDefOrder A (relativeConstructibleWellOrder A β)
              (relativeConstructibleHierarchy A β)⟩ₖ := by
        rw [relativeConstructibleOrderingState_succ A ho, hp]
        simp only [relativeConstructibleOrderingSuccessor, kpair.π₁_kpair, kpair.π₂_kpair,
          relativeConstructibleHierarchy_succ A ho,
          transitiveRelativeDefinablePowerSet_of_transitive
            (relativeConstructibleHierarchy_isTransitive A ho)]
      rw [he, hv]
      simp only [relativeConstructibleWellOrder, hv, kpair.π₂_kpair]
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      have hc : wellOrderFamilyCarrier (range (relativeConstructibleOrderingHistory A α.val)) =
          relativeConstructibleHierarchy A α.val := by
        apply mem_ext
        intro x
        rw [mem_wellOrderFamilyCarrier, mem_relativeConstructibleHierarchy_limit A hl]
        constructor
        · rintro ⟨X, R, hXR, hx⟩
          obtain ⟨β, hb, he⟩ := (mem_range_relativeConstructibleOrderingHistory A).mp hXR
          have hp := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          have heX := (kpair_inj (he.trans hp)).1
          exact ⟨β, hb, heX ▸ hx⟩
        · rintro ⟨β, hb, hx⟩
          have hp := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          exact ⟨_, _, (mem_range_relativeConstructibleOrderingHistory A).mpr ⟨β, hb, hp.symm⟩, hx⟩
      rw [relativeConstructibleOrderingState_limit A hl]
      simp only [relativeConstructibleOrderingLimit, relativeConstructibleWellOrder,
        relativeConstructibleOrderingState_limit A hl, kpair.π₂_kpair, hc]
  exact hAll ⟨α, hα⟩

theorem relativeConstructibleWellOrder_zero (A : V) :
    relativeConstructibleWellOrder A (0 : V) = ∅ := by
  simp [relativeConstructibleWellOrder]

theorem relativeConstructibleWellOrder_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleWellOrder A (succ α) =
      relativeGodelDefOrder A (relativeConstructibleWellOrder A α)
        (relativeConstructibleHierarchy A α) := by
  unfold relativeConstructibleWellOrder
  rw [relativeConstructibleOrderingState_succ A hα,
    relativeConstructibleOrderingState_eq_pair A hα]
  simp only [relativeConstructibleOrderingSuccessor, kpair.π₁_kpair, kpair.π₂_kpair]

theorem relativeConstructibleWellOrder_limit (A : V) {α : V} (hα : IsLimitOrdinal α) :
    relativeConstructibleWellOrder A α =
      wellOrderFamilyRelation (range (relativeConstructibleOrderingHistory A α)) := by
  unfold relativeConstructibleWellOrder
  rw [relativeConstructibleOrderingState_limit A hα]
  simp only [relativeConstructibleOrderingLimit, kpair.π₂_kpair]

theorem kpair_mem_range_relativeConstructibleOrderingHistory (A : V) {α X R : V}
    (hα : IsOrdinal α) :
    ⟨X, R⟩ₖ ∈ range (relativeConstructibleOrderingHistory A α) ↔
      ∃ β ∈ α, X = relativeConstructibleHierarchy A β ∧
        R = relativeConstructibleWellOrder A β := by
  rw [mem_range_relativeConstructibleOrderingHistory]
  constructor
  · rintro ⟨β, hb, he⟩
    exact ⟨β, hb,
      kpair_inj (he.trans (relativeConstructibleOrderingState_eq_pair A (hα.of_mem hb)))⟩
  · rintro ⟨β, hb, rfl, rfl⟩
    exact ⟨β, hb, (relativeConstructibleOrderingState_eq_pair A (hα.of_mem hb)).symm⟩

theorem relativeConstructibleOrderingHistory_limit_carrier (A : V) {α : V}
    (hα : IsLimitOrdinal α) :
    wellOrderFamilyCarrier (range (relativeConstructibleOrderingHistory A α)) =
      relativeConstructibleHierarchy A α := by
  have hp := relativeConstructibleOrderingState_eq_pair A hα.1
  rw [relativeConstructibleOrderingState_limit A hα] at hp
  exact (kpair_inj hp).1

/-- Every stage `L_α[A]` is canonically well-ordered by `relativeConstructibleWellOrder A α`,
with each earlier stage forming an initial segment (proved in pure `ZF`). -/
theorem relativeConstructibleWellOrder_spec (A : V) {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) ∧
      ∀ β ∈ α, IsOrderEndExtension
        (relativeConstructibleWellOrder A β) (relativeConstructibleHierarchy A β)
        (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) := by
  have hAll : ∀ α : Ordinal V,
      IsWellOrderOn (relativeConstructibleWellOrder A α.val)
        (relativeConstructibleHierarchy A α.val) ∧
      ∀ β ∈ α.val, IsOrderEndExtension
        (relativeConstructibleWellOrder A β) (relativeConstructibleHierarchy A β)
        (relativeConstructibleWellOrder A α.val) (relativeConstructibleHierarchy A α.val) := by
    apply transfinite_induction (P := fun α ↦
      IsWellOrderOn (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) ∧
      ∀ β ∈ α, IsOrderEndExtension
        (relativeConstructibleWellOrder A β) (relativeConstructibleHierarchy A β)
        (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α))
      (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleWellOrder_zero, relativeConstructibleHierarchy_zero]
      exact ⟨empty_isWellOrderOn, fun _ h ↦ (not_mem_empty h).elim⟩
    by_cases hs : ∃ γ, α.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hg
      have hPrev := ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg)
      have ht := relativeConstructibleHierarchy_isTransitive A ho
      have hWO := relativeGodelDefOrder_isWellOrderOn (A := A) ht hPrev.1
      have hEnd := relativeGodelDefOrder_endExtension (A := A) ht hPrev.1
      rw [transitiveRelativeDefinablePowerSet_of_transitive ht,
        ← relativeConstructibleWellOrder_succ A ho,
        ← relativeConstructibleHierarchy_succ A ho] at hWO hEnd
      rw [he]
      refine ⟨hWO, ?_⟩
      intro β hb
      rcases mem_succ_iff.mp hb with rfl | hb
      · exact hEnd
      · exact (hPrev.2 β hb).trans hEnd
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      let F := range (relativeConstructibleOrderingHistory A α.val)
      have hWO : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → IsWellOrderOn R X := by
        intro X R h
        obtain ⟨β, hb, rfl, rfl⟩ :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mp h
        exact (ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)).1
      have hDir : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → ∀ Y S : V, ⟨Y, S⟩ₖ ∈ F →
          ∃ Z T : V, ⟨Z, T⟩ₖ ∈ F ∧ IsOrderEndExtension R X T Z ∧
            IsOrderEndExtension S Y T Z := by
        intro X R h Y S k
        obtain ⟨β, hb, rfl, rfl⟩ :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mp h
        obtain ⟨γ, hg, rfl, rfl⟩ :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mp k
        letI := α.ordinal.of_mem hb
        letI := α.ordinal.of_mem hg
        rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hbg | rfl | hgb
        · exact ⟨_, _, k, (ih ⟨γ, inferInstance⟩ (Ordinal.lt_def.mpr hg)).2 β hbg,
            IsOrderEndExtension.refl _ _⟩
        · exact ⟨_, _, h, IsOrderEndExtension.refl _ _, IsOrderEndExtension.refl _ _⟩
        · exact ⟨_, _, h, IsOrderEndExtension.refl _ _,
            (ih ⟨β, inferInstance⟩ (Ordinal.lt_def.mpr hb)).2 γ hgb⟩
      have hC : wellOrderFamilyCarrier F = relativeConstructibleHierarchy A α.val :=
        relativeConstructibleOrderingHistory_limit_carrier A hl
      have hR : wellOrderFamilyRelation F = relativeConstructibleWellOrder A α.val :=
        (relativeConstructibleWellOrder_limit A hl).symm
      refine ⟨?_, ?_⟩
      · simpa only [hC, hR] using wellOrderFamily_isWellOrderOn hWO hDir
      · intro β hb
        have hm : ⟨relativeConstructibleHierarchy A β,
            relativeConstructibleWellOrder A β⟩ₖ ∈ F :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mpr
            ⟨β, hb, rfl, rfl⟩
        simpa only [hC, hR] using wellOrderFamily_endExtension hWO hDir hm
  exact hAll ⟨α, hα⟩

theorem relativeConstructibleWellOrder_isWellOrderOn (A : V) {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) :=
  (relativeConstructibleWellOrder_spec A hα).1

theorem relativeConstructibleHierarchy_isWellOrderable (A : V) {α : V} (hα : IsOrdinal α) :
    IsWellOrderable (relativeConstructibleHierarchy A α) :=
  ⟨relativeConstructibleWellOrder A α, relativeConstructibleWellOrder_isWellOrderOn A hα⟩

end LO.FirstOrder.SetTheory
