module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleLocalHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- End extension determines the old relation by restriction. Only
support of the old relation is needed, not a well-ordering assumption. -/
theorem IsOrderEndExtension.restriction_eq {R X S Y : V}
    (h : IsOrderEndExtension R X S Y) (hR : R ⊆ X ×ˢ X) :
    S ∩ (X ×ˢ X) = R := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hS,hXX⟩ := mem_inter_iff.mp hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hXX
    exact (h.2.2.1 x hx y hy).mp hS
  · intro p hp
    exact mem_inter_iff.mpr ⟨h.2.1 p hp,hR p hp⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Every earlier canonical relation is obtained from any later one
by an individual rudimentary restriction, without collecting a history. -/
theorem constructibleWellOrder_restriction {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleWellOrder β ∩
      (constructibleHierarchy α ×ˢ constructibleHierarchy α) =
        constructibleWellOrder α := by
  letI := hα
  letI := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with rfl | h
  · apply subset_antisymm
    · intro p hp
      exact (mem_inter_iff.mp hp).1
    · intro p hp
      exact mem_inter_iff.mpr
        ⟨hp,(constructibleWellOrder_isWellOrderOn hβ).1.subset_prod p hp⟩
  · exact (constructibleWellOrder_endExtension hβ h).restriction_eq
      (constructibleWellOrder_isWellOrderOn hα).1.subset_prod

/-- Two points in a limit carrier already occur in one earlier carrier.
This is a finite comparison of their two ordinal witnesses, not choice. -/
theorem exists_common_constructibleStage_below_limit {α x y : V}
    (hα : IsLimitOrdinal α)
    (hx : x ∈ constructibleHierarchy α) (hy : y ∈ constructibleHierarchy α) :
    ∃ β ∈ α, x ∈ constructibleHierarchy β ∧ y ∈ constructibleHierarchy β := by
  obtain ⟨β,hβα,hx⟩ := (mem_constructibleHierarchy_limit hα).mp hx
  obtain ⟨γ,hγα,hy⟩ := (mem_constructibleHierarchy_limit hα).mp hy
  letI := hα.1.of_mem hβα
  letI := hα.1.of_mem hγα
  rcases IsOrdinal.subset_or_supset (α := β) (β := γ) with h | h
  · exact ⟨γ,hγα,constructibleHierarchy_mono inferInstance inferInstance h _ hx,hy⟩
  · exact ⟨β,hβα,hx,constructibleHierarchy_mono inferInstance inferInstance h _ hy⟩

/-- At a limit, membership of a pair is witnessed at an earlier stage.
The statement does not ask for a set of the earlier order values. -/
theorem mem_constructibleWellOrder_limit_iff {α p : V} (hα : IsLimitOrdinal α) :
    p ∈ constructibleWellOrder α ↔ ∃ β ∈ α, p ∈ constructibleWellOrder β := by
  rw [constructibleWellOrder_limit hα,mem_wellOrderFamilyRelation]
  constructor
  · rintro ⟨X,R,hXR,hp⟩
    obtain ⟨β,hβ,rfl,rfl⟩ :=
      (kpair_mem_range_constructibleOrderingHistory hα.1).mp hXR
    exact ⟨β,hβ,hp⟩
  · rintro ⟨β,hβ,hp⟩
    exact ⟨constructibleHierarchy β,constructibleWellOrder β,
      (kpair_mem_range_constructibleOrderingHistory hα.1).mpr ⟨β,hβ,rfl,rfl⟩,hp⟩

/-- Sparse successor equations for restrictions of one named candidate.
No whole sequence of order relations, well-order guard, or extra limit
equation is part of this predicate. -/
def HasConstructibleOrderSuccessorRestrictions (R α : V) : Prop :=
  ∀ β ∈ α,
    R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)) =
      godelDefinablePowerSetOrder
        (R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β))
        (constructibleHierarchy β)

instance HasConstructibleOrderSuccessorRestrictions.definable :
    ℒₛₑₜ-relation[V] (HasConstructibleOrderSuccessorRestrictions : V → V → Prop) := by
  unfold HasConstructibleOrderSuccessorRestrictions
  definability

theorem constructibleWellOrder_successorRestrictions {α : V} (hα : IsOrdinal α) :
    HasConstructibleOrderSuccessorRestrictions (constructibleWellOrder α) α := by
  intro β hβ
  have hβOrd := hα.of_mem hβ
  letI := hα
  letI := hβOrd
  rw [constructibleWellOrder_restriction hβOrd.succ hα
      (IsOrdinal.succ_subset_of_mem hβ),
    constructibleWellOrder_restriction hβOrd hα (IsOrdinal.ssubset_iff.mpr hβ).1,
    constructibleWellOrder_succ hβOrd]

/-- The restrictions' limit equations are automatic from continuity of
the carriers. Native ordinal induction therefore recovers every earlier
order from just the candidate's successor equations. -/
theorem HasConstructibleOrderSuccessorRestrictions.restriction_eq
    {R α : V} (h : HasConstructibleOrderSuccessorRestrictions R α)
    {β : V} (hβ : IsOrdinal β) (hβα : β ⊆ α) :
    R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β) =
      constructibleWellOrder β := by
  have hAll : ∀ β : Ordinal V, β.val ⊆ α →
      R ∩ (constructibleHierarchy β.val ×ˢ constructibleHierarchy β.val) =
        constructibleWellOrder β.val := by
    apply transfinite_induction (P := fun β ↦ β ⊆ α →
      R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β) =
        constructibleWellOrder β) (by definability)
    intro β ih hSub
    by_cases hz : β.val = 0
    · apply mem_ext
      intro p
      simp [hz,constructibleWellOrder_zero]
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ,hEq⟩ := hs
      have hγβ : γ ∈ β.val := hEq.symm ▸ mem_succ_self γ
      have hγOrd := β.ordinal.of_mem hγβ
      have hγSub : γ ⊆ α := by
        intro ξ hξ
        exact hSub ξ (β.ordinal.transitive γ hγβ ξ hξ)
      have hEarlier := ih ⟨γ,hγOrd⟩ (Ordinal.lt_def.mpr hγβ) hγSub
      rw [hEq,h γ (hSub γ hγβ),hEarlier,constructibleWellOrder_succ hγOrd]
    · have hLimit : IsLimitOrdinal β.val := ⟨β.ordinal,hz,hs⟩
      apply subset_antisymm
      · intro p hp
        obtain ⟨hR,hPair⟩ := mem_inter_iff.mp hp
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hPair
        obtain ⟨γ,hγ,hxγ,hyγ⟩ := exists_common_constructibleStage_below_limit hLimit hx hy
        have hγOrd := β.ordinal.of_mem hγ
        have hγSub : γ ⊆ α := by
          intro ξ hξ
          exact hSub ξ (β.ordinal.transitive γ hγ ξ hξ)
        have hEarlier := ih ⟨γ,hγOrd⟩ (Ordinal.lt_def.mpr hγ) hγSub
        have hIn : ⟨x,y⟩ₖ ∈ constructibleWellOrder γ := by
          rw [← hEarlier]
          exact mem_inter_iff.mpr ⟨hR,kpair_mem_iff.mpr ⟨hxγ,hyγ⟩⟩
        exact (constructibleWellOrder_endExtension β.ordinal hγ).2.1 _ hIn
      · intro p hp
        obtain ⟨γ,hγ,hpγ⟩ := (mem_constructibleWellOrder_limit_iff hLimit).mp hp
        have hγOrd := β.ordinal.of_mem hγ
        have hγSub : γ ⊆ α := by
          intro ξ hξ
          exact hSub ξ (β.ordinal.transitive γ hγ ξ hξ)
        have hEarlier := ih ⟨γ,hγOrd⟩ (Ordinal.lt_def.mpr hγ) hγSub
        have hR : p ∈ R := by
          rw [← hEarlier] at hpγ
          exact (mem_inter_iff.mp hpγ).1
        exact mem_inter_iff.mpr
          ⟨hR,(constructibleWellOrder_isWellOrderOn β.ordinal).1.subset_prod p hp⟩
  exact hAll ⟨β,hβ⟩ hβα

/-- Support and sparse successor restrictions characterize the actual
canonical order. There is no well-foundedness or whole-history premise. -/
theorem eq_constructibleWellOrder_iff_successorRestrictions {R α : V}
    (hα : IsOrdinal α) :
    R = constructibleWellOrder α ↔
      R ⊆ constructibleHierarchy α ×ˢ constructibleHierarchy α ∧
        HasConstructibleOrderSuccessorRestrictions R α := by
  constructor
  · rintro rfl
    exact ⟨(constructibleWellOrder_isWellOrderOn hα).1.subset_prod,
      constructibleWellOrder_successorRestrictions hα⟩
  · rintro ⟨hSupport,hSteps⟩
    have hRestrict := hSteps.restriction_eq hα (subset_refl α)
    have hSelf : R ∩ (constructibleHierarchy α ×ˢ constructibleHierarchy α) = R := by
      apply subset_antisymm
      · intro p hp
        exact (mem_inter_iff.mp hp).1
      · intro p hp
        exact mem_inter_iff.mpr ⟨hp,hSupport p hp⟩
    exact hSelf.symm.trans hRestrict

/-- A named final order gives every earlier restriction as an actual
member of any primitively closed carrier containing the stage carrier. -/
theorem IsClosedUnderGodelOperations.constructibleOrderRestriction_mem {M R β : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hR : R ∈ M) (hβ : constructibleHierarchy β ∈ M) :
    R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β) ∈ M :=
  hM.inter hR (hM.prod hβ hβ)

end LO.FirstOrder.SetTheory
