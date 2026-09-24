module

public import Foundation.FirstOrder.SetTheory.SmallSubsetUnions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-!
Clubs and stationary sets on P_κ(X), represented by `subsetsBelowCardinality X κ`.
Unboundedness is cofinality in the entire inclusion order, not merely the
absence of maximal elements inside C. Closure uses nonempty inclusion-increasing
ordinal sequences. The club intersection results assume regular uncountable κ
and explicitly assume AC; they impose no cardinality lower bound on X.
-/

/-- Increasing here means nondecreasing for inclusion, not strict inclusion. -/
def IsSubsetIncreasingFunction (f α X : V) : Prop :=
  f ∈ X ^ α ∧ ∀ i ∈ α, ∀ j ∈ α, i ∈ j → f ‘ i ⊆ f ‘ j

instance IsSubsetIncreasingFunction.definable : ℒₛₑₜ-relation₃[V] IsSubsetIncreasingFunction := by
  unfold IsSubsetIncreasingFunction
  definability

def IsUnboundedInSmallSubsets (C X κ : V) : Prop :=
  C ⊆ subsetsBelowCardinality X κ ∧
    ∀ a ∈ subsetsBelowCardinality X κ, ∃ b ∈ C, a ⊆ b

/-- Empty sequences are excluded, as for ordinal clubs. -/
def IsClosedInSmallSubsets (C X κ : V) : Prop :=
  C ⊆ subsetsBelowCardinality X κ ∧ ∀ α ∈ κ, α ≠ 0 →
    ∀ f, IsSubsetIncreasingFunction f α C → ⋃ˢ range f ∈ C

def IsClubInSmallSubsets (C X κ : V) : Prop :=
  IsClosedInSmallSubsets C X κ ∧ IsUnboundedInSmallSubsets C X κ

def IsStationaryInSmallSubsets (S X κ : V) : Prop :=
  S ⊆ subsetsBelowCardinality X κ ∧
    ∀ C, IsClubInSmallSubsets C X κ → IsNonempty (S ∩ C)

instance IsUnboundedInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsUnboundedInSmallSubsets := by
  unfold IsUnboundedInSmallSubsets
  definability
instance IsClosedInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsClosedInSmallSubsets := by
  unfold IsClosedInSmallSubsets
  definability
instance IsClubInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsClubInSmallSubsets := by
  unfold IsClubInSmallSubsets
  definability
instance IsStationaryInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsStationaryInSmallSubsets := by
  unfold IsStationaryInSmallSubsets
  definability

theorem subsetIncreasing_omega_of_successor {f X : V} (hf : f ∈ X ^ (ω : V))
    (hs : ∀ n ∈ (ω : V), f ‘ n ⊆ f ‘ (succ n)) :
    IsSubsetIncreasingFunction f ω X := by
  refine ⟨hf, fun i hi j hj hij ↦ ?_⟩
  have h : ∀ j ∈ (ω : V), ∀ i ∈ j, f ‘ i ⊆ f ‘ j := by
    apply naturalNumber_induction (P := fun j ↦ ∀ i ∈ j, f ‘ i ⊆ f ‘ j) (by definability)
    · intro i hi
      exact (not_mem_empty hi).elim
    · intro j hj ih i hi
      rcases mem_succ_iff.mp hi with he | hm
      · exact he ▸ hs j hj
      · exact subset_trans (ih i hm) (hs j hj)
  exact h j hj i hij

theorem smallSubsets_empty_mem {X κ : V} (hω : (ω : V) ∈ κ) (hκ : IsOrdinal κ) :
    ∅ ∈ subsetsBelowCardinality X κ :=
  mem_subsetsBelowCardinality.mpr ⟨empty_subset X, 0, hκ.transitive _ hω _ zero_mem_ω,
    isCardinal_of_mem_ω zero_mem_ω, CardEQ.refl ∅⟩

theorem smallSubsets_club_self (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInSmallSubsets (subsetsBelowCardinality X κ) X κ := by
  refine ⟨⟨subset_refl _, fun α hα _ f hf ↦ ?_⟩,
    subset_refl _, fun a ha ↦ ⟨a, ha, subset_refl a⟩⟩
  apply hAC.sUnion_mem_subsetsBelowCardinality hκ hr hω
    (range_subset_of_mem_function hf.1)
  have hlt : α <# κ := ⟨cardLE_of_subset (hκ.1.transitive _ hα),
    fun h ↦ hκ.2 α hα ⟨cardLE_of_subset (hκ.1.transitive _ hα), h⟩⟩
  have hle := hAC.range_cardLE hf.1
  exact ⟨hle.trans hlt.1, fun h ↦ hlt.2 (h.trans hle)⟩

/-- Arbitrary intersections preserve closure, including the empty intersection. -/
theorem smallSubsets_closed_intersection (hAC : HasChoice V) {H X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : ∀ C ∈ H, IsClosedInSmallSubsets C X κ) :
    IsClosedInSmallSubsets (intersectionWithin (subsetsBelowCardinality X κ) H) X κ := by
  refine ⟨fun a ha ↦ (mem_intersectionWithin.mp ha).1, fun α hα hn f hf ↦ ?_⟩
  have hfP := mem_function_of_mem_function_of_subset hf.1
    (fun a ha ↦ (mem_intersectionWithin.mp ha).1)
  refine mem_intersectionWithin.mpr ⟨(smallSubsets_club_self hAC hκ hr hω).1.2
    α hα hn f ⟨hfP, hf.2⟩, fun C hC ↦ ?_⟩
  exact (hH C hC).2 α hα hn f ⟨mem_function_of_mem_function_of_subset hf.1
    (fun a ha ↦ (mem_intersectionWithin.mp ha).2 C hC), hf.2⟩

end LO.FirstOrder.SetTheory
