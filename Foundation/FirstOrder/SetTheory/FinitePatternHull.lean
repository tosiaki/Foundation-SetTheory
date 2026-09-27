module

public import Foundation.FirstOrder.SetTheory.ExtensiveOrdinalIteration
public import Foundation.FirstOrder.SetTheory.FinitePatternChain

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Close a seed of size 2^κ under all realizable finite color patterns on
domains of size at most κ, with avoidance. The resulting set still has
exactly size 2^κ. No GCH or regularity of 2^κ is assumed. -/
theorem exists_finitePattern_closed_superset (hAC : HasChoice V) {S X C r c κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSX : S ⊆ X) (hSize : S ≋ ℘ κ)
    (hC : C ≤# κ) (hr : r ∈ (ω : V)) :
    ∃ M, S ⊆ M ∧ M ⊆ X ∧ M ≋ ℘ κ ∧
      IsFinitePatternClosed M X C r c (hartogs κ) := by
  let θ := hartogs κ
  let Z := {M ∈ ℘ X ; M ≋ ℘ κ}
  let E : V → V → Prop := fun M N ↦ M ⊆ N ∧
    ∀ A ∈ subsetsBelowCardinality M θ, ∀ B ∈ subsetsBelowCardinality M θ,
      ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ x
  have hEd : ℒₛₑₜ-relation[V] E := by unfold E; definability
  have hTotal : ∀ M ∈ Z, ∃ N ∈ Z, E M N := by
    intro M hM
    obtain ⟨hMX,hME⟩ := mem_sep_iff.mp hM
    obtain ⟨N,hMN,hNX,hNE,hReal⟩ := exists_finitePattern_enlargement_power hAC hκ hωκ
      (mem_power_iff.mp hMX) hME hC hr (c := c)
    exact ⟨N,mem_sep_iff.mpr ⟨mem_power_iff.mpr hNX,hNE⟩,hMN,hReal⟩
  obtain ⟨g,hg,hgSpec⟩ := hAC.select_definable_relation Z Z E hEd hTotal
  have hExt : ∀ M ∈ Z, M ⊆ g ‘ M := fun M hM ↦ (hgSpec M hM).1
  have hθ := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωθ : (ω : V) ⊆ θ := subset_trans hωκ (hθ.1.1.transitive _ hθ.2.1)
  have hν := hAC.card_spec (℘ κ)
  have hθν : θ ⊆ card (℘ κ) := hartogs_least κ _ hν.1.1
    (fun h ↦ (cardLT_power κ).2 (hν.2.ge.trans h))
  have hων := subset_trans hωθ hθν
  have hZSize {M : V} (hM : M ∈ Z) : M ≤# card (℘ κ) :=
    (mem_sep_iff.mp hM).2.le.trans hν.2.ge
  have hZSub {M : V} (hM : M ∈ Z) : M ⊆ X := mem_power_iff.mp (mem_sep_iff.mp hM).1
  have hUnion : ∀ α ∈ θ, ∀ q ∈ Z ^ α, S ∪ ⋃ˢ range q ∈ Z := by
    intro α hα q hq
    have hUS : ⋃ˢ range q ⊆ X := by
      intro x hx
      obtain ⟨B,hB,hxB⟩ := mem_sUnion_iff.mp hx
      exact hZSub (range_subset_of_mem_function hq _ hB) x hxB
    have hαSize : α ≤# card (℘ κ) :=
      (cardLE_of_subset (hθ.1.1.transitive _ hα)).trans (cardLE_of_subset hθν)
    have hUSz := hAC.sUnion_cardLE_of_bound hν.1 hων ((hAC.range_cardLE hq).trans hαSize)
      (fun B hB ↦ hZSize (range_subset_of_mem_function hq _ hB))
    have hBound := hAC.union_cardLE_of_bound hν.1 hων (hSize.le.trans hν.2.ge) hUSz
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun x hx ↦
      (mem_union_iff.mp hx).elim (hSX x) (hUS x)),
      ⟨hBound.trans hν.2.le,hSize.ge.trans (cardLE_of_subset (subset_union_left _ _))⟩⟩
  obtain ⟨F,hF,hSeed,hInc,hStage⟩ := exists_extensive_ordinal_iteration hθ.1.1 hg hExt hUnion
  have hValue i (hi : i ∈ θ) : F ‘ i ∈ Z :=
    range_subset_of_mem_function hF _ (value_mem_range hF hi)
  have h0 : (0 : V) ∈ θ := hωθ _ zero_mem_ω
  refine ⟨⋃ˢ range F,subset_trans (hSeed 0 h0) (subset_sUnion_of_mem (value_mem_range hF h0)),?_,?_,?_⟩
  · intro x hx
    obtain ⟨B,hB,hxB⟩ := mem_sUnion_iff.mp hx
    exact hZSub (range_subset_of_mem_function hF _ hB) x hxB
  · exact (union_chain_cardEQ hAC hν.1 hων (cardLE_of_subset hθν) hF
      (fun i hi ↦ hZSize (hValue i hi)) h0
      ((mem_sep_iff.mp (hValue 0 h0)).2.trans hν.2.symm)).trans hν.2
  · apply finitePatternClosed_union_chain hAC hθ.1 (hAC.hartogs_isRegular hκ hωκ) hωθ hF hInc
    intro i hi A hA B hB t ht hReal
    have hs := (isLimitOrdinal_of_isCardinal_of_ω_subset hθ.1 hωθ).succ_mem hi
    obtain ⟨W,hW,hPrev,hEq⟩ := hStage (succ i) hs
    have hIW := hPrev i (mem_succ_self i)
    have ha := mem_subsetsBelowCardinality.mp hA
    have hb := mem_subsetsBelowCardinality.mp hB
    have haW : A ∈ subsetsBelowCardinality W θ :=
      mem_subsetsBelowCardinality.mpr ⟨subset_trans ha.1 hIW,ha.2⟩
    have hbW : B ∈ subsetsBelowCardinality W θ :=
      mem_subsetsBelowCardinality.mpr ⟨subset_trans hb.1 hIW,hb.2⟩
    obtain ⟨x,hx,hxr⟩ := (hgSpec W hW).2 A haW B hbW t ht hReal
    exact ⟨x,hEq.symm ▸ hx,hxr⟩

end LO.FirstOrder.SetTheory
