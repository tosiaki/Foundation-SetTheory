module

public import Foundation.FirstOrder.SetTheory.PairColorTree

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A full-sized profile chain has domains unbounded in kappa. -/
theorem pairColorChain_unbounded {c C κ B : V} (hκ : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2)
    (hB : IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B)
    (hs : B ≋ κ) {α : V} (hα : α ∈ κ) : ∃ f ∈ B, α ∈ domain f := by
  have hT := pairColorNodes_isCardinalTree hκ hAC hC hc
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hsmall := hT.belowHeight_small hAC hr hω (hl.succ_mem hα)
  by_contra hn
  apply hsmall.2
  apply hs.ge.trans (cardLE_of_subset ?_)
  intro f hf
  have hp := pairColorNode_spec hκ.1.1 (hB.1 f hf)
  letI := hκ.1.1.of_mem hp.1
  letI := hκ.1.1.of_mem hα
  have hd : domain f ∈ succ α := by
    rcases IsOrdinal.mem_trichotomy (domain f) α with hm | he | hm
    · exact mem_succ_iff.mpr (Or.inr hm)
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact (hn ⟨f, hf, hm⟩).elim
  exact mem_treeBelowHeight.mpr ⟨hB.1 f hf,
    ((pairColorNodes_prefixClosed hκ.1.1).nodeHeight_eq (hB.1 f hf)).symm ▸ hd⟩

/-- The union of a full profile chain is a total profile on kappa. -/
theorem pairColorChain_union_function {c C κ B : V} (hκ : IsOrdinal κ)
    (hB : IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B)
    (hUn : ∀ α ∈ κ, ∃ f ∈ B, α ∈ domain f) : ⋃ˢ B ∈ C ^ κ := by
  have hfun f (hf : f ∈ B) : f ∈ C ^ domain f :=
    (mem_pairColorLevel.mp (pairColorNode_spec hκ (hB.1 f hf)).2).1
  have hcoh : ∀ f ∈ B, ∀ g ∈ B, ∀ x a b, ⟨x,a⟩ₖ ∈ f → ⟨x,b⟩ₖ ∈ g → a = b := by
    intro f hf g hg x a b hxa hxb
    rcases hB.2 f hf g hg with hr | hr
    · letI := IsFunction.of_mem (hfun g hg)
      exact IsFunction.unique ((mem_inclusionOrder.mp hr).2.2 _ hxa) hxb
    · letI := IsFunction.of_mem (hfun f hf)
      exact IsFunction.unique hxa ((mem_inclusionOrder.mp hr).2.2 _ hxb)
  apply mem_function.intro
  · intro p hp
    obtain ⟨f, hf, hp⟩ := mem_sUnion_iff.mp hp
    obtain ⟨x, hx, a, ha, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hfun f hf) p hp)
    exact kpair_mem_iff.mpr ⟨hκ.transitive _ (pairColorNode_spec hκ (hB.1 f hf)).1 _ hx, ha⟩
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := hUn x hx
    obtain ⟨a, _, hxa⟩ := exists_of_mem_function (hfun f hf) x hxf
    refine ⟨a, mem_sUnion_iff.mpr ⟨f, hf, hxa⟩, ?_⟩
    intro b hb
    obtain ⟨g, hg, hxb⟩ := mem_sUnion_iff.mp hb
    exact hcoh g hg f hf x b a hxb hxa

/-- Each initial part of the union is realized by some later point of the coloring. -/
theorem pairColorChain_union_realized {c C κ B : V} (hκ : IsOrdinal κ)
    (hB : IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B)
    (hUn : ∀ α ∈ κ, ∃ f ∈ B, α ∈ domain f) {α : V} (hα : α ∈ κ) :
    ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, (⋃ˢ B) ‘ γ = c ‘ (insert γ ({β} : V)) := by
  obtain ⟨f, hf, hαf⟩ := hUn α hα
  have hn := pairColorNode_spec hκ (hB.1 f hf)
  obtain ⟨hff, β, hβ, hdfβ, hv⟩ := mem_pairColorLevel.mp hn.2
  have hsub := (hκ.of_mem hn.1).transitive _ hαf
  refine ⟨β, hβ, subset_trans hsub hdfβ, ?_⟩
  intro γ hγ
  obtain ⟨a, _, hγa⟩ := exists_of_mem_function hff γ (hsub γ hγ)
  exact (value_eq_of_kpair_mem (pairColorChain_union_function hκ hB hUn)
    (mem_sUnion_iff.mpr ⟨f, hf, hγa⟩)).trans
      ((value_eq_of_kpair_mem hff hγa).symm.trans (hv γ (hsub γ hγ)))

theorem HasTreeProperty.exists_realized_pairProfile {κ c C : V} (hTP : HasTreeProperty κ)
    (hκ : IsStrongLimitCardinal κ) (hAC : HasChoice V) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    ∃ b ∈ C ^ κ, ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧
      ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V)) := by
  obtain ⟨B, hB, hs⟩ := hTP.pairColor_chain hκ hAC hC hc
  have hu : ∀ α ∈ κ, ∃ f ∈ B, α ∈ domain f :=
    fun α hα ↦ pairColorChain_unbounded hκ hAC hr hω hC hc hB hs hα
  exact ⟨⋃ˢ B, pairColorChain_union_function hκ.1.1 hB hu,
    fun α hα ↦ pairColorChain_union_realized hκ.1.1 hB hu hα⟩

end LO.FirstOrder.SetTheory
