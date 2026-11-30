module

public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchyOrdinals
public import Foundation.FirstOrder.SetTheory.InternalSetSmallReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Evaluate a native formula together with a finite parameter assignment, leaving
the first variable free. Its arity is recovered from the parameter graph. -/
private def codedSectionMem (A t x : V) : Prop :=
  InternalSetEval A ∅ ∅
    (assignmentPrepend A (domain (kpair.π₂ t)) x (kpair.π₂ t)) (kpair.π₁ t)

private instance codedSectionMem.definable : ℒₛₑₜ-relation₃[V] codedSectionMem := by
  unfold codedSectionMem
  apply Language.DefinableRel₅.comp (P := InternalSetEval)
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.const (∅ : V)
  · exact Language.DefinableFunction.const (∅ : V)
  · apply Language.DefinableFunction₄.comp (F := assignmentPrepend)
    · exact Language.DefinableFunction.projection 0
    · definability
    · exact Language.DefinableFunction.projection 2
    · definability
  · definability

private noncomputable def codedSection (A t : V) : V :=
  sep A (codedSectionMem A t) (by
    exact Language.DefinableRel₃.comp (P := codedSectionMem)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.const t)
      (Language.DefinableFunction.projection 0))

private instance codedSection.definable : ℒₛₑₜ-function₂[V] codedSection := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y A t : V ↦
      ∀ x : V, x ∈ Y ↔ x ∈ A ∧ codedSectionMem A t x) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · definability
    · apply Language.Definable.and
      · definability
      · exact Language.DefinableRel₃.comp (P := codedSectionMem)
          (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 0)
  apply hd.of_iff
  intro w
  change w 0 = codedSection (w 1) (w 2) ↔ _
  simp only [mem_ext_iff,codedSection,mem_sep_iff]

/-- There are at most κ subsets definable over a carrier of size at most κ.
Here the formula codes are *native* elements of the hereditarily finite sets,
not an external enumeration of standard formulas. -/
theorem HasChoice.definablePowerSet_cardLE_of_bound (hAC : HasChoice V)
    {A κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hA : A ≤# κ) :
    definablePowerSet A ≤# κ := by
  let D := cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A
  obtain ⟨f,hf,hgraph⟩ := graph_exists_mem_function_of_definableFunction
    D (℘ A) (codedSection A) (Language.DefinableFunction₂.comp (F := codedSection)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0))
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hcover : definablePowerSet A ⊆ range f := by
    intro B hB
    obtain ⟨hBA,n,p,v,hp,hv,he⟩ := mem_definablePowerSet_iff.mp hB
    have ht : ⟨p,v⟩ₖ ∈ D := kpair_mem_iff.mpr
      ⟨hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        hv.mem_internalFiniteAssignments⟩
    apply mem_range_iff.mpr
    refine ⟨_,(hgraph _ ht _).mpr ?_⟩
    apply mem_ext
    intro x
    change x ∈ B ↔ x ∈ sep A (codedSectionMem A ⟨p,v⟩ₖ) _
    rw [mem_sep_iff]
    simp only [codedSectionMem,kpair.π₁_kpair,kpair.π₂_kpair,hv.domain_eq]
    exact ⟨fun hx ↦ ⟨hBA _ hx,(he _ (hBA _ hx)).mp hx⟩, fun h ↦ (he _ h.1).mpr h.2⟩
  exact (cardLE_of_subset hcover).trans ((hAC.range_cardLE hf).trans
    (((hAC.cumulativeHierarchy_omega_cardLE_omega.trans (cardLE_of_subset hω)).prod
      (hAC.internalFiniteAssignments_cardLE_of_bound hκ hω hA)).trans
        (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hω).le))

/-- More generally, an infinite cardinal bounding the size (not necessarily
the height) of an ordinal bounds the size of its constructible stage. -/
theorem HasChoice.constructibleHierarchy_cardLE_of_bound (hAC : HasChoice V)
    {α κ : V} (hα : IsOrdinal α) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hακ : α ≤# κ) : constructibleHierarchy α ≤# κ := by
  have hall : ∀ β : Ordinal V, β.val ≤# κ → constructibleHierarchy β.val ≤# κ := by
    apply transfinite_induction
      (P := fun β ↦ β ≤# κ → constructibleHierarchy β ≤# κ) (by definability)
    intro β ih hβ
    by_cases hz : β.val = 0
    · rw [hz,constructibleHierarchy_zero]
      exact cardLE_of_subset (empty_subset _)
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ,he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he,constructibleHierarchy_succ ho]
      exact hAC.definablePowerSet_cardLE_of_bound hκ hω
        (ih ⟨γ,ho⟩ (Ordinal.lt_def.mpr hg)
          ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ))
    · have hl : IsLimitOrdinal β.val := ⟨β.ordinal,hz,hs⟩
      obtain ⟨f,hf,hgraph⟩ := graph_exists_mem_function_of_definableFunction β.val
        (℘ (constructibleHierarchy β.val)) constructibleHierarchy
        constructibleHierarchy.definable (fun _ hg ↦
          mem_power_iff.mpr (constructibleHierarchy_subset_of_mem β.ordinal hg))
      have hUnion : constructibleHierarchy β.val ⊆ ⋃ˢ range f := by
        intro x hx
        obtain ⟨γ,hg,hxγ⟩ := (mem_constructibleHierarchy_limit hl).mp hx
        exact mem_sUnion_iff.mpr ⟨_,mem_range_iff.mpr ⟨_,(hgraph _ hg _).mpr rfl⟩,hxγ⟩
      apply (cardLE_of_subset hUnion).trans
      apply hAC.sUnion_cardLE_of_bound hκ hω ((hAC.range_cardLE hf).trans hβ)
      intro Y hY
      obtain ⟨γ,hγY⟩ := mem_range_iff.mp hY
      have hg := (mem_of_mem_functions hf hγY).1
      rw [(hgraph _ hg _).mp hγY]
      exact ih ⟨γ,β.ordinal.of_mem hg⟩ (Ordinal.lt_def.mpr hg)
        ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ)
  exact hall ⟨α,hα⟩ hακ

/-- An infinite ordinal and its constructible stage are equipollent, even
when the ordinal is not initial. -/
theorem HasChoice.constructibleHierarchy_cardEQ_of_isOrdinal (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ α) : constructibleHierarchy α ≋ α := by
  have he := card_cardEQ_of_isOrdinal hα
  exact ⟨(hAC.constructibleHierarchy_cardLE_of_bound hα (card_isCardinal_of_isOrdinal hα)
    (subset_card_of_isCardinal_of_subset isCardinal_ω hα hω) he.ge).trans he.le,
    cardLE_of_subset (ordinal_subset_constructibleHierarchy hα)⟩

/-- In particular, the κth constructible stage has exactly κ elements for
every infinite cardinal κ. The reverse injection is inclusion of its ordinals. -/
theorem HasChoice.constructibleHierarchy_cardEQ (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    constructibleHierarchy κ ≋ κ :=
  hAC.constructibleHierarchy_cardEQ_of_isOrdinal hκ.1 hω

end LO.FirstOrder.SetTheory
