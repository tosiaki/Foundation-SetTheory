module

public import Foundation.FirstOrder.SetTheory.SuslinInfiniteAntichain

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The nodes of a specified level above a given node, in the reflexive order. -/
noncomputable def treeLevelAbove (R T x α : V) : V := treeUpperCone R T x ∩ treeLevel R T α

instance treeLevelAbove.definable : ℒₛₑₜ-function₄[V] treeLevelAbove := by
  unfold treeLevelAbove
  definability

@[simp] lemma mem_treeLevelAbove {R T x α y : V} :
    y ∈ treeLevelAbove R T x α ↔ y ∈ T ∧ ⟨x,y⟩ₖ ∈ R ∧ treeNodeHeight R T y = α := by
  simp only [treeLevelAbove,mem_inter_iff,mem_treeUpperCone,mem_treeLevel]
  tauto

instance treeLevelAbove.fixed_definable (R T : V) : ℒₛₑₜ-function₂[V] (treeLevelAbove R T) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A x α ↦ ∀ y,
    y ∈ A ↔ y ∈ T ∧ ⟨x,y⟩ₖ ∈ R ∧ treeNodeHeight R T y = α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeLevelAbove R T (v 1) (v 2) ↔ _
  simp only [mem_ext_iff,mem_treeLevelAbove]

/-- Distinct members of an antichain remain distinct after extension to one level. -/
theorem IsSetTree.antichain_cardLE_levelAbove {R T x A β : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hx : x ∈ T)
    (hA : IsTreeAntichain R T A) (hAbove : A ⊆ treeUpperCone R T x)
    (hβ : β ∈ treeHeightSpectrum R T) (hlt : ∀ a ∈ A, treeNodeHeight R T a ∈ β) :
    A ≤# treeLevelAbove R T x β := by
  obtain ⟨f,hf,hs⟩ := hAC.select_definable_relation A (treeLevelAbove R T x β)
    (fun a y ↦ a ∈ treePredecessors R T y) (by definability) (by
      intro a ha
      obtain ⟨y,hy,hay⟩ := hext a (hA.1 _ ha) β hβ (hlt a ha)
      have hy' := mem_treeLevel.mp hy
      have hxa := (mem_treeUpperCone.mp (hAbove _ ha)).2
      exact ⟨y,mem_treeLevelAbove.mpr ⟨hy'.1,
        h.1.2.2.2 x hx a (hA.1 _ ha) y hy'.1 hxa (mem_treePredecessors.mp hay).2.1,hy'.2⟩,hay⟩)
  refine ⟨f,hf,?_⟩
  intro a b y hay hby
  have ha := (mem_of_mem_functions hf hay).1
  have hb := (mem_of_mem_functions hf hby).1
  have hy := (mem_treeLevelAbove.mp (mem_of_mem_functions hf hay).2).1
  have haP := hs a ha
  have hbP := hs b hb
  rw [value_eq_of_kpair_mem hf hay] at haP
  rw [value_eq_of_kpair_mem hf hby] at hbP
  by_contra hne
  have hn := hA.2 a ha b hb hne
  exact ((h.predecessors_chain hy).2 a haP b hbP).elim hn.1 hn.2

/-- Every node eventually has infinitely many extensions on every sufficiently
high level. No immediate splitting has been imposed yet. -/
theorem IsSuslinTree.eventually_infinite_levelAbove {R T x : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hx : x ∈ T) :
    ∃ β ∈ hartogs (ω : V), treeNodeHeight R T x ∈ β ∧
      ∀ γ ∈ hartogs (ω : V), β ⊆ γ → (ω : V) ≤# treeLevelAbove R T x γ := by
  obtain ⟨A,hA,hSize,hAnti⟩ := h.exists_omega_antichain hAC
    (fun _ hy ↦ (mem_treeUpperCone.mp hy).1)
    (h.upperCone_uncountable_of_levelExtensions hAC hext hx)
  have hAx : insert x A ⊆ T := by
    intro y hy
    rcases mem_insert.mp hy with he | hyA
    · exact he.symm ▸ hx
    · exact hAnti.1 _ hyA
  have hCount : insert x A ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((IsFinite.singleton x).cardLE_of_omega_subset (subset_refl _)) hSize.le
  obtain ⟨δ,hδ,hδc,hBound⟩ := h.countable_height_bound hAC hAx hCount
  letI : IsOrdinal δ := hδ
  have hβκ := (IsOrdinal.succ (α := δ)).mem_hartogs_of_cardLE (hAC.succ_countable hδc)
  have hBelow (a : V) (ha : a ∈ insert x A) : treeNodeHeight R T a ∈ succ δ := by
    letI : IsOrdinal (treeNodeHeight R T a) := (h.1.nodeHeight_spec (hAx _ ha)).1
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (hBound a ha))
  refine ⟨succ δ,hβκ,hBelow x (by simp),?_⟩
  intro γ hγκ hβγ
  have hSpec : γ ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hγκ
  exact hSize.ge.trans (h.1.antichain_cardLE_levelAbove hAC hext hx hAnti hA hSpec
    (fun a ha ↦ hβγ _ (hBelow a (mem_insert.mpr (Or.inr ha)))))

/-- A countable level has one common bound for infinite branching at all its nodes. -/
theorem IsSuslinTree.uniform_infinite_levelAbove {R T α : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hα : α ∈ hartogs (ω : V)) :
    ∃ β ∈ hartogs (ω : V), α ∈ β ∧ ∀ x ∈ treeLevel R T α,
      ∀ γ ∈ hartogs (ω : V), β ⊆ γ → (ω : V) ≤# treeLevelAbove R T x γ := by
  let κ := hartogs (ω : V)
  obtain ⟨q,hq,hs⟩ := hAC.select_definable_relation (treeLevel R T α) κ
    (fun x β ↦ treeNodeHeight R T x ∈ β ∧ ∀ γ ∈ κ, β ⊆ γ →
      (ω : V) ≤# treeLevelAbove R T x γ) (by definability)
    (fun x hx ↦ h.eventually_infinite_levelAbove hAC hext (mem_treeLevel.mp hx).1)
  have hRange : range q ≤# (ω : V) := (hAC.range_cardLE hq).trans (h.countable_levels α)
  have hEach (β : V) (hβ : β ∈ range q) : β ∈ κ := range_subset_of_mem_function hq β hβ
  let δ := ⋃ˢ range q
  have hδ : IsOrdinal δ := IsOrdinal.sUnion (fun β hβ ↦ (hartogs_isOrdinal _).of_mem (hEach β hβ))
  have hδc : δ ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
    hRange (fun β hβ ↦ cardLE_of_mem_hartogs (hEach β hβ))
  let ε := δ ∪ α
  have hε : IsOrdinal ε := by
    letI : IsOrdinal δ := hδ
    letI : IsOrdinal α := (hartogs_isOrdinal _).of_mem hα
    rcases IsOrdinal.subset_or_supset δ α with hh | hh
    · have he : δ ∪ α = α := union_eq_iff_left.mpr hh
      simpa only [ε,he] using (inferInstance : IsOrdinal α)
    · have he : δ ∪ α = δ := union_eq_iff_right.mpr hh
      simpa only [ε,he] using (inferInstance : IsOrdinal δ)
  have hεc : ε ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
    hδc (cardLE_of_mem_hartogs hα)
  letI : IsOrdinal ε := hε
  have hβκ := (IsOrdinal.succ (α := ε)).mem_hartogs_of_cardLE (hAC.succ_countable hεc)
  have hαβ : α ∈ succ ε := by
    letI : IsOrdinal α := (hartogs_isOrdinal _).of_mem hα
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right δ α))
  refine ⟨succ ε,hβκ,hαβ,?_⟩
  intro x hx γ hγκ hβγ
  apply (hs x hx).2 γ hγκ
  apply subset_trans (subset_sUnion_of_mem (value_mem_range hq hx))
  apply subset_trans (subset_union_left δ α)
  exact subset_trans (fun z hz ↦ mem_succ_iff.mpr (Or.inr hz)) hβγ

end LO.FirstOrder.SetTheory
