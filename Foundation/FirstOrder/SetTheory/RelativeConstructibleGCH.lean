module

public import Foundation.FirstOrder.SetTheory.RelativeConstructibleCondensation
public import Foundation.FirstOrder.SetTheory.RelativeConstructibleChoice
public import Foundation.FirstOrder.SetTheory.ConstructibleStageCardinality
public import Foundation.FirstOrder.SetTheory.GCH

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Stage Cardinalities and Eventual GCH in `L[A]`

This file proves:
1. Under Choice, `|L_α[A]| ≤ κ` whenever `|α| ≤ κ` (`κ` infinite cardinal), so `L_κ[A] ≋ κ`.
2. Under Choice, if `κ` is an infinite cardinal with `A ∈ L_κ[A]`, then every `X ⊆ κ` belonging
   to `L[A]` already lies in `L_β[A]` for some ordinal `β ∈ hartogs κ` (so `X ∈ L_{hartogs κ}[A]`).
3. Under `V = L[A]` (where Choice is derived from `V = L[A]`, not assumed), for every infinite
   cardinal `κ` with `A ∈ L_κ[A]`: `℘ κ ⊆ L_{hartogs κ}[A]`, `℘ κ ≋ hartogs κ`,
   `(2 : V) ^ κ ≋ hartogs κ`, `card (℘ κ) = hartogs κ`, and `card ((2 : V) ^ κ) = hartogs κ`.
4. Inside `RelativeConstructible V A` (in ambient pure `ZF`), there exists an infinite cardinal
   `λ₀` above which `2 ^ κ ≋ hartogs κ` (and `card (2 ^ κ) = hartogs κ`) for all cardinals
   `κ ⊇ λ₀`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Under Choice, `Def_A(M)` has cardinality at most an infinite cardinal `κ` whenever `M ≤# κ`. -/
theorem HasChoice.relativeDefinablePowerSet_cardLE_of_bound (hAC : HasChoice V)
    (A : V) {M κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hM : M ≤# κ) :
    relativeDefinablePowerSet A M ≤# κ := by
  have hUnion : M ∪ ({A ∩ M} : V) ≤# κ :=
    hAC.union_cardLE_of_bound hκ hω hM ((IsFinite.singleton (A ∩ M)).cardLE_of_omega_subset hω)
  exact (cardLE_of_subset sep_subset).trans (hAC.definablePowerSet_cardLE_of_bound hκ hω hUnion)

/-- Under Choice, an infinite cardinal bounding the cardinality of an ordinal `α` also bounds
the cardinality of the relative constructible stage `L_α[A]`. -/
theorem HasChoice.relativeConstructibleHierarchy_cardLE_of_bound (hAC : HasChoice V)
    (A : V) {α κ : V} (hα : IsOrdinal α) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hακ : α ≤# κ) : relativeConstructibleHierarchy A α ≤# κ := by
  have hall : ∀ β : Ordinal V, β.val ≤# κ → relativeConstructibleHierarchy A β.val ≤# κ := by
    apply transfinite_induction
      (P := fun β ↦ β ≤# κ → relativeConstructibleHierarchy A β ≤# κ) (by definability)
    intro β ih hβ
    by_cases hz : β.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero]
      exact cardLE_of_subset (empty_subset _)
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he, relativeConstructibleHierarchy_succ A ho]
      exact hAC.relativeDefinablePowerSet_cardLE_of_bound A hκ hω
        (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg)
          ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ))
    · have hl : IsLimitOrdinal β.val := ⟨β.ordinal, hz, hs⟩
      obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction β.val
        (℘ (relativeConstructibleHierarchy A β.val)) (relativeConstructibleHierarchy A)
        (by definability)
        (fun _ hg ↦ mem_power_iff.mpr (relativeConstructibleHierarchy_subset_of_mem A β.ordinal hg))
      have hUnion : relativeConstructibleHierarchy A β.val ⊆ ⋃ˢ range f := by
        intro x hx
        obtain ⟨γ, hg, hxγ⟩ := (mem_relativeConstructibleHierarchy_limit A hl).mp hx
        exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr ⟨_, (hgraph _ hg _).mpr rfl⟩, hxγ⟩
      apply (cardLE_of_subset hUnion).trans
      apply hAC.sUnion_cardLE_of_bound hκ hω ((hAC.range_cardLE hf).trans hβ)
      intro Y hY
      obtain ⟨γ, hγY⟩ := mem_range_iff.mp hY
      have hg := (mem_of_mem_functions hf hγY).1
      rw [(hgraph _ hg _).mp hγY]
      exact ih ⟨γ, β.ordinal.of_mem hg⟩ (Ordinal.lt_def.mpr hg)
        ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ)
  exact hall ⟨α, hα⟩ hακ

/-- Under Choice, every infinite ordinal `α` is equinumerous with `L_α[A]`. -/
theorem HasChoice.relativeConstructibleHierarchy_cardEQ_of_isOrdinal (hAC : HasChoice V)
    (A : V) {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ α) :
    relativeConstructibleHierarchy A α ≋ α := by
  have he := card_cardEQ_of_isOrdinal hα
  exact ⟨(hAC.relativeConstructibleHierarchy_cardLE_of_bound A hα
    (card_isCardinal_of_isOrdinal hα)
    (subset_card_of_isCardinal_of_subset isCardinal_ω hα hω) he.ge).trans he.le,
    cardLE_of_subset (ordinal_subset_relativeConstructibleHierarchy A hα)⟩

/-- Under Choice, `L_κ[A] ≋ κ` for every infinite cardinal `κ`. -/
theorem HasChoice.relativeConstructibleHierarchy_cardEQ (hAC : HasChoice V)
    (A : V) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    relativeConstructibleHierarchy A κ ≋ κ :=
  hAC.relativeConstructibleHierarchy_cardEQ_of_isOrdinal A hκ.1 hω

/-- **Condensation Capture Theorem for `L[A]`:**
Under Choice, if `κ` is an infinite cardinal with `A ∈ L_κ[A]`, then every subset `X ⊆ κ`
in `L[A]` already belongs to `L_β[A]` for some limit ordinal `β ∈ hartogs κ`. -/
theorem HasChoice.relativeConstructibleSubset_mem_stage_below_hartogs (hAC : HasChoice V)
    {A κ X : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hAκ : A ∈ relativeConstructibleHierarchy A κ)
    (hXκ : X ⊆ κ) (hX : IsRelativeConstructible A X) :
    ∃ β ∈ hartogs κ, IsLimitOrdinal β ∧ X ∈ relativeConstructibleHierarchy A β := by
  have hκLim : IsLimitOrdinal κ := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  obtain ⟨γ, hγκ, hAγ⟩ := (mem_relativeConstructibleHierarchy_limit A hκLim).mp hAκ
  have hγ : IsOrdinal γ := hκ.1.of_mem hγκ
  let T := relativeConstructibleHierarchy A γ
  have hTTrans : IsTransitive T := relativeConstructibleHierarchy_isTransitive A hγ
  have hAT : A ⊆ T := hTTrans.transitive A hAγ
  have hTκ : T ≤# κ :=
    hAC.relativeConstructibleHierarchy_cardLE_of_bound A hγ hκ hω
      (cardLE_of_subset (hκ.1.transitive γ hγκ))
  obtain ⟨α, hα, hXα⟩ := hX
  let δ := hartogs (κ ∪ α)
  have hδCard : IsCardinal δ := hartogs_isCardinal (κ ∪ α)
  have hκδ : κ ∈ δ := hκ.1.mem_hartogs_of_cardLE (cardLE_of_subset (subset_union_left κ α))
  have hαδ : α ∈ δ := hα.mem_hartogs_of_cardLE (cardLE_of_subset (subset_union_right κ α))
  have hωδ : (ω : V) ⊆ δ := subset_trans hω (hδCard.1.transitive κ hκδ)
  have hδLim : IsLimitOrdinal δ := isLimitOrdinal_of_isCardinal_of_ω_subset hδCard hωδ
  have hγδ : γ ∈ δ := hδCard.1.transitive κ hκδ γ hγκ
  let S := (κ ∪ T) ∪ ({X} : V)
  have hSδ : S ⊆ relativeConstructibleHierarchy A δ := by
    intro z hz
    rcases mem_union_iff.mp hz with hzKT | hzX
    · rcases mem_union_iff.mp hzKT with hzκ | hzT
      · exact ordinal_subset_relativeConstructibleHierarchy A hδCard.1 z
          (hδCard.1.transitive κ hκδ z hzκ)
      · exact relativeConstructibleHierarchy_subset_of_mem A hδCard.1 hγδ z hzT
    · rw [mem_singleton_iff.mp hzX]
      exact relativeConstructibleHierarchy_subset_of_mem A hδCard.1 hαδ X hXα
  have hSκ : S ≤# κ :=
    hAC.union_cardLE_of_bound hκ hω
      (hAC.union_cardLE_of_bound hκ hω (CardLE.refl κ) hTκ)
      ((IsFinite.singleton X).cardLE_of_omega_subset hω)
  obtain ⟨H, hSH, hHκ, hHElem⟩ := exists_small_predElementary_subset hAC hSδ hκ hω hSκ
  have hκH : κ ⊆ H := fun z hz ↦
    hSH z (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inl hz))))
  have hTH : T ⊆ H := fun z hz ↦
    hSH z (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inr hz))))
  have hXH : X ∈ H := hSH X (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
  obtain ⟨β, hβH, hβLim, hCollapseEq⟩ :=
    hHElem.exists_collapse_stage_mem_hartogs hδLim hHκ hTTrans hTH hAT
  refine ⟨β, hβH, hβLim, ?_⟩
  rw [← hCollapseEq]
  exact mem_setMembershipCollapse.mpr ⟨X, hXH,
    setMembershipCollapseMap_eq_self_of_subset_transitive hκ.1.toIsTransitive hκH hXH hXκ⟩

/-- Under `V = L[A]`, at every infinite cardinal `κ` with `A ∈ L_κ[A]`, every subset of `κ`
belongs to `L_β[A]` for some `β ∈ hartogs κ`, and hence `℘ κ ⊆ L_{hartogs κ}[A]`. -/
theorem power_subset_relativeConstructibleHierarchy_hartogs {A : V}
    (hVLA : ∀ x : V, IsRelativeConstructible A x) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hAκ : A ∈ relativeConstructibleHierarchy A κ) :
    ℘ κ ⊆ relativeConstructibleHierarchy A (hartogs κ) := by
  intro X hX
  obtain ⟨β, hβH, _, hXβ⟩ :=
    (hasChoice_of_relativeConstructible hVLA).relativeConstructibleSubset_mem_stage_below_hartogs
      hκ hω hAκ (mem_power_iff.mp hX) (hVLA X)
  exact relativeConstructibleHierarchy_subset_of_mem A (hartogs_isOrdinal κ) hβH X hXβ

/-- **Eventual GCH at `κ` under `V = L[A]`:**
If `V = L[A]` and `κ` is an infinite cardinal with `A ∈ L_κ[A]`, then `℘ κ ≋ hartogs κ`,
`(2 : V) ^ κ ≋ hartogs κ`, `card (℘ κ) = hartogs κ`, and `card ((2 : V) ^ κ) = hartogs κ`. -/
theorem eventual_gch_at_cardinal_of_relativeConstructible {A : V}
    (hVLA : ∀ x : V, IsRelativeConstructible A x) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hAκ : A ∈ relativeConstructibleHierarchy A κ) :
    ℘ κ ≋ hartogs κ ∧ (2 : V) ^ κ ≋ hartogs κ ∧
      card (℘ κ) = hartogs κ ∧ card ((2 : V) ^ κ) = hartogs κ := by
  let hAC := hasChoice_of_relativeConstructible hVLA
  have hH := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωH := subset_trans hω (hH.1.1.transitive _ hH.2.1)
  have hStage := hAC.relativeConstructibleHierarchy_cardEQ A hH.1 hωH
  have hPower := hAC.card_spec (℘ κ)
  have hPowEq : ℘ κ ≋ hartogs κ :=
    ⟨(cardLE_of_subset
        (power_subset_relativeConstructibleHierarchy_hartogs hVLA hκ hω hAκ)).trans hStage.le,
      (cardLE_of_subset (hartogs_least κ (card (℘ κ)) hPower.1.1 (fun h ↦
        (cardLT_power κ).2 (hPower.2.ge.trans h)))).trans hPower.2.le⟩
  have hTwoEq : (2 : V) ^ κ ≋ hartogs κ := (two_pow_cardEQ_power κ).trans hPowEq
  exact ⟨hPowEq, hTwoEq,
    card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) hPowEq,
    card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) hTwoEq⟩

/-- **Eventual GCH Threshold Theorem under `V = L[A]`:**
Under `V = L[A]`, there exists an infinite cardinal `κ₀` such that for every cardinal `κ ⊇ κ₀`,
`℘ κ ≋ hartogs κ`, `(2 : V) ^ κ ≋ hartogs κ`, and `card ((2 : V) ^ κ) = hartogs κ`. -/
theorem eventual_gch_of_relativeConstructible {A : V}
    (hVLA : ∀ x : V, IsRelativeConstructible A x) :
    ∃ κ₀ : V, IsCardinal κ₀ ∧ (ω : V) ⊆ κ₀ ∧
      ∀ κ : V, IsCardinal κ → κ₀ ⊆ κ →
        ℘ κ ≋ hartogs κ ∧ (2 : V) ^ κ ≋ hartogs κ ∧ card ((2 : V) ^ κ) = hartogs κ := by
  obtain ⟨α, hα, hAα⟩ := hVLA A
  let κ₀ := hartogs (α ∪ (ω : V))
  have hκ₀Card : IsCardinal κ₀ := hartogs_isCardinal (α ∪ (ω : V))
  have hωκ₀Mem : (ω : V) ∈ κ₀ :=
    IsOrdinal.ω.mem_hartogs_of_cardLE (cardLE_of_subset (subset_union_right α (ω : V)))
  have hωκ₀ : (ω : V) ⊆ κ₀ := hκ₀Card.1.transitive (ω : V) hωκ₀Mem
  have hακ₀ : α ∈ κ₀ :=
    hα.mem_hartogs_of_cardLE (cardLE_of_subset (subset_union_left α (ω : V)))
  refine ⟨κ₀, hκ₀Card, hωκ₀, fun κ hκ hκ₀κ ↦ ?_⟩
  have hAκ : A ∈ relativeConstructibleHierarchy A κ :=
    relativeConstructibleHierarchy_subset_of_mem A hκ.1 (hκ₀κ α hακ₀) A hAα
  obtain ⟨h1, h2, _, h4⟩ :=
    eventual_gch_at_cardinal_of_relativeConstructible hVLA hκ (subset_trans hωκ₀ hκ₀κ) hAκ
  exact ⟨h1, h2, h4⟩

section RelativeConstructibleModel
attribute [local instance] relativeConstructible_modelsZermelo relativeConstructible_modelsZF

/-- **Eventual GCH inside `L[A]`:**
In ambient pure `ZF` (without assuming AC), the relative constructible universe `L[A]`
satisfies that there exists an infinite cardinal `κ₀` above which `2 ^ κ = κ⁺`
(both as equinumerosity `℘ κ ≋ hartogs κ`, `2 ^ κ ≋ hartogs κ`, and as `card (2 ^ κ) = hartogs κ`). -/
theorem relativeConstructible_hasEventualGCH (A : V) :
    ∃ κ₀ : RelativeConstructible V A,
      IsCardinal κ₀ ∧ (ω : RelativeConstructible V A) ⊆ κ₀ ∧
      ∀ κ : RelativeConstructible V A, IsCardinal κ → κ₀ ⊆ κ →
        ℘ κ ≋ hartogs κ ∧ (2 : RelativeConstructible V A) ^ κ ≋ hartogs κ ∧
          card ((2 : RelativeConstructible V A) ^ κ) = hartogs κ :=
  eventual_gch_of_relativeConstructible (relativeConstructible_isInternallyRelativeConstructible A)

end RelativeConstructibleModel

end LO.FirstOrder.SetTheory
