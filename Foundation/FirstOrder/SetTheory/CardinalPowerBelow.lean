module

public import Foundation.FirstOrder.SetTheory.CardinalSubsets
public import Foundation.FirstOrder.SetTheory.CardinalSum

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Strict-bound powers and small subsets

`cardinalPowerBelow X K` is the supremum of `card (X ^ μ)` for cardinals
`μ ∈ K`. Its definition is available in ZF, but the cardinal representatives
have their intended meaning only when the powers are well-orderable.
The specification and comparison theorems below explicitly assume AC.

`subsetsBelowCardinality X K` uses equinumerosity, not the default branch of
`card`, to describe subsets of cardinality strictly below a cardinal `K`.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def subsetsBelowCardinality (X K : V) : V :=
  {A ∈ ℘ X ; ∃ μ ∈ K, IsCardinal μ ∧ A ≋ μ}

instance subsetsBelowCardinality.definable : ℒₛₑₜ-function₂[V] subsetsBelowCardinality := by
  show ℒₛₑₜ-relation₃[V] (fun S X K ↦ S = subsetsBelowCardinality X K)
  have hEq : (fun S X K : V ↦ S = subsetsBelowCardinality X K) =
      (fun S X K ↦ ∀ A, A ∈ S ↔ A ⊆ X ∧ ∃ μ ∈ K, IsCardinal μ ∧ A ≋ μ) := by
    funext S X K
    apply propext
    simp only [subsetsBelowCardinality, mem_ext_iff, mem_sep_iff, mem_power_iff]
  rw [hEq]
  definability

@[simp] lemma mem_subsetsBelowCardinality {A X K : V} :
    A ∈ subsetsBelowCardinality X K ↔ A ⊆ X ∧ ∃ μ ∈ K, IsCardinal μ ∧ A ≋ μ := by
  simp [subsetsBelowCardinality]

lemma subsetsOfCardinality_subset_below {X K μ : V} (hμ : IsCardinal μ) (hμK : μ ∈ K) :
    subsetsOfCardinality X μ ⊆ subsetsBelowCardinality X K := by
  intro A hA
  have h := mem_subsetsOfCardinality.mp hA
  exact mem_subsetsBelowCardinality.mpr ⟨h.1, μ, hμK, hμ, h.2⟩

/-- Extending functions by one fixed value proves exponent monotonicity in ZF. -/
lemma function_cardLE_of_domain_subset {X A B : V} (hX : IsNonempty X) (hAB : A ⊆ B) :
    X ^ A ≤# X ^ B := by
  rcases hX with ⟨x₀, hx₀⟩
  let E : V → V := fun f ↦ f ∪ ((B \ A) ×ˢ ({x₀} : V))
  have hE : ∀ f ∈ X ^ A, E f ∈ X ^ B := by
    intro f hf
    apply mem_function.intro
    · intro p hp
      rcases mem_union_iff.mp hp with hp | hp
      · exact prod_subset_prod_of_subset hAB (subset_refl X) p (subset_prod_of_mem_function hf p hp)
      · rcases mem_prod_iff.mp hp with ⟨b, hb, x, hx, rfl⟩
        exact kpair_mem_iff.mpr ⟨(mem_sdiff_iff.mp hb).1, (mem_singleton_iff.mp hx).symm ▸ hx₀⟩
    · intro b hb
      by_cases hbA : b ∈ A
      · rcases exists_unique_of_mem_function hf b hbA with ⟨x, hx, hUnique⟩
        refine ⟨x, mem_union_iff.mpr (Or.inl hx), ?_⟩
        intro y hy
        rcases mem_union_iff.mp hy with hy | hy
        · exact hUnique y hy
        · exact ((mem_sdiff_iff.mp (kpair_mem_iff.mp hy).1).2 hbA).elim
      · refine ⟨x₀, mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr ⟨mem_sdiff_iff.mpr ⟨hb, hbA⟩, by simp⟩)), ?_⟩
        intro y hy
        rcases mem_union_iff.mp hy with hy | hy
        · exact (hbA (mem_of_mem_functions hf hy).1).elim
        · exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2
  rcases graph_exists_mem_function_of_definableFunction (X ^ A) (X ^ B) E
    (by dsimp [E]; definability) hE with ⟨e, he, hGraph⟩
  refine ⟨e, he, ?_⟩
  intro f g p hfp hgp
  have hf := (mem_of_mem_functions he hfp).1
  have hg := (mem_of_mem_functions he hgp).1
  have hEq := ((hGraph f hf p).mp hfp).symm.trans ((hGraph g hg p).mp hgp)
  apply function_ext hf hg
  intro a ha x _hx hax
  have hp : ⟨a, x⟩ₖ ∈ E g := hEq ▸ mem_union_iff.mpr (Or.inl hax)
  rcases mem_union_iff.mp hp with hp | hp
  · exact hp
  · exact ((mem_sdiff_iff.mp (kpair_mem_iff.mp hp).1).2 ha).elim

/-- Constant functions on the singleton give the base-to-power injection. -/
lemma base_cardLE_function_one (X : V) : X ≤# X ^ (1 : V) := by
  have hValues : ∀ x ∈ X, (1 : V) ×ˢ ({x} : V) ∈ X ^ (1 : V) := by
    intro x hx
    apply mem_function.intro
    · exact prod_subset_prod_of_subset (subset_refl _) (by simpa)
    · intro a ha
      refine ⟨x, kpair_mem_iff.mpr ⟨ha, by simp⟩, ?_⟩
      intro y hy
      exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2
  rcases graph_exists_mem_function_of_definableFunction X (X ^ (1 : V))
    (fun x ↦ (1 : V) ×ˢ ({x} : V)) (by definability) hValues with ⟨f, hf, hGraph⟩
  refine ⟨f, hf, ?_⟩
  intro x y p hxp hyp
  have hEq := ((hGraph x (mem_of_mem_functions hf hxp).1 p).mp hxp).symm.trans
    ((hGraph y (mem_of_mem_functions hf hyp).1 p).mp hyp)
  have hp : ⟨(0 : V), x⟩ₖ ∈ (1 : V) ×ˢ ({y} : V) := hEq ▸ (by simp)
  exact mem_singleton_iff.mp (kpair_mem_iff.mp hp).2

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

noncomputable def cardinalPowerSpectrum (X K : V) : V :=
  repl {μ ∈ K ; IsCardinal μ} (fun μ ν ↦ ν = card (X ^ μ))
    (by definability) (fun μ ↦ ⟨card (X ^ μ), rfl, fun _ h ↦ h⟩)

@[simp] lemma mem_cardinalPowerSpectrum {X K ν : V} :
    ν ∈ cardinalPowerSpectrum X K ↔ ∃ μ ∈ K, IsCardinal μ ∧ ν = card (X ^ μ) := by
  simp only [cardinalPowerSpectrum, mem_repl_iff, mem_sep_iff]
  aesop

instance cardinalPowerSpectrum.definable : ℒₛₑₜ-function₂[V] cardinalPowerSpectrum := by
  show ℒₛₑₜ-relation₃[V] (fun S X K ↦ S = cardinalPowerSpectrum X K)
  have hEq : (fun S X K : V ↦ S = cardinalPowerSpectrum X K) =
      (fun S X K ↦ ∀ ν, ν ∈ S ↔ ∃ μ ∈ K, IsCardinal μ ∧ ν = card (X ^ μ)) := by
    funext S X K
    apply propext
    simp only [mem_ext_iff, mem_cardinalPowerSpectrum]
  rw [hEq]
  definability

noncomputable def cardinalPowerBelow (X K : V) : V := ⋃ˢ cardinalPowerSpectrum X K

instance cardinalPowerBelow.definable : ℒₛₑₜ-function₂[V] cardinalPowerBelow := by
  unfold cardinalPowerBelow
  definability

lemma power_subset_cardinalPowerBelow {X K μ : V} (hμ : IsCardinal μ) (hμK : μ ∈ K) :
    card (X ^ μ) ⊆ cardinalPowerBelow X K :=
  subset_sUnion_of_mem (mem_cardinalPowerSpectrum.mpr ⟨μ, hμK, hμ, rfl⟩)

lemma cardinalPowerBelow_subset {X K B : V}
    (hBound : ∀ μ ∈ K, IsCardinal μ → card (X ^ μ) ⊆ B) : cardinalPowerBelow X K ⊆ B := by
  intro x hx
  rcases mem_sUnion_iff.mp hx with ⟨ν, hν, hxν⟩
  rcases mem_cardinalPowerSpectrum.mp hν with ⟨μ, hμK, hμ, rfl⟩
  exact hBound μ hμK hμ x hxν

lemma HasChoice.card_mono (hAC : HasChoice V) {A B : V} (hAB : A ≤# B) : card A ⊆ card B :=
  (cardLE_iff_subset_of_isCardinal (hAC.card_spec A).1 (hAC.card_spec B).1).mp
    ((hAC.card_spec A).2.le.trans (hAB.trans (hAC.card_spec B).2.ge))

lemma HasChoice.cardinalPowerBelow_isCardinal (hAC : HasChoice V) (X K : V) :
    IsCardinal (cardinalPowerBelow X K) := by
  apply isCardinal_sUnion
  intro ν hν
  rcases mem_cardinalPowerSpectrum.mp hν with ⟨μ, _hμK, _hμ, rfl⟩
  exact (hAC.card_spec _).1

/-- The strict supremum at a successor cardinal has a largest term.
The nonempty-base hypothesis excludes the exceptional behavior of `0^0`. -/
theorem HasChoice.cardinalPowerBelow_hartogs (hAC : HasChoice V) {X μ : V}
    (hX : IsNonempty X) (hμ : IsCardinal μ) :
    cardinalPowerBelow X (hartogs μ) = card (X ^ μ) := by
  apply subset_antisymm
  · apply cardinalPowerBelow_subset
    intro ν hνH hν
    have hνμ : ν ⊆ μ := (cardLE_iff_subset_of_isCardinal hν hμ).mp (cardLE_of_mem_hartogs hνH)
    exact hAC.card_mono (function_cardLE_of_domain_subset hX hνμ)
  · exact power_subset_cardinalPowerBelow hμ (hartogs_least_cardinal_above_of_isCardinal hμ).2.1

lemma HasChoice.cardinalPowerBelow_congr (hAC : HasChoice V) {X Y : V}
    (hXY : X ≋ Y) (K : V) : cardinalPowerBelow X K = cardinalPowerBelow Y K := by
  apply subset_antisymm
  · apply cardinalPowerBelow_subset
    intro μ hμK hμ
    exact subset_trans (hAC.card_mono (hXY.le.function_base μ)) (power_subset_cardinalPowerBelow hμ hμK)
  · apply cardinalPowerBelow_subset
    intro μ hμK hμ
    exact subset_trans (hAC.card_mono (hXY.ge.function_base μ)) (power_subset_cardinalPowerBelow hμ hμK)

lemma HasChoice.omega_subset_card_of_infinite (hAC : HasChoice V) {X : V} (hInf : ¬ IsFinite X) :
    (ω : V) ⊆ card X := by
  have hC := hAC.card_spec X
  letI : IsOrdinal (card X) := hC.1.1
  rcases IsOrdinal.mem_trichotomy (α := card X) (β := (ω : V)) with hFin | hEq | hPos
  · exact (hInf ⟨card X, hFin, hC.2.symm⟩).elim
  · rw [hEq]
  · exact hC.1.1.transitive _ hPos

/-- A subset smaller than a cardinal is well-orderable already in ZF.
Thus the equinumerosity-based definition is exactly strict cardinal inequality. -/
lemma mem_subsetsBelowCardinality_iff_of_isCardinal {A X K : V}
    (hK : IsCardinal K) : A ∈ subsetsBelowCardinality X K ↔ A ⊆ X ∧ A <# K := by
  rw [mem_subsetsBelowCardinality]
  constructor
  · rintro ⟨hAX, μ, hμK, hμ, hAμ⟩
    refine ⟨hAX, hAμ.le.trans (cardLE_of_subset (hK.1.transitive _ hμK)), ?_⟩
    intro hKA
    have hKμ := (cardLE_iff_subset_of_isCardinal hK hμ).mp (hKA.trans hAμ.le)
    exact mem_irrefl μ (hKμ μ hμK)
  · rintro ⟨hAX, hAK, hNo⟩
    have hC := card_spec (exists_isCardinal_cardEQ_of_cardLE hAK ⟨K, hK, CardEQ.refl K⟩)
    have hSub := (cardLE_iff_subset_of_isCardinal hC.1 hK).mp (hC.2.le.trans hAK)
    letI : IsOrdinal (card A) := hC.1.1
    letI : IsOrdinal K := hK.1
    have hMem : card A ∈ K := by
      rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
      · exact (hNo (hEq ▸ hC.2.le)).elim
      · exact hMem
    exact ⟨hAX, card A, hMem, hC.1, hC.2.symm⟩

/-- Lower bound obtained from every fixed-size layer. -/
lemma HasChoice.cardinalPowerBelow_subset_card_subsetsBelow (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hKX : K ≤# X) :
    cardinalPowerBelow X K ⊆ card (subsetsBelowCardinality X K) := by
  apply cardinalPowerBelow_subset
  intro μ hμK hμ
  have hμX := (cardLE_of_subset (hK.1.transitive _ hμK)).trans hKX
  exact hAC.card_mono ((hAC.subsetsOfCardinality_cardEQ_function hInf hμX).ge.trans
    (cardLE_of_subset (subsetsOfCardinality_subset_below hμ hμK)))

/-- Upper bound: collect the exact-size layers, bound their number by `K`,
and apply the cardinal union/product bound. No maximum exponent is needed. -/
lemma HasChoice.subsetsBelow_cardLE_cardinalPowerBelow (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    subsetsBelowCardinality X K ≤# cardinalPowerBelow X K := by
  let L : V := {μ ∈ K ; IsCardinal μ}
  rcases replacement_graph_exists_on_of_definableFunction L (subsetsOfCardinality X)
    (by definability) with ⟨f, hf, hDom, hGraph⟩
  have hFun := family_mem_function hf hDom
  have hRange : ∀ A, A ∈ range f ↔ ∃ μ ∈ K, IsCardinal μ ∧ A = subsetsOfCardinality X μ := by
    intro A
    constructor
    · intro hA
      rcases mem_range_iff.mp hA with ⟨μ, hμA⟩
      have hμL : μ ∈ L := by simpa [hDom] using mem_domain_of_kpair_mem hμA
      have hμ := mem_sep_iff.mp hμL
      exact ⟨μ, hμ.1, hμ.2, (hGraph μ hμL A).mp hμA⟩
    · rintro ⟨μ, hμK, hμ, rfl⟩
      exact mem_range_of_kpair_mem ((hGraph μ (mem_sep_iff.mpr ⟨hμK, hμ⟩) _).mpr rfl)
  have hUnion : ⋃ˢ range f = subsetsBelowCardinality X K := by
    ext A
    simp only [mem_sUnion_iff, hRange, mem_subsetsBelowCardinality]
    constructor
    · rintro ⟨B, ⟨μ, hμK, hμ, rfl⟩, hA⟩
      have h := mem_subsetsOfCardinality.mp hA
      exact ⟨h.1, μ, hμK, hμ, h.2⟩
    · rintro ⟨hAX, μ, hμK, hμ, hAμ⟩
      exact ⟨subsetsOfCardinality X μ, ⟨μ, hμK, hμ, rfl⟩, mem_subsetsOfCardinality.mpr ⟨hAX, hAμ⟩⟩
  have hXS : X ≤# cardinalPowerBelow X K :=
    (base_cardLE_function_one X).trans ((hAC.card_spec _).2.ge.trans
      (cardLE_of_subset (power_subset_cardinalPowerBelow (isCardinal_of_mem_ω one_mem_ω) hOne)))
  have hS := hAC.cardinalPowerBelow_isCardinal X K
  have hωS : (ω : V) ⊆ cardinalPowerBelow X K := subset_trans
    (hAC.omega_subset_card_of_infinite hInf)
    ((cardLE_iff_subset_of_isCardinal (hAC.card_spec X).1 hS).mp ((hAC.card_spec X).2.le.trans hXS))
  rw [← hUnion]
  apply hAC.sUnion_cardLE_of_bound hS hωS
  · exact ((hAC.range_cardLE hFun).trans (cardLE_of_subset (show L ⊆ K from sep_subset))).trans
      (hKX.trans hXS)
  · intro A hA
    rcases (hRange A).mp hA with ⟨μ, hμK, hμ, rfl⟩
    exact (hAC.subsetsOfCardinality_cardLE_function X μ).trans ((hAC.card_spec _).2.ge.trans
      (cardLE_of_subset (power_subset_cardinalPowerBelow hμ hμK)))

/-- For infinite `X` and `2 ≤ K ≤ |X|`, the small-subset family has size
`|X| ^ < K`. The upper bound on `K` and infinitude of `X` are essential
to this formulation; it is not asserted for arbitrary finite bases. -/
theorem HasChoice.card_subsetsBelowCardinality (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    card (subsetsBelowCardinality X K) = cardinalPowerBelow (card X) K := by
  rw [hAC.cardinalPowerBelow_congr (hAC.card_spec X).2 K]
  apply subset_antisymm
  · exact (cardLE_iff_subset_of_isCardinal (hAC.card_spec _).1
      (hAC.cardinalPowerBelow_isCardinal X K)).mp
      ((hAC.card_spec _).2.le.trans (hAC.subsetsBelow_cardLE_cardinalPowerBelow hInf hOne hKX))
  · exact hAC.cardinalPowerBelow_subset_card_subsetsBelow hInf hK hKX

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma subsetsBelowCardinality_empty (X : V) : subsetsBelowCardinality X ∅ = ∅ := by
  ext A
  simp

@[simp] lemma cardinalPowerBelow_empty (X : V) : cardinalPowerBelow X ∅ = ∅ := by
  ext x
  simp [cardinalPowerBelow, mem_sUnion_iff]

theorem HasChoice.subsetsBelowCardinality_cardEQ (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    subsetsBelowCardinality X K ≋ cardinalPowerBelow (card X) K := by
  rw [← hAC.card_subsetsBelowCardinality hInf hK hOne hKX]
  exact (hAC.card_spec _).2.symm

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem cardinalPowerBelow_hartogs_of_choice {X μ : V} (hX : IsNonempty X) (hμ : IsCardinal μ) :
    cardinalPowerBelow X (hartogs μ) = card (X ^ μ) :=
  (models_AC_iff.mp inferInstance).cardinalPowerBelow_hartogs hX hμ

theorem card_subsetsBelowCardinality_of_choice {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    card (subsetsBelowCardinality X K) = cardinalPowerBelow (card X) K :=
  (models_AC_iff.mp inferInstance).card_subsetsBelowCardinality hInf hK hOne hKX

/-- The usual infinite-bound formulation; `K ≤# X` already forces `X` infinite. -/
theorem card_subsetsBelowCardinality_of_infinite_bound {X K : V}
    (hK : IsCardinal K) (hωK : (ω : V) ⊆ K) (hKX : K ≤# X) :
    card (subsetsBelowCardinality X K) = cardinalPowerBelow (card X) K :=
  card_subsetsBelowCardinality_of_choice
    (fun hFin ↦ hFin.not_cardLE_of_omega_subset hωK hKX) hK (hωK _ one_mem_ω) hKX

end ZFC
end ZF
end LO.FirstOrder.SetTheory
