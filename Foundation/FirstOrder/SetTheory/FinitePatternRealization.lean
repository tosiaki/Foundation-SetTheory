module

public import Foundation.FirstOrder.SetTheory.FinitePartitionRelation
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A code is a triple (domain, avoidance set, pattern). Only correctly typed
patterns are included; using the whole ambient power set would lose the bound. -/
noncomputable def finitePatternCodes (D C r : V) : V :=
  {p ∈ D ×ˢ (D ×ˢ ℘ (subsetsOfCardinality (⋃ˢ D) r ×ˢ C)) ;
    kpair.π₂ (kpair.π₂ p) ∈ C ^ subsetsOfCardinality (kpair.π₁ p) r}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_finitePatternCodes {D C r A B t : V} :
    ⟨A,⟨B,t⟩ₖ⟩ₖ ∈ finitePatternCodes D C r ↔
      A ∈ D ∧ B ∈ D ∧ t ∈ C ^ subsetsOfCardinality A r := by
  simp only [finitePatternCodes,mem_sep_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair]
  constructor
  · rintro ⟨⟨hA,hB,_⟩,ht⟩
    exact ⟨hA,hB,ht⟩
  · rintro ⟨hA,hB,ht⟩
    refine ⟨⟨hA,hB,mem_power_iff.mpr ?_⟩,ht⟩
    exact subset_trans (subset_prod_of_mem_function ht)
      (prod_subset_prod_of_subset (subsetsOfCardinality_mono (subset_sUnion_of_mem hA)) (subset_refl C))

instance finitePatternCodes.definable : ℒₛₑₜ-function₃[V] finitePatternCodes := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Q D C r ↦ ∀ p, p ∈ Q ↔
      p ∈ D ×ˢ (D ×ˢ ℘ (subsetsOfCardinality (⋃ˢ D) r ×ˢ C)) ∧
      kpair.π₂ (kpair.π₂ p) ∈ C ^ subsetsOfCardinality (kpair.π₁ p) r) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finitePatternCodes (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,finitePatternCodes,mem_sep_iff]

/-- Cardinal bound for the dependent family of pattern codes. -/
theorem finitePatternCodes_cardLE (hAC : HasChoice V) {D C r ν : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hD : D ≤# ν)
    (hPatterns : ∀ A ∈ D, C ^ subsetsOfCardinality A r ≤# ν) :
    finitePatternCodes D C r ≤# ν := by
  let Q := finitePatternCodes D C r
  let F : V → V := fun A ↦ ({A} : V) ×ˢ (D ×ˢ (C ^ subsetsOfCardinality A r))
  have hFsub (A : V) (hA : A ∈ D) : F A ⊆ Q := by
    intro p hp
    obtain ⟨a,ha,q,hq,rfl⟩ := mem_prod_iff.mp hp
    have he := mem_singleton_iff.mp ha
    subst a
    obtain ⟨B,hB,t,ht,rfl⟩ := mem_prod_iff.mp hq
    exact mem_finitePatternCodes.mpr ⟨hA,hB,ht⟩
  obtain ⟨g,hg,hGraph⟩ := graph_exists_mem_function_of_definableFunction D (℘ Q) F
    (by unfold F; definability) (fun A hA ↦ mem_power_iff.mpr (hFsub A hA))
  have hv A (hA : A ∈ D) : g ‘ A = F A :=
    value_eq_of_kpair_mem hg ((hGraph A hA _).mpr rfl)
  have hEq : ⋃ˢ range g = Q := by
    apply subset_antisymm
    · intro p hp
      obtain ⟨Y,hY,hpY⟩ := mem_sUnion_iff.mp hp
      exact mem_power_iff.mp (range_subset_of_mem_function hg Y hY) p hpY
    · intro p hp
      obtain ⟨A,hA,q,hq,he⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
      obtain ⟨B,hB,t,_ht,heq⟩ := mem_prod_iff.mp hq
      subst p
      subst q
      have ht := (mem_finitePatternCodes.mp hp).2.2
      apply mem_sUnion_iff.mpr
      refine ⟨g ‘ A,value_mem_range hg hA,?_⟩
      rw [hv A hA]
      exact kpair_mem_iff.mpr ⟨by simp,kpair_mem_iff.mpr ⟨hB,ht⟩⟩
  change Q ≤# ν
  rw [← hEq]
  apply hAC.sUnion_cardLE_of_bound hν hων ((hAC.range_cardLE hg).trans hD)
  intro Y hY
  obtain ⟨A,hAY⟩ := mem_range_iff.mp hY
  have hA := (mem_of_mem_functions hg hAY).1
  rw [(hGraph A hA Y).mp hAY]
  have hOne : ({A} : V) ≤# ν := (cardLE_of_subset
    (show ({A} : V) ⊆ D from fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ hA)).trans hD
  have hSquare := (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le
  exact (hOne.prod ((hD.prod (hPatterns A hA)).trans hSquare)).trans hSquare

/-- A finite-subset pattern on a set of size at most κ has at most 2^κ
possibilities when the colors also have size at most κ. -/
theorem finitePatterns_cardLE_power (hAC : HasChoice V) {A C r κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hr : r ∈ (ω : V))
    (hA : A ≤# κ) (hC : C ≤# κ) : C ^ subsetsOfCardinality A r ≤# ℘ κ := by
  have hSub : subsetsOfCardinality κ r ⊆ finiteSubsets κ := by
    intro s hs
    have hh := mem_subsetsOfCardinality.mp hs
    exact mem_finiteSubsets.mpr ⟨hh.1,r,hr,hh.2⟩
  have hDomain : subsetsOfCardinality A r ≤# κ :=
    (hA.sizedSubsets r).trans ((cardLE_of_subset hSub).trans (hAC.finiteSubsets_cardEQ hκ hωκ).le)
  have hGraph : C ^ subsetsOfCardinality A r ⊆ ℘ (subsetsOfCardinality A r ×ˢ C) :=
    fun f hf ↦ mem_power_iff.mpr (subset_prod_of_mem_function hf)
  exact (cardLE_of_subset hGraph).trans
    (((hDomain.prod hC).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le).power)

/-- A witness realizes a code while avoiding both its domain and its forbidden set. -/
def RealizesFinitePattern (c r p x : V) : Prop :=
  x ∉ kpair.π₁ p ∧ x ∉ kpair.π₁ (kpair.π₂ p) ∧
    ∀ s ∈ subsetsOfCardinality (kpair.π₁ p) r,
      c ‘ (insert x s) = (kpair.π₂ (kpair.π₂ p)) ‘ s

instance RealizesFinitePattern.definable : ℒₛₑₜ-relation₄[V] RealizesFinitePattern := by
  unfold RealizesFinitePattern
  definability

/-- One enlargement step: cover every realizable pattern, with avoidance,
without increasing an infinite cardinal size bound. -/
theorem exists_finitePattern_enlargement (hAC : HasChoice V) {M X D C r c ν : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hMX : M ⊆ X) (hM : M ≤# ν)
    (hD : D ≤# ν) (hPatterns : ∀ A ∈ D, C ^ subsetsOfCardinality A r ≤# ν) :
    ∃ N, M ⊆ N ∧ N ⊆ X ∧ N ≤# ν ∧
      ∀ A ∈ D, ∀ B ∈ D, ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ x := by
  let Q := {p ∈ finitePatternCodes D C r ; ∃ z ∈ X, RealizesFinitePattern c r p z}
  obtain ⟨f,hf,hChoice⟩ := hAC.select_definable_relation Q X (RealizesFinitePattern c r)
    (by definability) (fun p hp ↦ (mem_sep_iff.mp hp).2)
  have hQ : Q ≤# ν := (cardLE_of_subset (show Q ⊆ finitePatternCodes D C r from sep_subset)).trans
    (finitePatternCodes_cardLE hAC hν hων hD hPatterns)
  refine ⟨M ∪ range f,subset_union_left _ _,?_,?_,?_⟩
  · intro x hx
    exact (mem_union_iff.mp hx).elim (hMX x) (range_subset_of_mem_function hf x)
  · exact hAC.union_cardLE_of_bound hν hων hM ((hAC.range_cardLE hf).trans hQ)
  · intro A hA B hB t ht hReal
    have hp : ⟨A,⟨B,t⟩ₖ⟩ₖ ∈ Q := mem_sep_iff.mpr ⟨mem_finitePatternCodes.mpr ⟨hA,hB,ht⟩,hReal⟩
    exact ⟨f ‘ ⟨A,⟨B,t⟩ₖ⟩ₖ,mem_union_iff.mpr (Or.inr (value_mem_range hf hp)),hChoice _ hp⟩

/-- The one-step construction with the concrete exponential pattern bound. -/
theorem exists_finitePattern_enlargement_of_small_domains (hAC : HasChoice V)
    {M X D C r c κ ν : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hPower : ℘ κ ≤# ν)
    (hMX : M ⊆ X) (hM : M ≤# ν) (hD : D ≤# ν)
    (hSmall : ∀ A ∈ D, A ≤# κ) (hC : C ≤# κ) (hr : r ∈ (ω : V)) :
    ∃ N, M ⊆ N ∧ N ⊆ X ∧ N ≤# ν ∧
      ∀ A ∈ D, ∀ B ∈ D, ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ x :=
  exists_finitePattern_enlargement hAC hν hων hMX hM hD
    (fun A hA ↦ (finitePatterns_cardLE_power hAC hκ hωκ hr (hSmall A hA) hC).trans hPower)

/-- There are at most 2^κ domains of size at most κ in an ambient set M
between κ⁺ and 2^κ. This includes the empty domain. -/
theorem smallDomains_cardLE_two_pow (hAC : HasChoice V) {M κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hTheta : hartogs κ ≤# M) (hM : M ≤# (2 : V) ^ κ) :
    subsetsBelowCardinality M (hartogs κ) ≤# (2 : V) ^ κ := by
  have hh := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωθ := subset_trans hωκ (hh.1.1.transitive _ hh.2.1)
  have hInf : ¬ IsFinite M := fun h ↦ h.not_cardLE_of_omega_subset (subset_refl (ω : V))
    ((cardLE_of_subset hωθ).trans hTheta)
  have hOne : (1 : V) ∈ hartogs κ := hωθ _ one_mem_ω
  have hNe : IsNonempty M := by
    obtain ⟨e,he,_⟩ := hTheta
    obtain ⟨x,hx,_⟩ := exists_of_mem_function he κ hh.2.1
    exact ⟨x,hx⟩
  have hBound := hAC.subsetsBelow_cardLE_cardinalPowerBelow hInf hOne hTheta
  rw [hAC.cardinalPowerBelow_hartogs hNe hκ] at hBound
  have hTwo : (2 : V) ≤# M := (cardLE_of_subset
    (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωθ)).trans hTheta
  exact hBound.trans ((hAC.card_spec (M ^ κ)).2.le.trans
    (function_cardEQ_two_pow_of_cardLE hκ hωκ hTwo hM).le)

/-- The actual successor enlargement used in the beth argument: all small
domains and avoidance sets are covered, and size is exactly 2^κ afterward. -/
theorem exists_finitePattern_enlargement_power (hAC : HasChoice V) {M X C r c κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hMX : M ⊆ X) (hSize : M ≋ ℘ κ)
    (hC : C ≤# κ) (hr : r ∈ (ω : V)) :
    ∃ N, M ⊆ N ∧ N ⊆ X ∧ N ≋ ℘ κ ∧
      ∀ A ∈ subsetsBelowCardinality M (hartogs κ),
      ∀ B ∈ subsetsBelowCardinality M (hartogs κ),
      ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ x := by
  have hν := hAC.card_spec (℘ κ)
  have hθν : hartogs κ ⊆ card (℘ κ) := hartogs_least κ _ hν.1.1
    (fun h ↦ (cardLT_power κ).2 (hν.2.ge.trans h))
  have hTheta : hartogs κ ≤# M := (cardLE_of_subset hθν).trans (hν.2.le.trans hSize.ge)
  have hωSize : (ω : V) ⊆ card (℘ κ) :=
    (cardLE_iff_subset_of_isCardinal isCardinal_ω hν.1).mp
      ((cardLE_of_subset hωκ).trans ((cardLT_power κ).1.trans hν.2.ge))
  have hD := (smallDomains_cardLE_two_pow hAC hκ hωκ hTheta
    (hSize.le.trans (two_pow_cardEQ_power κ).ge)).trans ((two_pow_cardEQ_power κ).le.trans hν.2.ge)
  have hSmall : ∀ A ∈ subsetsBelowCardinality M (hartogs κ), A ≤# κ := by
    intro A hA
    obtain ⟨_,μ,hμ,_,he⟩ := mem_subsetsBelowCardinality.mp hA
    exact he.le.trans (cardLE_of_mem_hartogs hμ)
  obtain ⟨N,hMN,hNX,hN,hReal⟩ := exists_finitePattern_enlargement_of_small_domains hAC hκ hωκ
    hν.1 hωSize hν.2.ge hMX (hSize.le.trans hν.2.ge) hD hSmall hC hr (c := c)
  exact ⟨N,hMN,hNX,⟨hN.trans hν.2.le,hSize.ge.trans (cardLE_of_subset hMN)⟩,hReal⟩

end LO.FirstOrder.SetTheory
