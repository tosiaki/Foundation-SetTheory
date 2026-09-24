module

public import Foundation.FirstOrder.SetTheory.FiniteElementFunctionClub
public import Foundation.FirstOrder.SetTheory.SmallSubsetClubBasis
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-!
The countable-output stage of the element-valued club basis theorem.
Here `hartogs ω` is aleph_1, so small subsets may be finite or countably infinite.
The compression into a single element-valued function is developed in
`FiniteFunctionCompression` and completed in `FiniteElementFunctionClubBasis`:
on an infinite cardinal presentation, a singleton successor operation supplies
arbitrarily many padding points above each finite input, and a natural-number
pair code selects an initial finite input and an output index. Finite nonempty
ambient sets instead use an operation escaping every proper subset. The empty
ambient set cannot support an element-valued function on all finite subsets,
since ∅ is an input.
-/

/-- q assigns a sequence of outputs to each finite input. -/
def IsClosedUnderCountableFiniteFunctions (q a : V) : Prop :=
  ∀ s ∈ finiteSubsets a, ∀ n ∈ (ω : V), (q ‘ s) ‘ n ∈ a

instance IsClosedUnderCountableFiniteFunctions.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderCountableFiniteFunctions := by
  unfold IsClosedUnderCountableFiniteFunctions
  definability

noncomputable def countableFiniteFunctionClosedSets (q X κ : V) : V :=
  sep (subsetsBelowCardinality X κ)
    (fun a ↦ IsClosedUnderCountableFiniteFunctions q a) (by definability)

@[simp] theorem mem_countableFiniteFunctionClosedSets {q X κ a : V} :
    a ∈ countableFiniteFunctionClosedSets q X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderCountableFiniteFunctions q a := mem_sep_iff

instance countableFiniteFunctionClosedSets.definable :
    ℒₛₑₜ-function₃[V] countableFiniteFunctionClosedSets := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C q X κ ↦ ∀ a, a ∈ C ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderCountableFiniteFunctions q a) := by definability
  apply hd.of_iff
  intro v
  change v 0 = countableFiniteFunctionClosedSets (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_countableFiniteFunctionClosedSets]

/-- Enumerating the values of a set-valued finite function preserves closure. -/
theorem countableFiniteFunctionClosedSets_eq {q f X κ : V}
    (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X)))
    (hRange : ∀ s ∈ finiteSubsets X, range (q ‘ s) = f ‘ s) :
    countableFiniteFunctionClosedSets q X κ = finiteSubsetFunctionClosedSets f X κ := by
  apply mem_ext
  intro a
  simp only [mem_countableFiniteFunctionClosedSets, mem_finiteSubsetFunctionClosedSets]
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨ha, fun s hs x hx ↦ ?_⟩
    have hsX := finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs
    have he := range_subset_of_mem_function hq _ (value_mem_range hq hsX)
    obtain ⟨n, hnx⟩ := mem_range_iff.mp ((hRange s hsX).symm ▸ hx)
    exact value_eq_of_kpair_mem he hnx ▸ hc s hs n (mem_of_mem_functions he hnx).1
  · rintro ⟨ha, hc⟩
    refine ⟨ha, fun s hs n hn ↦ ?_⟩
    have hsX := finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs
    have he := range_subset_of_mem_function hq _ (value_mem_range hq hsX)
    exact hc s hs _ (hRange s hsX ▸ value_mem_range he hn)

/-- Simultaneous closure under countably many finitary operations is club. -/
theorem countableFiniteFunctionClosedSets_club (hAC : HasChoice V) {q X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X))) :
    IsClubInSmallSubsets (countableFiniteFunctionClosedSets q X κ) X κ := by
  have hωSmall : (ω : V) <# κ :=
    (cardLT_iff_mem_of_isCardinal isCardinal_ω hκ).mpr hω
  have hVal (s : V) (hs : s ∈ finiteSubsets X) :
      range (q ‘ s) ∈ subsetsBelowCardinality X κ := by
    have he := range_subset_of_mem_function hq _ (value_mem_range hq hs)
    have hle := hAC.range_cardLE he
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨range_subset_of_mem_function he, hle.trans hωSmall.1,
        fun h ↦ hωSmall.2 (h.trans hle)⟩
  obtain ⟨f, hf, hff⟩ := graph_exists_mem_function_of_definableFunction
    (finiteSubsets X) (subsetsBelowCardinality X κ) (fun s ↦ range (q ‘ s))
    (by definability) hVal
  have hRange (s : V) (hs : s ∈ finiteSubsets X) : range (q ‘ s) = f ‘ s :=
    (value_eq_of_kpair_mem hf ((hff s hs _).mpr rfl)).symm
  rw [countableFiniteFunctionClosedSets_eq hq hRange]
  exact finiteSubsetFunctionClosedSets_club hAC hκ hr hω hf

/-- Every club on P_{aleph_1}(X), for nonempty X, contains the closure club of
a countable collection of element-valued operations on finite subsets.
The values are chosen as enumerations of a monotone club-valued map. -/
theorem IsClubInSmallSubsets.exists_countable_finite_function_subclub
    (hAC : HasChoice V) {C X : V}
    (hC : IsClubInSmallSubsets C X (hartogs (ω : V))) (hX : IsNonempty X) :
    ∃ q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X)),
      countableFiniteFunctionClosedSets q X (hartogs (ω : V)) ⊆ C ∧
      IsClubInSmallSubsets (countableFiniteFunctionClosedSets q X (hartogs (ω : V)))
        X (hartogs (ω : V)) := by
  have hκ := hartogs_isCardinal (ω : V)
  have hr := hAC.hartogs_isRegular isCardinal_ω (subset_refl (ω : V))
  have hω : (ω : V) ∈ hartogs (ω : V) :=
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨f, hf, hCover, hMono⟩ := hC.exists_monotone_finite_map hAC hκ hr hω
  have hsX (s : V) (hs : s ∈ finiteSubsets X) : s ∪ {x₀} ∈ finiteSubsets X := by
    obtain ⟨hsSub, hsFin⟩ := mem_finiteSubsets.mp hs
    exact mem_finiteSubsets.mpr
      ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hsSub x)
        (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hx₀), hsFin.union (IsFinite.singleton x₀)⟩
  have hVal (s : V) (hs : s ∈ finiteSubsets X) : f ‘ (s ∪ {x₀}) ∈ C :=
    range_subset_of_mem_function hf _ (value_mem_range hf (hsX s hs))
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (finiteSubsets X) C
    (fun s ↦ f ‘ (s ∪ {x₀})) (by definability) hVal
  have hgv (s : V) (hs : s ∈ finiteSubsets X) : g ‘ s = f ‘ (s ∪ {x₀}) :=
    value_eq_of_kpair_mem hg ((hgg s hs _).mpr rfl)
  have hgCover (s : V) (hs : s ∈ finiteSubsets X) : s ⊆ g ‘ s := by
    rw [hgv s hs]
    exact subset_trans (subset_union_left _ _) (hCover _ (hsX s hs))
  have hgMono : ∀ s ∈ finiteSubsets X, ∀ t ∈ finiteSubsets X, s ⊆ t → g ‘ s ⊆ g ‘ t := by
    intro s hs t ht hst
    rw [hgv s hs, hgv t ht]
    apply hMono _ (hsX s hs) _ (hsX t ht)
    intro x hx
    exact (mem_union_iff.mp hx).elim (fun h ↦ mem_union_iff.mpr (Or.inl (hst x h)))
      (fun h ↦ mem_union_iff.mpr (Or.inr h))
  have hgp := mem_function_of_mem_function_of_subset hg hC.1.1
  have hTotal : ∀ s ∈ finiteSubsets X, ∃ e ∈ X ^ (ω : V), range e = g ‘ s := by
    intro s hs
    have hgs := range_subset_of_mem_function hgp _ (value_mem_range hgp hs)
    have hgsSmall := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hgs
    have hNonempty : IsNonempty (g ‘ s) := by
      rw [hgv s hs]
      exact ⟨x₀, hCover _ (hsX s hs) x₀ (mem_union_iff.mpr (Or.inr (by simp)))⟩
    obtain ⟨e, he, hRange⟩ := exists_surjection_of_cardLE hNonempty
      (hAC.cardLE_of_cardLT_hartogs hgsSmall.2)
    exact ⟨e, mem_function_of_mem_function_of_subset he hgsSmall.1, hRange⟩
  obtain ⟨q, hq, hRange⟩ := hAC.select_definable_relation (finiteSubsets X) (X ^ (ω : V))
    (fun s e ↦ range e = g ‘ s) (by definability) hTotal
  have he := countableFiniteFunctionClosedSets_eq (κ := hartogs (ω : V)) hq hRange
  refine ⟨q, hq, ?_, ?_⟩
  · rw [he]
    exact closedSets_subset_of_monotone_club_map hAC hκ hω hC.1 hg hgCover hgMono
  · rw [he]
    exact finiteSubsetFunctionClosedSets_club hAC hκ hr hω hgp

end LO.FirstOrder.SetTheory
