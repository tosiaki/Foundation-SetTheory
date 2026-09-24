module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClubFilter
public import Foundation.FirstOrder.SetTheory.SmallSubsetClubTails

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The diagonal intersection on P_κ(X): a belongs to D(x) for every x in a.
The empty subset is not removed; its diagonal condition is vacuous. -/
noncomputable def smallSubsetDiagonalIntersection (D X κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ ∀ x ∈ a, a ∈ D ‘ x) (by definability)

@[simp] theorem mem_smallSubsetDiagonalIntersection {a D X κ : V} :
    a ∈ smallSubsetDiagonalIntersection D X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∀ x ∈ a, a ∈ D ‘ x := mem_sep_iff

instance smallSubsetDiagonalIntersection.definable : ℒₛₑₜ-function₃[V] smallSubsetDiagonalIntersection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B D X κ ↦ ∀ a, a ∈ B ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∀ x ∈ a, a ∈ D ‘ x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetDiagonalIntersection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetDiagonalIntersection]

theorem smallSubsetDiagonalIntersection_empty_mem {D X κ : V}
    (hκ : IsOrdinal κ) (hω : (ω : V) ∈ κ) :
    ∅ ∈ smallSubsetDiagonalIntersection D X κ :=
  mem_smallSubsetDiagonalIntersection.mpr ⟨smallSubsets_empty_mem hω hκ,
    fun x hx ↦ (not_mem_empty hx).elim⟩

theorem smallSubsetDiagonalIntersection_closed (hAC : HasChoice V) {D X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hClosed : ∀ x ∈ X, IsClosedInSmallSubsets (D ‘ x) X κ) :
    IsClosedInSmallSubsets (smallSubsetDiagonalIntersection D X κ) X κ := by
  refine ⟨fun a ha ↦ (mem_smallSubsetDiagonalIntersection.mp ha).1, fun α hα hn f hf ↦ ?_⟩
  have hfP : IsSubsetIncreasingFunction f α (subsetsBelowCardinality X κ) :=
    ⟨mem_function_of_mem_function_of_subset hf.1
      (fun a ha ↦ (mem_smallSubsetDiagonalIntersection.mp ha).1), hf.2⟩
  have hb := (smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn f hfP
  refine mem_smallSubsetDiagonalIntersection.mpr ⟨hb, fun x hx ↦ ?_⟩
  have hxX := (mem_subsetsBelowCardinality.mp hb).1 x hx
  obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
  obtain ⟨n, hna⟩ := mem_range_iff.mp ha
  have hnα := (mem_of_mem_functions hf.1 hna).1
  have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf.1 hna).symm ▸ hxa
  apply (hClosed x hxX).union_mem_of_eventually_mem hκ.1 hα hf hnα
  intro i hi hni
  have hfi := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi)
  exact (mem_smallSubsetDiagonalIntersection.mp hfi).2 x
    (hf.mono (hκ.1.of_mem hα) hnα hi hni x hxn)

/-- A small a admits a common club extension for all the indices in a. -/
theorem exists_smallSubsetDiagonalExtension (hAC : HasChoice V) {D X κ a : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : D ∈ (℘ (subsetsBelowCardinality X κ)) ^ X)
    (hClubs : ∀ x ∈ X, IsClubInSmallSubsets (D ‘ x) X κ)
    (ha : a ∈ subsetsBelowCardinality X κ) :
    ∃ b ∈ subsetsBelowCardinality X κ, a ⊆ b ∧ ∀ x ∈ a, b ∈ D ‘ x := by
  have has := (hAC.mem_subsetsBelowCardinality_iff hκ).mp ha
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction a
    (℘ (subsetsBelowCardinality X κ)) (fun x ↦ D ‘ x) (by definability)
    (fun x hx ↦ range_subset_of_mem_function hD _ (value_mem_range hD (has.1 x hx)))
  have hgv (x : V) (hx : x ∈ a) : g ‘ x = D ‘ x :=
    value_eq_of_kpair_mem hg ((hgg x hx _).mpr rfl)
  have hRange : ∀ C ∈ range g, IsClubInSmallSubsets C X κ := by
    intro C hC
    obtain ⟨x, hxC⟩ := mem_range_iff.mp hC
    have hx := (mem_of_mem_functions hg hxC).1
    have he := (value_eq_of_kpair_mem hg hxC).symm.trans (hgv x hx)
    exact he.symm ▸ hClubs x (has.1 x hx)
  have hle := hAC.range_cardLE hg
  have hSmall : range g <# κ := ⟨hle.trans has.2.1, fun h ↦ has.2.2 (h.trans hle)⟩
  have hClub := smallSubsets_club_intersection hAC hκ hr hω hRange hSmall
  obtain ⟨b, hb, hab⟩ := hClub.2.2 a ha
  obtain ⟨hbP, hbAll⟩ := mem_intersectionWithin.mp hb
  refine ⟨b, hbP, hab, fun x hx ↦ ?_⟩
  exact hgv x hx ▸ hbAll _ (value_mem_range hg hx)

/-- Diagonal intersections of X-indexed clubs on P_κ(X) are club.
No lower bound on the cardinality of X is required. -/
theorem smallSubsetDiagonalIntersection_club (hAC : HasChoice V) {D X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : D ∈ (℘ (subsetsBelowCardinality X κ)) ^ X)
    (hClubs : ∀ x ∈ X, IsClubInSmallSubsets (D ‘ x) X κ) :
    IsClubInSmallSubsets (smallSubsetDiagonalIntersection D X κ) X κ := by
  have hClosed := smallSubsetDiagonalIntersection_closed hAC hκ hr hω (fun x hx ↦ (hClubs x hx).1)
  refine ⟨hClosed, hClosed.1, fun a ha ↦ ?_⟩
  let P := subsetsBelowCardinality X κ
  obtain ⟨q, hq, hqSpec⟩ := hAC.select_definable_relation P P
    (fun a b ↦ a ⊆ b ∧ ∀ x ∈ a, b ∈ D ‘ x) (by definability)
    (fun a ha ↦ exists_smallSubsetDiagonalExtension hAC hκ hr hω hD hClubs ha)
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (fun a ↦ q ‘ a)
    (by definability) ha (fun b hb ↦ range_subset_of_mem_function hq _ (value_mem_range hq hb))
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ P :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hStep (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) :=
    (hfs n hn).symm ▸ (hqSpec _ (hfn n hn)).1
  have hInc := subsetIncreasing_omega_of_successor hf hStep
  have hb : ⋃ˢ range f ∈ P := (smallSubsets_club_self hAC hκ hr hω).1.2
    ω hω (by intro he; exact not_mem_empty (he ▸ zero_mem_ω)) f hInc
  refine ⟨⋃ˢ range f, mem_smallSubsetDiagonalIntersection.mpr ⟨hb, fun x hx ↦ ?_⟩, ?_⟩
  · have hxX := (mem_subsetsBelowCardinality.mp hb).1 x hx
    obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnb⟩ := mem_range_iff.mp hb
    have hn := (mem_of_mem_functions hf hnb).1
    have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnb).symm ▸ hxb
    obtain ⟨g, hgInc, hgv, hEq⟩ := hInc.exists_successor_shift
    rw [← hEq]
    apply (hClubs x hxX).1.union_mem_of_eventually_mem hκ.1 hω hgInc hn
    intro i hi hni
    rw [hgv i hi, hfs i hi]
    exact (hqSpec _ (hfn i hi)).2 x (hInc.mono IsOrdinal.ω hn hi hni x hxn)
  · rw [← hf0]
    exact subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)

end LO.FirstOrder.SetTheory
