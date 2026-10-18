module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A carrier-contained set is nowhere dense when every nonempty open set
admits a nonempty open refinement disjoint from it. -/
def IsNowhereDense (T A : V) : Prop :=
  A ⊆ Topology.space T ∧
    ∀ U ∈ Topology.topology T, IsNonempty U →
      ∃ W ∈ Topology.topology T, IsNonempty W ∧ W ⊆ U ∧ W ∩ A = ∅

instance IsNowhereDense.definable : ℒₛₑₜ-relation[V] IsNowhereDense := by
  unfold IsNowhereDense
  definability

/-- The internal family of all nowhere-dense subsets of a space. -/
noncomputable def nowhereDenseSets (T : V) : V :=
  {A ∈ ℘ (Topology.space T); IsNowhereDense T A}

@[simp] theorem mem_nowhereDenseSets {T A : V} :
    A ∈ nowhereDenseSets T ↔ IsNowhereDense T A := by
  simp only [nowhereDenseSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

instance nowhereDenseSets.definable : ℒₛₑₜ-function₁[V] nowhereDenseSets := by
  have hd : ℒₛₑₜ-relation[V] (fun z T ↦ ∀ A, A ∈ z ↔ IsNowhereDense T A) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = nowhereDenseSets (v 1) ↔ _
  simp only [mem_ext_iff, mem_nowhereDenseSets]

theorem IsNowhereDense.empty (T : V) : IsNowhereDense T (∅ : V) := by
  refine ⟨empty_subset _, ?_⟩
  intro U hU hNonempty
  exact ⟨U, hU, hNonempty, subset_refl U, inter_empty U⟩

theorem IsNowhereDense.mono {T A B : V} (hA : IsNowhereDense T A)
    (hBA : B ⊆ A) : IsNowhereDense T B := by
  refine ⟨subset_trans hBA hA.1, ?_⟩
  intro U hU hNonempty
  obtain ⟨W, hW, hWNonempty, hWU, hWA⟩ := hA.2 U hU hNonempty
  refine ⟨W, hW, hWNonempty, hWU, ?_⟩
  ext x
  constructor
  · intro hx
    have hxA := mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1, hBA x (mem_inter_iff.mp hx).2⟩
    rw [hWA] at hxA
    exact hxA
  · intro hx
    exact False.elim (not_mem_empty hx)

/-- Two successive open refinements avoid a binary union. This finite
construction needs no witness-selection principle. -/
theorem IsNowhereDense.union {T A B : V} (hA : IsNowhereDense T A)
    (hB : IsNowhereDense T B) : IsNowhereDense T (A ∪ B) := by
  refine ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hA.1 x) (hB.1 x), ?_⟩
  intro U hU hNonempty
  obtain ⟨W, hW, hWNonempty, hWU, hWA⟩ := hA.2 U hU hNonempty
  obtain ⟨Z, hZ, hZNonempty, hZW, hZB⟩ := hB.2 W hW hWNonempty
  refine ⟨Z, hZ, hZNonempty, subset_trans hZW hWU, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxZ, hxAB⟩ := mem_inter_iff.mp hx
    rcases mem_union_iff.mp hxAB with hxA | hxB
    · have hBad := mem_inter_iff.mpr ⟨hZW x hxZ, hxA⟩
      rw [hWA] at hBad
      exact hBad
    · have hBad := mem_inter_iff.mpr ⟨hxZ, hxB⟩
      rw [hZB] at hBad
      exact hBad
  · intro hx
    exact False.elim (not_mem_empty hx)

/-- Any internally finite family of nowhere-dense sets has nowhere-dense
union. Definable finite induction, rather than countable choice, suffices. -/
theorem isNowhereDense_sUnion_of_finite [V ⊧ₘ* 𝗭𝗙] {T H : V}
    (hH : IsFinite H) (hEach : ∀ A ∈ H, IsNowhereDense T A) :
    IsNowhereDense T (⋃ˢ H) := by
  have h := finiteSet_induction
    (P := fun H : V ↦ (∀ A ∈ H, IsNowhereDense T A) → IsNowhereDense T (⋃ˢ H))
    (by definability) (by
      intro _
      have hEmpty : ⋃ˢ (∅ : V) = ∅ := by
        ext x
        simp only [mem_sUnion_iff, not_mem_empty, false_and, exists_false]
      rw [hEmpty]
      exact IsNowhereDense.empty (V := V) T) (by
      intro A H ih hAll
      have hA := hAll A (mem_insert.mpr (Or.inl rfl))
      have hUnion := ih (fun B hB ↦ hAll B (mem_insert.mpr (Or.inr hB)))
      have hStep : ⋃ˢ insert A H = A ∪ ⋃ˢ H := by
        ext x
        simp only [mem_sUnion_iff, mem_insert, mem_union_iff]
        constructor
        · rintro ⟨B, rfl | hB, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨B, hB, hx⟩
        · rintro (hx | ⟨B, hB, hx⟩)
          · exact ⟨A, Or.inl rfl, hx⟩
          · exact ⟨B, Or.inr hB, hx⟩
      rw [hStep]
      exact hA.union hUnion) hH
  exact h hEach

/-- An open set disjoint from A is also disjoint from the closure of A. -/
theorem IsTopologicalSpace.open_inter_closure_eq_empty_of_inter_eq_empty
    {T W A : V} (hT : IsTopologicalSpace T) (hW : W ∈ Topology.topology T)
    (hWA : W ∩ A = ∅) : W ∩ closure T A = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxW, hxClosure⟩ := mem_inter_iff.mp hx
    obtain ⟨y, hy⟩ := (hT.mem_closure_iff.mp hxClosure).2 W
      (IsNeighborhood.of_open hT hW hxW)
    rw [hWA] at hy
    exact False.elim (not_mem_empty hy)
  · intro hx
    exact False.elim (not_mem_empty hx)

theorem IsNowhereDense.closure {T A : V} (hA : IsNowhereDense T A)
    (hT : IsTopologicalSpace T) : IsNowhereDense T (closure T A) := by
  refine ⟨hT.closure_isClosed.subset_space, ?_⟩
  intro U hU hNonempty
  obtain ⟨W, hW, hWNonempty, hWU, hWA⟩ := hA.2 U hU hNonempty
  exact ⟨W, hW, hWNonempty, hWU, hT.open_inter_closure_eq_empty_of_inter_eq_empty hW hWA⟩

/-- The complement of the closure of a nowhere-dense set is dense and
open, directly from the nonempty-open refinement criterion. -/
theorem IsNowhereDense.complement_closure_dense_open {T A : V}
    (hA : IsNowhereDense T A) (hT : IsTopologicalSpace T) :
    Topology.space T \ LO.FirstOrder.SetTheory.closure T A ∈ Topology.topology T ∧
      IsDense T (Topology.space T \ LO.FirstOrder.SetTheory.closure T A) := by
  refine ⟨hT.closure_isClosed.complement_mem, fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  intro x _ U hU
  obtain ⟨O, hO, hxO, hOU⟩ := hU.2
  obtain ⟨W, hW, hWNonempty, hWO, hDisjoint⟩ := (hA.closure hT).2 O hO ⟨x, hxO⟩
  obtain ⟨y, hyW⟩ := hWNonempty
  refine ⟨y, mem_inter_iff.mpr ⟨hOU y (hWO y hyW), mem_sdiff_iff.mpr
    ⟨hT.isTopologyOn.member_subset_space hW y hyW, ?_⟩⟩⟩
  intro hyClosure
  have hBad := mem_inter_iff.mpr ⟨hyW, hyClosure⟩
  rw [hDisjoint] at hBad
  exact not_mem_empty hBad

/-- The boundary left over from the closure of an open set is nowhere
dense in any topological space; no separation axiom is required. -/
theorem IsTopologicalSpace.isNowhereDense_closure_sdiff_of_open {T U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) :
    IsNowhereDense T (closure T U \ U) := by
  classical
  refine ⟨fun x hx ↦ hT.closure_isClosed.subset_space x (mem_sdiff_iff.mp hx).1, ?_⟩
  intro O hO hNonempty
  by_cases hMeet : IsNonempty (O ∩ U)
  · refine ⟨O ∩ U, hT.isTopologyOn.inter_mem hO hU, hMeet,
      fun x hx ↦ (mem_inter_iff.mp hx).1, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxOU, hxBoundary⟩ := mem_inter_iff.mp hx
      exact False.elim ((mem_sdiff_iff.mp hxBoundary).2 (mem_inter_iff.mp hxOU).2)
    · intro hx
      exact False.elim (not_mem_empty hx)
  · have hOU : O ∩ U = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hMeet ⟨x, hx⟩)
      · intro hx
        exact False.elim (not_mem_empty hx)
    have hOClosure := hT.open_inter_closure_eq_empty_of_inter_eq_empty hO hOU
    refine ⟨O, hO, hNonempty, subset_refl O, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxO, hxBoundary⟩ := mem_inter_iff.mp hx
      have hBad := mem_inter_iff.mpr ⟨hxO, (mem_sdiff_iff.mp hxBoundary).1⟩
      rw [hOClosure] at hBad
      exact hBad
    · intro hx
      exact False.elim (not_mem_empty hx)

end LO.FirstOrder.SetTheory
