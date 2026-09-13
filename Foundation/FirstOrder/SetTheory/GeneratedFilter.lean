module

public import Foundation.FirstOrder.SetTheory.FiltersIdeals

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem IsFilterOn.sInter {K X : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsFilterOn F X) : IsFilterOn (⋂ˢ K) X := by
  letI := hK
  obtain ⟨F₀, hF₀⟩ := hK
  constructor
  · intro A hA
    exact (h F₀ hF₀).subset_space A (mem_sInter_iff_of_nonempty.mp hA F₀ hF₀)
  · exact mem_sInter_iff_of_nonempty.mpr (fun F hF ↦ (h F hF).space_mem)
  · intro he
    exact (h F₀ hF₀).empty_not_mem (mem_sInter_iff_of_nonempty.mp he F₀ hF₀)
  · intro A hA B hB
    exact mem_sInter_iff_of_nonempty.mpr (fun F hF ↦ (h F hF).inter_mem A
      (mem_sInter_iff_of_nonempty.mp hA F hF) B (mem_sInter_iff_of_nonempty.mp hB F hF))
  · intro A hA B hAB hBX
    exact mem_sInter_iff_of_nonempty.mpr (fun F hF ↦ (h F hF).upward A
      (mem_sInter_iff_of_nonempty.mp hA F hF) B hAB hBX)

/-- Directed unions suffice; chains are a special case. Nonemptiness is
essential because filters are nonempty families. -/
theorem IsFilterOn.sUnion_of_directed {K X : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsFilterOn F X)
    (hDir : ∀ F ∈ K, ∀ G ∈ K, ∃ H ∈ K, F ⊆ H ∧ G ⊆ H) : IsFilterOn (⋃ˢ K) X := by
  obtain ⟨F₀, hF₀⟩ := hK
  constructor
  · intro A hA
    obtain ⟨F, hF, hAF⟩ := mem_sUnion_iff.mp hA
    exact (h F hF).subset_space A hAF
  · exact mem_sUnion_iff.mpr ⟨F₀, hF₀, (h F₀ hF₀).space_mem⟩
  · intro he
    obtain ⟨F, hF, heF⟩ := mem_sUnion_iff.mp he
    exact (h F hF).empty_not_mem heF
  · intro A hA B hB
    obtain ⟨F, hF, hAF⟩ := mem_sUnion_iff.mp hA
    obtain ⟨G, hG, hBG⟩ := mem_sUnion_iff.mp hB
    obtain ⟨H, hH, hFH, hGH⟩ := hDir F hF G hG
    exact mem_sUnion_iff.mpr ⟨H, hH, (h H hH).inter_mem A (hFH A hAF) B (hGH B hBG)⟩
  · intro A hA B hAB hBX
    obtain ⟨F, hF, hAF⟩ := mem_sUnion_iff.mp hA
    exact mem_sUnion_iff.mpr ⟨F, hF, (h F hF).upward A hAF B hAB hBX⟩

theorem IsFilterOn.sUnion_of_chain {K X : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsFilterOn F X)
    (hChain : ∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F) : IsFilterOn (⋃ˢ K) X := by
  apply IsFilterOn.sUnion_of_directed hK h
  intro F hF G hG
  rcases hChain F hF G hG with hFG | hGF
  · exact ⟨G, hG, hFG, subset_refl G⟩
  · exact ⟨F, hF, subset_refl F, hGF⟩

/-- Intersection relative to X, so the empty family has intersection X. -/
noncomputable def intersectionWithin (X H : V) : V := {x ∈ X ; ∀ A ∈ H, x ∈ A}

@[simp] lemma mem_intersectionWithin {X H x : V} :
    x ∈ intersectionWithin X H ↔ x ∈ X ∧ ∀ A ∈ H, x ∈ A := mem_sep_iff

instance intersectionWithin.definable : ℒₛₑₜ-function₂[V] intersectionWithin := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y X H ↦ ∀ x : V, x ∈ Y ↔ x ∈ X ∧ ∀ A ∈ H, x ∈ A) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = intersectionWithin (v 1) (v 2) ↔ _
  rw [mem_ext_iff]
  simp only [mem_intersectionWithin]

@[simp] theorem intersectionWithin_empty (X : V) : intersectionWithin X ∅ = X := by
  apply mem_ext
  intro x
  simp

theorem intersectionWithin_eq_sInter {X H : V} (hH : IsNonempty H)
    (hSub : ∀ A ∈ H, A ⊆ X) : intersectionWithin X H = ⋂ˢ H := by
  letI := hH
  obtain ⟨A, hA⟩ := hH
  apply mem_ext
  intro x
  simp only [mem_intersectionWithin, mem_sInter_iff_of_nonempty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSub A hA x (h A hA), h⟩⟩

theorem intersectionWithin_union (X H J : V) :
    intersectionWithin X (H ∪ J) = intersectionWithin X H ∩ intersectionWithin X J := by
  apply mem_ext
  intro x
  simp only [mem_intersectionWithin, mem_inter_iff, mem_union_iff]
  grind

/-- Finite-intersection witnesses include the empty subfamily. -/
noncomputable def generatedFilter (S X : V) : V :=
  {A ∈ ℘ X ; ∃ H : V, H ⊆ S ∧ IsFinite H ∧ intersectionWithin X H ⊆ A}

@[simp] lemma mem_generatedFilter {S X A : V} :
    A ∈ generatedFilter S X ↔ A ⊆ X ∧ ∃ H : V, H ⊆ S ∧ IsFinite H ∧ intersectionWithin X H ⊆ A := by
  simp [generatedFilter, mem_power_iff]

instance generatedFilter.definable : ℒₛₑₜ-function₂[V] generatedFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F S X ↦ ∀ A : V, A ∈ F ↔ A ⊆ X ∧
      ∃ H : V, H ⊆ S ∧ IsFinite H ∧ intersectionWithin X H ⊆ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = generatedFilter (v 1) (v 2) ↔ _
  rw [mem_ext_iff]
  simp only [mem_generatedFilter]

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsFinite.singleton (A : V) : IsFinite ({A} : V) := by
  apply IsFinite.of_cardLE_mem_ω (n := (1 : V)) _ one_mem_ω
  refine ⟨{⟨A, (0 : V)⟩ₖ}, ?_, ?_⟩
  · apply mem_function.intro
    · intro p hp
      have he : p = ⟨A, (0 : V)⟩ₖ := by simpa using hp
      subst p
      exact mem_prod_iff.mpr ⟨A, by simp, 0, by simp [one_def], rfl⟩
    · intro x hx
      have he : x = A := by simpa using hx
      subst x
      exact ⟨0, by simp, fun y hy ↦ by simpa using hy⟩
  · intro x y z hx hy
    have hx' : ⟨x, z⟩ₖ = ⟨A, (0 : V)⟩ₖ := by simpa using hx
    have hy' : ⟨y, z⟩ₖ = ⟨A, (0 : V)⟩ₖ := by simpa using hy
    exact (kpair_inj (hx'.trans hy'.symm)).1

theorem subset_generatedFilter {S X : V} (hS : ∀ A ∈ S, A ⊆ X) : S ⊆ generatedFilter S X := by
  intro A hA
  refine mem_generatedFilter.mpr ⟨hS A hA, {A}, ?_, IsFinite.singleton A, ?_⟩
  · intro B hB
    have he : B = A := by simpa using hB
    exact he.symm ▸ hA
  · intro x hx
    exact (mem_intersectionWithin.mp hx).2 A (by simp)

theorem generatedFilter_isFilterOn {S X : V} (hX : IsNonempty X)
    (hS : ∀ A ∈ S, A ⊆ X) (hFIP : HasFiniteIntersectionProperty S) :
    IsFilterOn (generatedFilter S X) X := by
  constructor
  · intro A hA
    exact (mem_generatedFilter.mp hA).1
  · exact mem_generatedFilter.mpr ⟨subset_refl X, ∅, by simp,
      IsFinite.of_mem_ω zero_mem_ω, by simp⟩
  · intro he
    obtain ⟨_, H, hHS, hFin, hSub⟩ := mem_generatedFilter.mp he
    rcases eq_empty_or_isNonempty H with rfl | hNe
    · rw [intersectionWithin_empty] at hSub
      obtain ⟨x, hx⟩ := hX
      exact not_mem_empty (hSub x hx)
    · rw [intersectionWithin_eq_sInter hNe (fun A hA ↦ hS A (hHS A hA))] at hSub
      obtain ⟨x, hx⟩ := hFIP H hHS hFin hNe
      exact not_mem_empty (hSub x hx)
  · intro A hA B hB
    obtain ⟨hAX, H, hHS, hHFin, hHA⟩ := mem_generatedFilter.mp hA
    obtain ⟨hBX, J, hJS, hJFin, hJB⟩ := mem_generatedFilter.mp hB
    refine mem_generatedFilter.mpr ⟨?_, H ∪ J, ?_, hHFin.union hJFin, ?_⟩
    · intro x hx
      exact hAX x (mem_inter_iff.mp hx).1
    · intro U hU
      exact (mem_union_iff.mp hU).elim (hHS U) (hJS U)
    · rw [intersectionWithin_union]
      intro x hx
      exact mem_inter_iff.mpr ⟨hHA x (mem_inter_iff.mp hx).1, hJB x (mem_inter_iff.mp hx).2⟩
  · intro A hA B hAB hBX
    obtain ⟨_, H, hHS, hFin, hHA⟩ := mem_generatedFilter.mp hA
    exact mem_generatedFilter.mpr ⟨hBX, H, hHS, hFin, subset_trans hHA hAB⟩

theorem generatedFilter_minimal {S X F : V} (hF : IsFilterOn F X) (hSF : S ⊆ F) :
    generatedFilter S X ⊆ F := by
  intro A hA
  obtain ⟨hAX, H, hHS, hFin, hHA⟩ := mem_generatedFilter.mp hA
  have hHF := subset_trans hHS hSF
  obtain ⟨U, hUF, hU⟩ := hF.finite_lower_bound hHF hFin
  apply hF.upward U hUF A _ hAX
  intro x hx
  exact hHA x (mem_intersectionWithin.mpr ⟨hF.subset_space U hUF x hx, fun B hB ↦ hU B hB x hx⟩)

theorem generatedFilter_subset_iff {S X F : V} (hF : IsFilterOn F X)
    (hS : ∀ A ∈ S, A ⊆ X) : generatedFilter S X ⊆ F ↔ S ⊆ F :=
  ⟨fun h ↦ subset_trans (subset_generatedFilter hS) h, generatedFilter_minimal hF⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem generatedFilter_empty (X : V) : generatedFilter ∅ X = {X} := by
  apply mem_ext
  intro A
  rw [mem_generatedFilter]
  constructor
  · rintro ⟨hAX, H, hH, _, hHA⟩
    have he : H = ∅ := subset_empty_iff_eq_empty.mp hH
    rw [he, intersectionWithin_empty] at hHA
    simpa using subset_antisymm hAX hHA
  · intro hA
    have he : A = X := by simpa using hA
    subst A
    exact ⟨subset_refl X, ∅, by simp, IsFinite.of_mem_ω zero_mem_ω, by simp⟩

end LO.FirstOrder.SetTheory
