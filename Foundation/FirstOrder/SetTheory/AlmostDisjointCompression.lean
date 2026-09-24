module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Tagged values cannot collide with any value in the transitive target. -/
theorem kpair_self_not_mem_ordinal {κ x : V} (hκ : IsOrdinal κ) : ⟨κ, x⟩ₖ ∉ κ := by
  intro h
  have h1 : ({κ} : V) ∈ ⟨κ, x⟩ₖ := by simp [kpair]
  have h2 : κ ∈ ({κ} : V) := by simp
  exact mem_irrefl κ (hκ.transitive _ (hκ.transitive _ h _ h1) _ h2)

/-- Compress values in f(i), tagging all others to keep coordinatewise injectivity. -/
noncomputable def compressedValue (κ S f E p : V) : V := by
  classical
  exact if kpair.π₁ p ∈ S ∧ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)
    then (E ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p) else ⟨κ, kpair.π₂ p⟩ₖ

instance compressedValue_definable (κ S f E : V) :
    ℒₛₑₜ-function₁[V] (compressedValue κ S f E) := by
  have hd : ℒₛₑₜ-relation[V] (fun y p ↦
    ((kpair.π₁ p ∈ S ∧ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)) ∧ y = (E ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p)) ∨
    (¬ (kpair.π₁ p ∈ S ∧ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)) ∧ y = ⟨κ, kpair.π₂ p⟩ₖ)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = compressedValue κ S f E (v 1) ↔ _
  unfold compressedValue
  split_ifs <;> simp_all

theorem compressedValue_injective {κ S f E i x y : V} (hκ : IsOrdinal κ)
    (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i))
    (he : compressedValue κ S f E ⟨i, x⟩ₖ = compressedValue κ S f E ⟨i, y⟩ₖ) : x = y := by
  classical
  simp only [compressedValue, kpair.π₁_kpair, kpair.π₂_kpair] at he
  split_ifs at he with hx hy hy
  · obtain ⟨a, ha, _⟩ := exists_unique_of_mem_function (hE i hx.1).1 x hx.2
    obtain ⟨b, hb, _⟩ := exists_unique_of_mem_function (hE i hy.1).1 y hy.2
    have hab := (value_eq_of_kpair_mem (hE i hx.1).1 ha).symm.trans
      (he.trans (value_eq_of_kpair_mem (hE i hx.1).1 hb))
    subst b
    exact (hE i hx.1).2 x y a ha hb
  · exact (kpair_self_not_mem_ordinal hκ (he ▸
      range_subset_of_mem_function (hE i hx.1).1 _ (value_mem_range (hE i hx.1).1 hx.2))).elim
  · exact (kpair_self_not_mem_ordinal hκ (he.symm ▸
      range_subset_of_mem_function (hE i hy.1).1 _ (value_mem_range (hE i hy.1).1 hy.2))).elim
  · exact (kpair_inj he).2

noncomputable def compressedGraph (κ S f E μ g : V) : V :=
  repl μ (fun i p ↦ p = ⟨i, compressedValue κ S f E ⟨i, g ‘ i⟩ₖ⟩ₖ) (by definability)
    (fun i ↦ ⟨_, rfl, fun _ h ↦ h⟩)

theorem kpair_mem_compressedGraph {κ S f E μ g i y : V} :
    ⟨i, y⟩ₖ ∈ compressedGraph κ S f E μ g ↔
      i ∈ μ ∧ y = compressedValue κ S f E ⟨i, g ‘ i⟩ₖ := by
  simp only [compressedGraph, mem_repl_iff, kpair_iff]
  constructor
  · rintro ⟨j, hj, he, hy⟩
    subst j
    exact ⟨hj, hy⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl, rfl⟩

instance compressedGraph_definable (κ S f E μ : V) :
    ℒₛₑₜ-function₁[V] (compressedGraph κ S f E μ) := by
  have hd : ℒₛₑₜ-relation[V] (fun A g ↦ ∀ p, p ∈ A ↔
    ∃ i ∈ μ, p = ⟨i, compressedValue κ S f E ⟨i, g ‘ i⟩ₖ⟩ₖ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = compressedGraph κ S f E μ (v 1) ↔ _
  simp only [mem_ext_iff, compressedGraph, mem_repl_iff]

theorem compressedGraph_mem (κ S f E μ g : V) :
    compressedGraph κ S f E μ g ∈ (range (compressedGraph κ S f E μ g)) ^ μ := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, he⟩ := mem_repl_iff.mp hp
    subst p
    exact kpair_mem_iff.mpr ⟨hi, mem_range_iff.mpr ⟨i, hp⟩⟩
  · intro i hi
    exact ⟨_, kpair_mem_compressedGraph.mpr ⟨hi, rfl⟩,
      fun y hy ↦ (kpair_mem_compressedGraph.mp hy).2⟩

theorem compressedGraph_value {κ S f E μ g i : V} (hi : i ∈ μ) :
    (compressedGraph κ S f E μ g) ‘ i = compressedValue κ S f E ⟨i, g ‘ i⟩ₖ :=
  value_eq_of_kpair_mem (compressedGraph_mem _ _ _ _ _ _) (kpair_mem_compressedGraph.mpr ⟨hi, rfl⟩)

theorem compressedGraph_almostDisjoint {κ S f E μ g h : V}
    (hκ : IsOrdinal κ) (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i))
    (had : AreAlmostDisjointOn g h μ) :
    AreAlmostDisjointOn (compressedGraph κ S f E μ g) (compressedGraph κ S f E μ h) μ := by
  obtain ⟨β, hβ, hh⟩ := had.2.2.2
  refine ⟨had.1, compressedGraph_mem _ _ _ _ _ _, compressedGraph_mem _ _ _ _ _ _, β, hβ, ?_⟩
  intro i hi hβi he
  rw [compressedGraph_value hi, compressedGraph_value hi] at he
  exact hh i hi hβi (compressedValue_injective hκ hE he)

theorem compressedGraph_ne {κ S f E μ g h : V}
    (hκ : IsOrdinal κ) (hμ : IsLimitOrdinal μ)
    (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i))
    (had : AreAlmostDisjointOn g h μ) :
    compressedGraph κ S f E μ g ≠ compressedGraph κ S f E μ h := by
  intro he
  obtain ⟨β, hβ, hh⟩ := (compressedGraph_almostDisjoint hκ hE had).2.2.2
  exact hh (succ β) (hμ.succ_mem hβ) (mem_succ_self β) (by rw [he])

/-- Uniformly choose injections for all coordinates of one successor-bounded function. -/
theorem exists_coordinate_compressions (hAC : HasChoice V) {κ S f c μ : V}
    (hκ : IsOrdinal κ) (hS : S ⊆ μ) (hf : f ∈ (range f) ^ μ)
    (hc : c ∈ κ ^ μ) (hb : ∀ i ∈ S, f ‘ i ∈ hartogs (c ‘ i)) :
    ∃ E, ∀ i ∈ S, E ‘ i ∈ (c ‘ i) ^ (f ‘ i) ∧ Injective (E ‘ i) := by
  obtain ⟨E, _, he⟩ := hAC.select_definable_relation S (℘ ((⋃ˢ range f) ×ˢ κ))
    (fun i e ↦ e ∈ (c ‘ i) ^ (f ‘ i) ∧ Injective e) (by definability) (by
      intro i hi
      obtain ⟨e, he, hinj⟩ := cardLE_of_mem_hartogs (hb i hi)
      have hcκ := range_subset_of_mem_function hc _ (value_mem_range hc (hS i hi))
      refine ⟨e, mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function he)
        (prod_subset_prod_of_subset (subset_sUnion_of_mem (value_mem_range hf (hS i hi)))
          (hκ.transitive _ hcκ))), he, hinj⟩)
  exact ⟨E, he⟩

/-- Internal replacement of an almost-disjoint family by its injective compression. -/
theorem exists_compressed_family {κ S f E μ F : V} (hκ : IsOrdinal κ)
    (hμ : IsLimitOrdinal μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i)) :
    ∃ q, q ∈ (range q) ^ F ∧ Injective q ∧ IsAlmostDisjointFamilyOn (range q) μ ∧
      ∀ g ∈ F, q ‘ g = compressedGraph κ S f E μ g := by
  obtain ⟨q, hfun, hdom, hs⟩ := replacement_graph_exists_on_of_definableFunction F
    (compressedGraph κ S f E μ) (by infer_instance)
  letI := hfun
  have hq : q ∈ (range q) ^ F := by simpa [hdom] using IsFunction.mem_function q
  have hv (g : V) (hg : g ∈ F) : q ‘ g = compressedGraph κ S f E μ g :=
    value_eq_of_kpair_mem hq ((hs g hg _).mpr rfl)
  have hinj : Injective q := by
    intro g h p hgp hhp
    have hg := (mem_of_mem_functions hq hgp).1
    have hh := (mem_of_mem_functions hq hhp).1
    by_contra hne
    apply compressedGraph_ne hκ hμ hE (hF.2.2 g hg h hh hne)
    exact (hv g hg).symm.trans ((value_eq_of_kpair_mem hq hgp).trans
      ((value_eq_of_kpair_mem hq hhp).symm.trans (hv h hh)))
  have hpre (a : V) (ha : a ∈ range q) : ∃ g ∈ F, a = compressedGraph κ S f E μ g := by
    obtain ⟨g, hga⟩ := mem_range_iff.mp ha
    have hg := (mem_of_mem_functions hq hga).1
    exact ⟨g, hg, (value_eq_of_kpair_mem hq hga).symm.trans (hv g hg)⟩
  refine ⟨q, hq, hinj, ⟨hμ.1, ?_, ?_⟩, hv⟩
  · intro a ha
    obtain ⟨g, _, rfl⟩ := hpre a ha
    exact compressedGraph_mem _ _ _ _ _ _
  · intro a ha b hb hab
    obtain ⟨g, hg, rfl⟩ := hpre a ha
    obtain ⟨h, hh, rfl⟩ := hpre b hb
    exact compressedGraph_almostDisjoint hκ hE (hF.2.2 g hg h hh (fun he ↦ hab (he ▸ rfl)))

end LO.FirstOrder.SetTheory
