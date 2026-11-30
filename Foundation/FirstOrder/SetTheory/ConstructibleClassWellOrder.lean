module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrder
public import Foundation.FirstOrder.SetTheory.WellFoundedClassRelation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The coherent union of the canonical native stage orders. This is a
definable class relation, not a set containing all constructible pairs. -/
def constructibleLess (x y : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ ⟨x,y⟩ₖ ∈ constructibleWellOrder α

instance constructibleLess.definable : ℒₛₑₜ-relation[V] constructibleLess := by
  unfold constructibleLess
  definability

theorem constructibleLess_support {x y : V} (h : constructibleLess x y) :
    IsConstructible x ∧ IsConstructible y := by
  obtain ⟨α,hα,hxy⟩ := h
  have hp := kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod _ hxy)
  exact ⟨⟨α,hα,hp.1⟩,⟨α,hα,hp.2⟩⟩

/-- Every predecessor of a point in Lα already lies in Lα, with precisely
the native stage comparison. End-extension, not merely agreement on old
pairs, is essential for the larger witnessing-stage case. -/
theorem constructibleLess_predecessor_iff {α x y : V} (hα : IsOrdinal α)
    (hx : x ∈ constructibleHierarchy α) :
    constructibleLess y x ↔ y ∈ constructibleHierarchy α ∧
      ⟨y,x⟩ₖ ∈ constructibleWellOrder α := by
  constructor
  · rintro ⟨β,hβ,hyx⟩
    have hp := kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hβ).1.subset_prod _ hyx)
    letI := hα
    letI := hβ
    rcases IsOrdinal.mem_trichotomy (α := β) (β := α) with hβα | rfl | hαβ
    · have hEnd := constructibleWellOrder_endExtension hα hβα
      exact ⟨hEnd.1 _ hp.1,hEnd.2.1 _ hyx⟩
    · exact ⟨hp.1,hyx⟩
    · have hEnd := constructibleWellOrder_endExtension hβ hαβ
      have hy := hEnd.2.2.2 x hx y hp.1 hyx
      exact ⟨hy,(hEnd.2.2.1 y hy x hx).mp hyx⟩
  · rintro ⟨_hy,hyx⟩
    exact ⟨α,hα,hyx⟩

theorem constructibleLess_iff_of_mem {α x y : V} (hα : IsOrdinal α)
    (hx : x ∈ constructibleHierarchy α) (hy : y ∈ constructibleHierarchy α) :
    constructibleLess x y ↔ ⟨x,y⟩ₖ ∈ constructibleWellOrder α := by
  rw [constructibleLess_predecessor_iff hα hy]
  exact and_iff_right hx

theorem constructibleLess_irrefl (x : V) : ¬ constructibleLess x x := by
  rintro ⟨α,hα,hxx⟩
  have hx := (kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod _ hxx)).1
  exact (constructibleWellOrder_isWellOrderOn hα).1.irrefl hx hxx

theorem constructibleLess_trans {x y z : V}
    (hxy : constructibleLess x y) (hyz : constructibleLess y z) : constructibleLess x z := by
  obtain ⟨α,hα,hyz⟩ := hyz
  have hp := kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod _ hyz)
  obtain ⟨hx,hxy⟩ := (constructibleLess_predecessor_iff hα hp.1).mp hxy
  exact ⟨α,hα,(constructibleWellOrder_isWellOrderOn hα).1.trans hx hp.1 hp.2 hxy hyz⟩

theorem constructibleLess_asymm {x y : V} (hxy : constructibleLess x y) :
    ¬ constructibleLess y x :=
  fun hyx ↦ constructibleLess_irrefl x (constructibleLess_trans hxy hyx)

theorem constructibleLess_trichotomy {x y : V} (hx : IsConstructible x)
    (hy : IsConstructible y) : constructibleLess x y ∨ x = y ∨ constructibleLess y x := by
  obtain ⟨α,hα,h⟩ := exists_constructibleHierarchy_stage_of_finite ![x,y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  rcases (constructibleWellOrder_isWellOrderOn hα).1.trichotomy (h 0) (h 1) with hp | he | hp
  · exact Or.inl ⟨α,hα,hp⟩
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨α,hα,hp⟩)

/-- Each initial segment of the global class order is an actual set,
obtained by Separation inside any native stage containing the point. -/
theorem constructibleLess_isSetLikeClassRelation :
    IsSetLikeClassRelation (IsConstructible (V := V)) constructibleLess := by
  intro x hx
  obtain ⟨α,hα,hx⟩ := hx
  let E : V := {y ∈ constructibleHierarchy α ; ⟨y,x⟩ₖ ∈ constructibleWellOrder α}
  refine ⟨E,fun y ↦ ?_⟩
  change y ∈ {y ∈ constructibleHierarchy α ; ⟨y,x⟩ₖ ∈ constructibleWellOrder α} ↔ _
  rw [mem_sep_iff]
  change (y ∈ constructibleHierarchy α ∧ ⟨y,x⟩ₖ ∈ constructibleWellOrder α) ↔
    IsConstructible y ∧ constructibleLess y x
  constructor
  · intro h
    exact ⟨⟨α,hα,h.1⟩,(constructibleLess_predecessor_iff hα hx).mpr h⟩
  · intro h
    exact (constructibleLess_predecessor_iff hα hx).mp h.2

/-- Internal class well-foundedness, meaning minimality for every
nonempty native set and set-sized predecessor classes. No external
well-foundedness of the ambient ZF model is asserted. -/
theorem constructibleLess_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (IsConstructible (V := V)) constructibleLess := by
  refine ⟨constructibleLess_isSetLikeClassRelation,?_⟩
  intro A hA hn
  obtain ⟨α,hα,hSub⟩ := exists_constructibleHierarchy_stage_of_subset hA
  obtain ⟨m,hm,hLeast⟩ := (constructibleWellOrder_isWellOrderOn hα).2 A hSub
    (ne_empty_iff_isNonempty.mpr ⟨hn⟩)
  refine ⟨m,hm,fun y hy hyLess ↦ ?_⟩
  have hyPair := ((constructibleLess_predecessor_iff hα (hSub _ hm)).mp hyLess).2
  rcases hLeast y hy with he | hmPair
  · subst y
    exact (constructibleWellOrder_isWellOrderOn hα).1.irrefl (hSub _ hm) hyPair
  · exact (constructibleWellOrder_isWellOrderOn hα).1.asymm (hSub _ hm) (hSub _ hy) hmPair hyPair

theorem exists_constructibleLess_minimal_definable_subclass
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hSub : ∀ x : V, P x → IsConstructible x) (hn : ∃ x : V, P x) :
    ∃ x : V, P x ∧ ∀ y : V, P y → ¬ constructibleLess y x :=
  constructibleLess_isWellFoundedClassRelation.exists_minimal_subclass
    IsConstructible.definable constructibleLess.definable P hP hSub hn

/-- A nonempty definable constructible subclass has a least point of
the coherent strict class order, not just a minimal point in one bound. -/
theorem exists_constructibleLess_least_definable_subclass
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hSub : ∀ x : V, P x → IsConstructible x) (hn : ∃ x : V, P x) :
    ∃ x : V, P x ∧ ∀ y : V, P y → y = x ∨ constructibleLess x y := by
  obtain ⟨x,hx,hMin⟩ := exists_constructibleLess_minimal_definable_subclass P hP hSub hn
  refine ⟨x,hx,fun y hy ↦ ?_⟩
  rcases constructibleLess_trichotomy (hSub x hx) (hSub y hy) with h | he | h
  · exact Or.inr h
  · exact Or.inl he.symm
  · exact (hMin y hy h).elim

end LO.FirstOrder.SetTheory
