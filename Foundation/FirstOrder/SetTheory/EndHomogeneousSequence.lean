module

public import Foundation.FirstOrder.SetTheory.FreshOrdinalSequence
public import Foundation.FirstOrder.SetTheory.FinitePatternHull

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

lemma insert_mem_sizedSubsets {A X s z r : V} (hAX : A ⊆ X) (hz : z ∈ X)
    (hzA : z ∉ A) (hs : s ∈ subsetsOfCardinality A r) :
    insert z s ∈ subsetsOfCardinality X (succ r) := by
  have hh := mem_subsetsOfCardinality.mp hs
  exact mem_subsetsOfCardinality.mpr ⟨fun x hx ↦ (mem_insert.mp hx).elim
    (fun he ↦ he.symm ▸ hz) (fun hx ↦ hAX _ (hh.1 _ hx)),
    hh.2.insert_succ (fun h ↦ hzA (hh.1 _ h))⟩

/-- The trace of a coloring at a point outside the domain is an internal
function on the r-element subsets of that domain. -/
theorem exists_coloring_trace {A X C c z r : V}
    (hc : c ∈ C ^ subsetsOfCardinality X (succ r)) (hAX : A ⊆ X) (hz : z ∈ X) (hzA : z ∉ A) :
    ∃ t ∈ C ^ subsetsOfCardinality A r, ∀ s ∈ subsetsOfCardinality A r, t ‘ s = c ‘ (insert z s) := by
  obtain ⟨t,ht,hGraph⟩ := graph_exists_mem_function_of_definableFunction (subsetsOfCardinality A r) C
    (fun s ↦ c ‘ (insert z s)) (by definability) (fun s hs ↦
      range_subset_of_mem_function hc _ (value_mem_range hc (insert_mem_sizedSubsets hAX hz hzA hs)))
  exact ⟨t,ht,fun s hs ↦ value_eq_of_kpair_mem ht ((hGraph s hs _).mpr rfl)⟩

/-- The color of a finite set from the sequence does not depend on its
last point: that point can be replaced by the fixed external point z. -/
def IsEndHomogeneousSequence (F θ r c z : V) : Prop :=
  ∀ i ∈ θ, ∀ s ∈ subsetsOfCardinality (F “ i) r,
    c ‘ (insert (F ‘ i) s) = c ‘ (insert z s)

instance IsEndHomogeneousSequence.definable : ℒₛₑₜ-relation₅[V] IsEndHomogeneousSequence := by
  unfold IsEndHomogeneousSequence
  definability

theorem exists_endHomogeneous_sequence_of_closed (hAC : HasChoice V) {M X C c z r κ : V}
    (hκ : IsCardinal κ) (hMX : M ⊆ X)
    (hClosed : IsFinitePatternClosed M X C r c (hartogs κ))
    (hc : c ∈ C ^ subsetsOfCardinality X (succ r)) (hz : z ∈ X) (hzM : z ∉ M) :
    ∃ F ∈ M ^ hartogs κ, Injective F ∧ IsEndHomogeneousSequence F (hartogs κ) r c z := by
  let D := subsetsBelowCardinality M (hartogs κ)
  let Next : V → V → Prop := fun A x ↦ x ∉ A ∧ ∀ s ∈ subsetsOfCardinality A r,
    c ‘ (insert x s) = c ‘ (insert z s)
  have hd : ℒₛₑₜ-relation[V] Next := by unfold Next; definability
  have hTotal : ∀ A ∈ D, ∃ x ∈ M, Next A x := by
    intro A hA
    have hAM := (mem_subsetsBelowCardinality.mp hA).1
    have hzA : z ∉ A := fun h ↦ hzM (hAM _ h)
    obtain ⟨t,ht,hTrace⟩ := exists_coloring_trace hc (subset_trans hAM hMX) hz hzA
    have hReal : RealizesFinitePattern c r ⟨A,⟨A,t⟩ₖ⟩ₖ z := by
      simp only [RealizesFinitePattern,kpair.π₁_kpair,kpair.π₂_kpair]
      exact ⟨hzA,hzA,fun s hs ↦ (hTrace s hs).symm⟩
    obtain ⟨x,hx,hReal⟩ := hClosed A hA A hA t ht ⟨z,hz,hReal⟩
    simp only [RealizesFinitePattern,kpair.π₁_kpair,kpair.π₂_kpair] at hReal
    exact ⟨x,hx,hReal.1,fun s hs ↦ (hReal.2.2 s hs).trans (hTrace s hs)⟩
  obtain ⟨g,hg,hgSpec⟩ := hAC.select_definable_relation D M Next hd hTotal
  obtain ⟨F,hF,hInj,hStep⟩ := exists_fresh_ordinal_sequence hAC hκ hg (fun A hA ↦ (hgSpec A hA).1)
  refine ⟨F,hF,hInj,fun i hi s hs ↦ ?_⟩
  rw [(hStep i hi).2]
  exact (hgSpec _ (hStep i hi).1).2 s hs

end LO.FirstOrder.SetTheory
