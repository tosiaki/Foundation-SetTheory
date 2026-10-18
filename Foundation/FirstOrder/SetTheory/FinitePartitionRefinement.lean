module

public import Foundation.FirstOrder.SetTheory.FiniteSetInduction
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pairwise intersections refine two finite disjoint families. Their union is
the intersection of the original unions. The empty intersection may be retained. -/
theorem exists_finite_partition_common_refinement {B H K : V}
    (hH : H ⊆ B) (hK : K ⊆ B) (hHF : IsFinite H) (hKF : IsFinite K)
    (hMeet : ∀ A ∈ B, ∀ E ∈ B, A ∩ E ∈ B)
    (hHD : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → A ∩ E = ∅)
    (hKD : ∀ A ∈ K, ∀ E ∈ K, A ≠ E → A ∩ E = ∅) :
    ∃ R, R ⊆ B ∧ IsFinite R ∧ ⋃ˢ R = ⋃ˢ H ∩ ⋃ˢ K ∧
      (∀ D ∈ R, ∃ A ∈ H, ∃ E ∈ K, D = A ∩ E) ∧
      (∀ A ∈ H, ∀ E ∈ K, A ∩ E ∈ R) ∧
      ∀ D ∈ R, ∀ F ∈ R, D ≠ F → D ∩ F = ∅ := by
  classical
  let T := fun z : V ↦ kpair.π₁ z ∩ kpair.π₂ z
  have hT : ℒₛₑₜ-function₁[V] T := by dsimp [T]; definability
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (H ×ˢ K) B T hT (by
    intro z hz
    obtain ⟨A, hA, E, hE, rfl⟩ := mem_prod_iff.mp hz
    simpa only [T, kpair.π₁_kpair, kpair.π₂_kpair] using hMeet A (hH A hA) E (hK E hE))
  let R := g “ (H ×ˢ K)
  have hTag : ∀ D ∈ R, ∃ A ∈ H, ∃ E ∈ K, D = A ∩ E := by
    intro D hD
    obtain ⟨z, hz, hzD⟩ := mem_image_iff.mp hD
    obtain ⟨A, hA, E, hE, rfl⟩ := mem_prod_iff.mp hz
    have he := (hgg ⟨A, E⟩ₖ (mem_prod_iff.mpr ⟨A, hA, E, hE, rfl⟩) D).mp hzD
    exact ⟨A, hA, E, hE, by simpa only [T, kpair.π₁_kpair, kpair.π₂_kpair] using he⟩
  have hAll : ∀ A ∈ H, ∀ E ∈ K, A ∩ E ∈ R := by
    intro A hA E hE
    have hz : ⟨A, E⟩ₖ ∈ H ×ˢ K := mem_prod_iff.mpr ⟨A, hA, E, hE, rfl⟩
    apply mem_image_iff.mpr
    refine ⟨⟨A, E⟩ₖ, hz, (hgg _ hz _).mpr ?_⟩
    simp only [T, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨R, image_subset_of_mem_function hg,
    (hHF.prod hKF).image_of_mem_function hg (subset_refl _), ?_, hTag, hAll, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨A, hA, E, hE, rfl⟩ := hTag D hD
      obtain ⟨hxA, hxE⟩ := mem_inter_iff.mp hxD
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨A, hA, hxA⟩,
        mem_sUnion_iff.mpr ⟨E, hE, hxE⟩⟩
    · intro hx
      obtain ⟨hxH, hxK⟩ := mem_inter_iff.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
      obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hxK
      exact mem_sUnion_iff.mpr ⟨A ∩ E, hAll A hA E hE, mem_inter_iff.mpr ⟨hxA, hxE⟩⟩
  · intro D hD F hF hne
    obtain ⟨A, hA, E, hE, rfl⟩ := hTag D hD
    obtain ⟨A', hA', E', hE', rfl⟩ := hTag F hF
    ext x
    constructor
    · intro hx
      obtain ⟨hxAE, hxAE'⟩ := mem_inter_iff.mp hx
      obtain ⟨hxA, hxE⟩ := mem_inter_iff.mp hxAE
      obtain ⟨hxA', hxE'⟩ := mem_inter_iff.mp hxAE'
      by_cases heA : A = A'
      · by_cases heE : E = E'
        · exact False.elim (hne (by rw [heA, heE]))
        · have hbad := mem_inter_iff.mpr ⟨hxE, hxE'⟩
          rw [hKD E hE E' hE' heE] at hbad
          exact False.elim (not_mem_empty hbad)
      · have hbad := mem_inter_iff.mpr ⟨hxA, hxA'⟩
        rw [hHD A hA A' hA' heA] at hbad
        exact False.elim (not_mem_empty hbad)
    · intro hx; exact False.elim (not_mem_empty hx)

end LO.FirstOrder.SetTheory
