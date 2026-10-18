module

public import Foundation.FirstOrder.SetTheory.ProjectiveHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Project a witness coordinate while retaining the parameter coordinate. -/
noncomputable def universalProjection (R X Y P : V) : V :=
  {q ∈ X ×ˢ P; ∃ y ∈ Y, ⟨⟨kpair.π₁ q, y⟩ₖ, kpair.π₂ q⟩ₖ ∈ R}

@[simp] theorem pair_mem_universalProjection {R X Y P x p : V} :
    ⟨x, p⟩ₖ ∈ universalProjection R X Y P ↔
      x ∈ X ∧ p ∈ P ∧ ∃ y ∈ Y, ⟨⟨x, y⟩ₖ, p⟩ₖ ∈ R := by
  simp only [universalProjection, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance universalProjection.definable : ℒₛₑₜ-function₄[V] universalProjection := by
  have hd : ℒₛₑₜ-relation₅[V] (fun U R X Y P ↦ ∀ q,
      q ∈ U ↔ q ∈ X ×ˢ P ∧
        ∃ y ∈ Y, ⟨⟨kpair.π₁ q, y⟩ₖ, kpair.π₂ q⟩ₖ ∈ R) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = universalProjection (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [universalProjection, mem_ext_iff, mem_sep_iff]

theorem relationSection_universalProjection {R X Y P p : V} (hp : p ∈ P) :
    relationSection (universalProjection R X Y P) X p =
      firstProjection (relationSection R (X ×ˢ Y) p) X Y := by
  ext x
  simp only [mem_relationSection, pair_mem_universalProjection,
    mem_firstProjection, kpair_mem_iff]
  constructor
  · rintro ⟨hx, _, _, y, hy, hxy⟩
    exact ⟨hx, y, hy, ⟨⟨hx, hy⟩, hxy⟩⟩
  · rintro ⟨hx, y, hy, _, hxy⟩
    exact ⟨hx, hx, hp, y, hy, hxy⟩

/-- Universality passes through projection without selecting a family
of witnesses or invoking countable choice. -/
theorem IsUniversalFamily.projection {R X Y P H : V}
    (hR : IsUniversalFamily R (X ×ˢ Y) P H) :
    IsUniversalFamily (universalProjection R X Y P) X P
      (projectionFamily X Y H) := by
  refine ⟨sep_subset, ?_⟩
  intro A hA
  obtain ⟨_, C, hC, he⟩ := mem_projectionFamily.mp hA
  obtain ⟨p, hp, hSection⟩ := hR.2 C hC
  refine ⟨p, hp, ?_⟩
  rw [relationSection_universalProjection hp, hSection, he]

/-- A universal Σ¹ level must itself belong to that level on the product. -/
def IsUniversalProjectiveSigma (R T : V) (n : ℕ) : Prop :=
  R ∈ projectiveSigma n (binaryProductSpace T (baireSpace : V)) ∧
    IsUniversalFamily R (Topology.space T)
      (Topology.space (baireSpace : V)) (projectiveSigma n T)

def IsUniversalProjectivePi (R T : V) (n : ℕ) : Prop :=
  R ∈ projectivePi n (binaryProductSpace T (baireSpace : V)) ∧
    IsUniversalFamily R (Topology.space T)
      (Topology.space (baireSpace : V)) (projectivePi n T)

theorem IsUniversalProjectiveSigma.complement {R T : V} {n : ℕ}
    (hR : IsUniversalProjectiveSigma R T n) :
    IsUniversalProjectivePi
      ((Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R) T n := by
  constructor
  · simpa only [space_binaryProductSpace] using projectiveSigma_complement hR.1
  · exact hR.2.complement

end LO.FirstOrder.SetTheory
