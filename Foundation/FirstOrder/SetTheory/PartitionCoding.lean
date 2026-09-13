module

public import Foundation.FirstOrder.SetTheory.PartitionSelector
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- All partitions, including finite partitions needed to decide arbitrary
subsets when constructing an ultrafilter. -/
noncomputable def partitionsOn (X : V) : V := {P ∈ ℘ (℘ X) ; IsPartitionOn P X}

@[simp] lemma mem_partitionsOn {X P : V} : P ∈ partitionsOn X ↔ IsPartitionOn P X := by
  simp only [partitionsOn, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨fun B hB ↦ mem_power_iff.mpr (h.1 B hB).1, h⟩⟩

/-- A partition is coded by the relation of lying in the same block. -/
noncomputable def partitionRelation (P X : V) : V :=
  {p ∈ X ×ˢ X ; ∃ B ∈ P, kpair.π₁ p ∈ B ∧ kpair.π₂ p ∈ B}

@[simp] lemma kpair_mem_partitionRelation {P X x y : V} :
    ⟨x, y⟩ₖ ∈ partitionRelation P X ↔ x ∈ X ∧ y ∈ X ∧ ∃ B ∈ P, x ∈ B ∧ y ∈ B := by
  simp only [partitionRelation, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance partitionRelation.definable : ℒₛₑₜ-function₂[V] partitionRelation := by
  have hd : ℒₛₑₜ-relation₃[V] (fun R P X ↦ ∀ p, p ∈ R ↔ p ∈ X ×ˢ X ∧
      ∃ B ∈ P, kpair.π₁ p ∈ B ∧ kpair.π₂ p ∈ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = partitionRelation (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, partitionRelation, mem_sep_iff]

lemma IsPartitionOn.block_of_point {P X x : V} (hP : IsPartitionOn P X) (hx : x ∈ X) :
    ∃ B ∈ P, x ∈ B := mem_sUnion_iff.mp (hP.2.1.symm ▸ hx)

theorem partitionRelation_injective {P Q X : V} (hP : IsPartitionOn P X) (hQ : IsPartitionOn Q X)
    (heq : partitionRelation P X = partitionRelation Q X) : P = Q := by
  have hSub : ∀ S T : V, IsPartitionOn S X → IsPartitionOn T X →
      partitionRelation S X = partitionRelation T X → S ⊆ T := by
    intro S T hS hT hEq B hB
    obtain ⟨x, hxB⟩ := (hS.1 B hB).2
    have hxX := (hS.1 B hB).1 x hxB
    obtain ⟨C, hC, hxC⟩ := hT.block_of_point hxX
    have hBC : B = C := by
      apply subset_antisymm
      · intro y hyB
        have hxy : ⟨x, y⟩ₖ ∈ partitionRelation S X := kpair_mem_partitionRelation.mpr
          ⟨hxX, (hS.1 B hB).1 y hyB, B, hB, hxB, hyB⟩
        obtain ⟨_, _, D, hD, hxD, hyD⟩ := kpair_mem_partitionRelation.mp (hEq ▸ hxy)
        exact (hT.eq_of_common_mem hD hC hxD hxC) ▸ hyD
      · intro y hyC
        have hxy : ⟨x, y⟩ₖ ∈ partitionRelation T X := kpair_mem_partitionRelation.mpr
          ⟨hxX, (hT.1 C hC).1 y hyC, C, hC, hxC, hyC⟩
        obtain ⟨_, _, D, hD, hxD, hyD⟩ := kpair_mem_partitionRelation.mp (hEq.symm ▸ hxy)
        exact (hS.eq_of_common_mem hD hB hxD hxB) ▸ hyD
    exact hBC.symm ▸ hC
  exact subset_antisymm (hSub P Q hP hQ heq) (hSub Q P hQ hP heq.symm)

theorem partitionsOn_cardLE_power_prod (X : V) : partitionsOn X ≤# ℘ (X ×ˢ X) := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (partitionsOn X) (℘ (X ×ˢ X)) (fun P ↦ partitionRelation P X) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  refine ⟨f, hf, ?_⟩
  intro P Q R hPR hQR
  have hP := (mem_of_mem_functions hf hPR).1
  have hQ := (mem_of_mem_functions hf hQR).1
  exact partitionRelation_injective (mem_partitionsOn.mp hP) (mem_partitionsOn.mp hQ)
    (((hGraph P hP R).mp hPR).symm.trans ((hGraph Q hQ R).mp hQR))

/-- Partitions are not literally subsets of ω, but their equivalence
relations can be coded as such. No choice is needed for this bound. -/
theorem partitionsOn_omega_cardLE_power [V ⊧ₘ* 𝗭𝗙] : partitionsOn (ω : V) ≤# ℘ (ω : V) :=
  (partitionsOn_cardLE_power_prod ω).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le.power

/-- The scheduling bound for the CH construction includes two-piece
partitions as well as countably infinite partitions. -/
theorem partitionsOn_omega_cardLE_omegaOne_of_CH [V ⊧ₘ* 𝗭𝗙]
    (hCH : ℘ (ω : V) ≋ hartogs (ω : V)) : partitionsOn (ω : V) ≤# hartogs (ω : V) :=
  partitionsOn_omega_cardLE_power.trans hCH.le

end LO.FirstOrder.SetTheory
