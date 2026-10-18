module

public import Foundation.FirstOrder.SetTheory.BorelSeparation
public import Foundation.FirstOrder.SetTheory.BairePrefixNeighborhood

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The child cylinder obtained by specifying one further coordinate. -/
noncomputable def bairePrefixChild (c n k : V) : V :=
  {b ∈ bairePrefixNeighborhood c n; b ‘ n = k}

@[simp] theorem mem_bairePrefixChild {b c n k : V} :
    b ∈ bairePrefixChild c n k ↔ b ∈ bairePrefixNeighborhood c n ∧ b ‘ n = k := mem_sep_iff

instance bairePrefixChild.definable : ℒₛₑₜ-function₃[V] bairePrefixChild := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C c n k ↦ ∀ b,
      b ∈ C ↔ b ∈ bairePrefixNeighborhood c n ∧ b ‘ n = k) := by definability
  apply hd.of_iff
  intro v
  change v 0 = bairePrefixChild (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_bairePrefixChild]

/-- The image of a prefix cylinder is the countable union of its child
images. The decomposition itself uses only ZF. -/
theorem exists_bairePrefixChild_image_family {f X c n : V}
    (hf : f ∈ X ^ ((ω : V) ^ (ω : V))) (hn : n ∈ (ω : V)) :
    ∃ H, H ≤# (ω : V) ∧ ⋃ˢ H = image f (bairePrefixNeighborhood c n) ∧
      (∀ C ∈ H, C ⊆ X) ∧
      ∀ C ∈ H, ∃ k ∈ (ω : V), C = image f (bairePrefixChild c n k) := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) (fun k ↦ image f (bairePrefixChild c n k)) (by definability) (by
      intro k hk
      apply mem_power_iff.mpr
      intro x hx
      obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
      exact (mem_of_mem_functions hf hbx).2)
  have hVal : ∀ k ∈ (ω : V), g ‘ k = image f (bairePrefixChild c n k) :=
    fun k hk ↦ value_eq_of_kpair_mem hg ((hGraph k hk _).mpr rfl)
  refine ⟨range g, range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hg, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
      have hk := (mem_of_mem_functions hg hkC).1
      have he := value_eq_of_kpair_mem hg hkC
      rw [← he, hVal k hk] at hxC
      obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hxC
      exact mem_image_iff.mpr ⟨b, (mem_bairePrefixChild.mp hb).1, hbx⟩
    · intro hx
      obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
      have hbFun := (mem_bairePrefixNeighborhood.mp hb).1
      have hk := range_subset_of_mem_function hbFun _ (value_mem_range hbFun hn)
      apply mem_sUnion_iff.mpr
      refine ⟨g ‘ (b ‘ n), value_mem_range hg hk, ?_⟩
      rw [hVal _ hk]
      exact mem_image_iff.mpr ⟨b, mem_bairePrefixChild.mpr ⟨hb, rfl⟩, hbx⟩
  · intro C hC
    exact mem_power_iff.mp (range_subset_of_mem_function hg C hC)
  · intro C hC
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions hg hkC).1
    exact ⟨k, hk, (value_eq_of_kpair_mem hg hkC).symm.trans (hVal k hk)⟩

/-- An inseparable pair of prefix images has an inseparable pair of
one-coordinate refinements, under countable choice. -/
theorem exists_inseparable_bairePrefixChildren (hCC : HasCountableChoice V)
    {T f g c d n : V}
    (hf : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)))
    (hg : g ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V))) (hn : n ∈ (ω : V))
    (hNot : ¬ BorelSeparated T (image f (bairePrefixNeighborhood c n))
      (image g (bairePrefixNeighborhood d n))) :
    ∃ k ∈ (ω : V), ∃ l ∈ (ω : V),
      ¬ BorelSeparated T (image f (bairePrefixChild c n k))
        (image g (bairePrefixChild d n l)) := by
  obtain ⟨H, hH, heH, hHX, hPiecesH⟩ := exists_bairePrefixChild_image_family (c := c) hf hn
  obtain ⟨K, hK, heK, hKX, hPiecesK⟩ := exists_bairePrefixChild_image_family (c := d) hg hn
  have hUnions : ¬ BorelSeparated T (⋃ˢ H) (⋃ˢ K) := by
    rwa [heH, heK]
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_not_borelSeparated_of_sUnions hCC hH hK hHX hKX hUnions
  obtain ⟨k, hk, rfl⟩ := hPiecesH A hA
  obtain ⟨l, hl, rfl⟩ := hPiecesK B hB
  exact ⟨k, hk, l, hl, hAB⟩

end LO.FirstOrder.SetTheory
