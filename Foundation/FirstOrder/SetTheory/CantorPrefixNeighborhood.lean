module

public import Foundation.FirstOrder.SetTheory.BairePrefixBasis
public import Foundation.FirstOrder.SetTheory.FunctionSuccessorExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem cantorSpace_carrier_eq :
    Topology.space (cantorSpace : V) = (2 : V) ^ (ω : V) := by
  rw [space_cantorSpace, cantorFamily, productSpace_constantDiscreteFamily_omega]

theorem cantorSpace_isHausdorff : IsHausdorff (cantorSpace : V) := by
  simpa only [cantorMetricSpace_topologicalSpace_eq] using
    Metric.topologicalSpace_isHausdorff (cantorMetricSpace_isMetricSpace (V := V))

/-- The native Cantor cylinder fixing a finite initial segment. -/
noncomputable def cantorPrefixNeighborhood (c n : V) : V :=
  {b ∈ (2 : V) ^ (ω : V); ∀ i ∈ n, b ‘ i = c ‘ i}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_cantorPrefixNeighborhood {b c n : V} :
    b ∈ cantorPrefixNeighborhood c n ↔
      b ∈ (2 : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i := mem_sep_iff

instance cantorPrefixNeighborhood.definable : ℒₛₑₜ-function₂[V] cantorPrefixNeighborhood := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U c n ↦
      ∀ b, b ∈ U ↔ b ∈ (2 : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = cantorPrefixNeighborhood (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_cantorPrefixNeighborhood]

theorem cantor_coordinate_cylinder_open {n k : V} (hn : n ∈ (ω : V))
    (hk : k ∈ (2 : V)) :
    productCylinder (cantorFamily : V) (ω : V) n {k} ∈
      Topology.topology (cantorSpace : V) := by
  have hF := cantorFamily_isTopologicalFamilyOn (V := V)
  rw [topology_cantorSpace, productTopology]
  apply (hF.productSubbasis_isSubbasis (inferInstance : IsNonempty (ω : V))).mem_subbasisTopology
  apply hF.productCylinder_mem_subbasis hn
  simpa only [cantorFamily, constantDiscreteFamily_value _ _ _ hn,
    topology_discreteSpace, discreteTopology, mem_power_iff, singleton_subset_iff_mem] using hk

theorem cantorPrefixNeighborhood_open {c n : V}
    (hc : c ∈ (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    cantorPrefixNeighborhood c n ∈ Topology.topology (cantorSpace : V) := by
  let P : V → Prop := fun n ↦ cantorPrefixNeighborhood c n ∈ Topology.topology (cantorSpace : V)
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · have heq : cantorPrefixNeighborhood c (∅ : V) = Topology.space (cantorSpace : V) := by
      rw [cantorSpace_carrier_eq]
      ext b
      simp only [mem_cantorPrefixNeighborhood]
      simp
    simpa only [P, zero_def, heq] using cantorSpace_isTopologicalSpace.space_mem_topology (V := V)
  · intro m hm ih
    have hcm := range_subset_of_mem_function hc _ (value_mem_range hc hm)
    have heq : cantorPrefixNeighborhood c (succ m) = cantorPrefixNeighborhood c m ∩
        productCylinder (cantorFamily : V) (ω : V) m {c ‘ m} := by
      ext b
      simp only [mem_cantorPrefixNeighborhood, mem_inter_iff, mem_productCylinder_iff,
        ← space_cantorSpace, cantorSpace_carrier_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hb, h⟩
        exact ⟨⟨hb, fun i hi ↦ h i (mem_succ_iff.mpr (Or.inr hi))⟩,
          hb, h m (mem_succ_self m)⟩
      · rintro ⟨⟨hb, h⟩, _, hbm⟩
        refine ⟨hb, fun i hi ↦ ?_⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact hbm
        · exact h i hi
    change cantorPrefixNeighborhood c (succ m) ∈ Topology.topology (cantorSpace : V)
    rw [heq]
    exact cantorSpace_isTopologicalSpace.inter_mem ih (cantor_coordinate_cylinder_open hm hcm)

/-- Every open neighborhood of a Cantor point contains an initial-segment
cylinder. Coordinate presentations are chosen by least natural codes. -/
theorem cantorPrefixNeighborhood_refines_open {c O : V}
    (hO : O ∈ Topology.topology (cantorSpace : V)) (hcO : c ∈ O) :
    ∃ n ∈ (ω : V), cantorPrefixNeighborhood c n ⊆ O := by
  have hF := cantorFamily_isTopologicalFamilyOn (V := V)
  have hO' : O ∈ basisTopology
      (finiteIntersections (productSubbasis (cantorFamily : V) (ω : V))
        (productSpace (cantorFamily : V) (ω : V)))
      (productSpace (cantorFamily : V) (ω : V)) := by
    simpa only [topology_cantorSpace, productTopology, subbasisTopology] using hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO'
  obtain ⟨U, hU, hcU, hUO⟩ := hLocal c hcO
  obtain ⟨_, H, hH, hFinite, hNe, rfl⟩ := mem_finiteIntersections_iff.mp hU
  letI : IsNonempty H := hNe
  let Cyl : V → V → V := fun n Z ↦ productCylinder (cantorFamily : V) (ω : V) n Z
  let Tops : V → V := fun n ↦ Topology.topology ((cantorFamily : V) ‘ n)
  letI : ℒₛₑₜ-function₂[V] Cyl := Language.DefinableFunction₄.comp (F := productCylinder)
    (Language.DefinableFunction.const cantorFamily) (Language.DefinableFunction.const ω)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
  letI : ℒₛₑₜ-function₁[V] Tops := Language.DefinableFunction₁.comp (F := Topology.topology)
    (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const cantorFamily)
      (Language.DefinableFunction.projection 0))
  obtain ⟨j, hj, hSelected⟩ := exists_leastCodeSelector
    (I := H) (identity_mem_function (ω : V)) (identity_injective (ω : V))
    (R := fun Q n ↦ ∃ Z ∈ Tops n, Q = Cyl n Z) (by definability) (by
      intro Q hQ
      obtain ⟨_, n, hn, Z, hZ, heq⟩ := (mem_productSubbasis_iff hF).mp (hH Q hQ)
      exact ⟨n, hn, Z, hZ, heq⟩)
  have hIndices := hFinite.image_of_mem_function hj (subset_refl H)
  obtain ⟨n, hn, hBound⟩ := hIndices.bounded_in_omega (image_subset_of_mem_function hj)
  refine ⟨n, hn, fun b hb ↦ hUO b ?_⟩
  apply mem_sInter_iff_of_nonempty.mpr
  intro Q hQ
  obtain ⟨Z, _hZ, hQeq⟩ := hSelected Q hQ
  dsimp only [Cyl] at hQeq
  have hcQ := mem_sInter_iff_of_nonempty.mp hcU Q hQ
  have hi : j ‘ Q ∈ n := hBound _ (by
    obtain ⟨i, _, hQi⟩ := exists_of_mem_function hj Q hQ
    rw [value_eq_of_kpair_mem hj hQi]
    exact mem_image_iff.mpr ⟨Q, hQ, hQi⟩)
  obtain ⟨hbFun, hPrefix⟩ := mem_cantorPrefixNeighborhood.mp hb
  rw [hQeq] at hcQ ⊢
  obtain ⟨_, hcCoord⟩ := mem_productCylinder_iff.mp hcQ
  apply mem_productCylinder_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [← space_cantorSpace, cantorSpace_carrier_eq] using hbFun
  · rw [hPrefix _ hi]
    exact hcCoord

omit [V ⊧ₘ* 𝗭𝗙] in
theorem cantorPrefixNeighborhood_eq_of_values {c d n : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    cantorPrefixNeighborhood c n = cantorPrefixNeighborhood d n := by
  ext b
  simp only [mem_cantorPrefixNeighborhood]
  exact ⟨fun ⟨hb, hv⟩ ↦ ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi)⟩,
    fun ⟨hb, hv⟩ ↦ ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi).symm⟩⟩

end LO.FirstOrder.SetTheory
