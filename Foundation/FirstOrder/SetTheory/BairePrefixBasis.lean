module

public import Foundation.FirstOrder.SetTheory.SuslinOperation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite-prefix cylinders refine every Baire open neighborhood. Least
coordinate codes handle nonunique presentations of product cylinders. -/
theorem bairePrefixNeighborhood_refines_open {c O : V}
    (hO : O ∈ Topology.topology (baireSpace : V)) (hcO : c ∈ O) :
    ∃ n ∈ (ω : V), bairePrefixNeighborhood c n ⊆ O := by
  have hF := baireFamily_isTopologicalFamilyOn (V := V)
  have hO' : O ∈ basisTopology
      (finiteIntersections (productSubbasis (baireFamily : V) (ω : V))
        (productSpace (baireFamily : V) (ω : V)))
      (productSpace (baireFamily : V) (ω : V)) := by
    simpa only [topology_baireSpace, productTopology, subbasisTopology] using hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO'
  obtain ⟨U, hU, hcU, hUO⟩ := hLocal c hcO
  obtain ⟨_, H, hH, hFinite, hNe, rfl⟩ := mem_finiteIntersections_iff.mp hU
  letI : IsNonempty H := hNe
  let Cyl : V → V → V := fun n Z ↦ productCylinder (baireFamily : V) (ω : V) n Z
  let Tops : V → V := fun n ↦ Topology.topology ((baireFamily : V) ‘ n)
  letI : ℒₛₑₜ-function₂[V] Cyl := Language.DefinableFunction₄.comp (F := productCylinder)
    (Language.DefinableFunction.const baireFamily) (Language.DefinableFunction.const ω)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
  letI : ℒₛₑₜ-function₁[V] Tops := Language.DefinableFunction₁.comp (F := Topology.topology)
    (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const baireFamily)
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
  obtain ⟨Z, hZ, hQeq⟩ := hSelected Q hQ
  dsimp only [Cyl] at hQeq
  have hcQ := mem_sInter_iff_of_nonempty.mp hcU Q hQ
  have hi : j ‘ Q ∈ n := hBound _ (by
    obtain ⟨i, _, hQi⟩ := exists_of_mem_function hj Q hQ
    rw [value_eq_of_kpair_mem hj hQi]
    exact mem_image_iff.mpr ⟨Q, hQ, hQi⟩)
  obtain ⟨hbFun, hPrefix⟩ := mem_bairePrefixNeighborhood.mp hb
  rw [hQeq] at hcQ ⊢
  obtain ⟨_, hcCoord⟩ := mem_productCylinder_iff.mp hcQ
  apply mem_productCylinder_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [← space_baireSpace, baireSpace_carrier_eq] using hbFun
  · rw [hPrefix _ hi]
    exact hcCoord

end LO.FirstOrder.SetTheory
