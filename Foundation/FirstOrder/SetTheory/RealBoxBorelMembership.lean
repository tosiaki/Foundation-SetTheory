module

public import Foundation.FirstOrder.SetTheory.RealOpenIntervals
public import Foundation.FirstOrder.SetTheory.RealHalfOpenBoxes
public import Foundation.FirstOrder.SetTheory.TopologicalPowers
public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Strict lower rays in the usual real topology. -/
noncomputable def realLowerOpenRay (b : V) : V :=
  {x ∈ (reals : V); realLT x b}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realLowerOpenRay {b x : V} :
    x ∈ realLowerOpenRay b ↔ x ∈ (reals : V) ∧ realLT x b := mem_sep_iff

instance realLowerOpenRay.definable : ℒₛₑₜ-function₁[V] realLowerOpenRay := by
  have hd : ℒₛₑₜ-relation[V] (fun R b ↦ ∀ x,
    x ∈ R ↔ x ∈ (reals : V) ∧ realLT x b) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realLowerOpenRay (v 1) ↔ _
  simp only [mem_ext_iff, mem_realLowerOpenRay]

theorem realLowerOpenRay_mem_topology (b : V) :
    realLowerOpenRay b ∈ Topology.topology (realMetricTopologicalSpace : V) := by
  let H := {U ∈ Topology.topology (realMetricTopologicalSpace : V);
    U ⊆ realLowerOpenRay b}
  have hH : H ⊆ Topology.topology (realMetricTopologicalSpace : V) :=
    fun _ hU ↦ (mem_sep_iff.mp hU).1
  have he : ⋃ˢ H = realLowerOpenRay b := by
    ext x
    constructor
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hU).2 x hxU
    · intro hx
      obtain ⟨hxR, hxb⟩ := mem_realLowerOpenRay.mp hx
      let l := realAdd x (realNeg (realOne : V))
      have hNeg : realLT (realNeg (realOne : V)) realZero := by
        simpa only [realAdd_zero_left (realNeg_mem_reals realOne_mem_reals),
          realAdd_right_neg realOne_mem_reals] using
          realLT_add_right (realZero_lt_realOne (V := V))
            (realNeg_mem_reals (realOne_mem_reals (V := V)))
      have hlx : realLT l x := by
        simpa only [l, realAdd_zero_right hxR] using realLT_add_left hxR hNeg
      have hUR : realOpenInterval l b ⊆ realLowerOpenRay b := by
        intro y hy
        have hy' := mem_realOpenInterval.mp hy
        exact mem_realLowerOpenRay.mpr ⟨hy'.1, hy'.2.2⟩
      exact mem_sUnion_iff.mpr ⟨realOpenInterval l b,
        mem_sep_iff.mpr ⟨realOpenInterval_mem_topology l b, hUR⟩,
        mem_realOpenInterval.mpr ⟨hxR, hlx, hxb⟩⟩
  rw [← he]
  exact realMetricTopologicalSpace_isTopologicalSpace.isTopologyOn.sUnion_mem hH

/-- Coordinate cylinders of open subsets are open in every native power. -/
theorem topologicalPower_openCylinder_mem_topology {T I i U : V}
    (hT : IsTopologicalSpace T) (hi : i ∈ I)
    (hU : U ∈ Topology.topology T) :
    productCylinder (constantTopologicalFamily T I) I i U ∈
      Topology.topology (topologicalPower T I) := by
  have hF : IsTopologicalFamilyOn (constantTopologicalFamily T I) I :=
    constantTopologicalFamily_isTopologicalFamily hT
  have hU' : U ∈ Topology.topology ((constantTopologicalFamily T I) ‘ i) := by
    simpa only [constantTopologicalFamily_value hi, Topology.topology_mk] using hU
  have hC := hF.productCylinder_mem_subbasis hi hU'
  have hO := (productSubbasis_isSubbasis_unconditional
    (constantTopologicalFamily T I) I).mem_subbasisTopology hC
  simpa only [topologicalPower, topology_productTopologicalSpace, productTopology] using hO

/-- Half-open coordinate cylinders are differences of two open ray cylinders.
This direct algebra argument does not use the Borel hierarchy or choice. -/
theorem topologicalPower_halfOpenCylinder_mem_borelSets {I i a b : V}
    (hi : i ∈ I) (ha : a ∈ (reals : V)) :
    productCylinder (constantTopologicalFamily (realMetricTopologicalSpace : V) I)
      I i (realHalfOpenInterval a b) ∈
      borelSets (topologicalPower (realMetricTopologicalSpace : V) I) := by
  let T := (realMetricTopologicalSpace : V)
  let P := topologicalPower T I
  let F := constantTopologicalFamily T I
  let C := productCylinder F I i (realLowerOpenRay b)
  let D := productCylinder F I i (realLowerOpenRay a)
  have hP : IsTopologicalSpace P := topologicalPower_isTopologicalSpace T I
  have hC : C ∈ borelSets P := hP.open_mem_borelSets
    (topologicalPower_openCylinder_mem_topology
      realMetricTopologicalSpace_isTopologicalSpace hi (realLowerOpenRay_mem_topology b))
  have hD : D ∈ borelSets P := hP.open_mem_borelSets
    (topologicalPower_openCylinder_mem_topology
      realMetricTopologicalSpace_isTopologicalSpace hi (realLowerOpenRay_mem_topology a))
  have hSpace : Topology.space P = productSpace F I := by
    simp only [P, topologicalPower, F, space_productTopologicalSpace]
  have he : productCylinder F I i (realHalfOpenInterval a b) =
      C ∩ (Topology.space P \ D) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxI⟩ := mem_productCylinder_iff.mp hx
      obtain ⟨hxiR, haxi, hxib⟩ := mem_realHalfOpenInterval.mp hxI
      refine mem_inter_iff.mpr ⟨mem_productCylinder_iff.mpr
        ⟨hxX, mem_realLowerOpenRay.mpr ⟨hxiR, hxib⟩⟩,
        mem_sdiff_iff.mpr ⟨hSpace.symm ▸ hxX, ?_⟩⟩
      intro hxD
      have hxia := (mem_realLowerOpenRay.mp (mem_productCylinder_iff.mp hxD).2).2
      exact realLT_not_reverse_realLE hxia haxi
    · intro hx
      obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp hx
      obtain ⟨hxX, hxiB⟩ := mem_productCylinder_iff.mp hxC
      obtain ⟨hxiR, hxib⟩ := mem_realLowerOpenRay.mp hxiB
      have hNot : ¬ realLT (x ‘ i) a := by
        intro hxia
        exact (mem_sdiff_iff.mp hxD).2 (mem_productCylinder_iff.mpr
          ⟨hxX, mem_realLowerOpenRay.mpr ⟨hxiR, hxia⟩⟩)
      exact mem_productCylinder_iff.mpr ⟨hxX, mem_realHalfOpenInterval.mpr
        ⟨hxiR, realLE_of_not_reverse_realLT ha hxiR hNot, hxib⟩⟩
  rw [he]
  exact (borelSets_isSigmaAlgebra P).1.inter_mem C hC _
    ((borelSets_isSigmaAlgebra P).1.compl_mem D hD)

/-- An algebra is closed under carrier-relative finite intersections,
including the empty intersection, which is its whole carrier. -/
theorem IsAlgebraOfSubsetsOn.intersectionWithin_mem_of_finite {B X H : V}
    (hB : IsAlgebraOfSubsetsOn B X) (hH : IsFinite H) (hHB : H ⊆ B) :
    intersectionWithin X H ∈ B := by
  have h := finiteSet_induction
    (P := fun H ↦ H ⊆ B → intersectionWithin X H ∈ B) (by definability)
    (by intro _; simpa only [intersectionWithin_empty] using hB.space_mem) (by
      intro U H ih hSub
      have hU : U ∈ B := hSub U (mem_insert.mpr (Or.inl rfl))
      have hH' : H ⊆ B := fun Z hZ ↦ hSub Z (mem_insert.mpr (Or.inr hZ))
      have he : intersectionWithin X (insert U H) = U ∩ intersectionWithin X H := by
        ext x
        simp only [mem_intersectionWithin, mem_inter_iff, mem_insert]
        constructor
        · intro hx
          exact ⟨hx.2 U (Or.inl rfl), hx.1, fun Z hZ ↦ hx.2 Z (Or.inr hZ)⟩
        · rintro ⟨hxU, hxX, hValues⟩
          exact ⟨hxX, fun Z hZ ↦ hZ.elim (fun he ↦ he.symm ▸ hxU) (hValues Z)⟩
      rw [he]
      exact hB.inter_mem U hU _ (ih hH')) hH
  exact h hHB

/-- Every finite-dimensional half-open real box is Borel in the native
Cartesian-power topology, including its empty-dimensional carrier box. -/
theorem realHalfOpenBox_mem_borelSets_of_finite {I a b : V}
    (hI : IsFinite I) (ha : a ∈ realCoordinateSpace I) :
    realHalfOpenBox I a b ∈
      borelSets (topologicalPower (realMetricTopologicalSpace : V) I) := by
  let T := (realMetricTopologicalSpace : V)
  let P := topologicalPower T I
  let F := constantTopologicalFamily T I
  let X := productSpace F I
  have hXEq : X = realCoordinateSpace I := by
    simpa only [topologicalPower, space_productTopologicalSpace, F, X,
      space_realMetricTopologicalSpace, realCoordinateSpace] using
        space_topologicalPower (I := I) realMetricTopologicalSpace_isTopologicalSpace
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I (℘ X) (fun i ↦ productCylinder F I i (realHalfOpenInterval (a ‘ i) (b ‘ i)))
    (Language.DefinableFunction₄.comp (F := productCylinder)
      (Language.DefinableFunction.const F) (Language.DefinableFunction.const I)
      (Language.DefinableFunction.projection 0) (by definability))
    (fun i _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_productCylinder_iff.mp hx).1))
  have hGFinite : IsFinite (g “ I) := hI.image_of_mem_function hg (subset_refl I)
  have hGB : (g “ I) ⊆ borelSets P := by
    intro U hU
    obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hU
    rw [(hGraph i hi U).mp hiU]
    exact topologicalPower_halfOpenCylinder_mem_borelSets hi
      (range_subset_of_mem_function ha _ (value_mem_range ha hi))
  have he : realHalfOpenBox I a b = intersectionWithin (Topology.space P) (g “ I) := by
    have hSpace : Topology.space P = X := by
      simp only [P, topologicalPower, F, X, space_productTopologicalSpace]
    ext x
    constructor
    · intro hx
      obtain ⟨hxSpace, hxValues⟩ := mem_realHalfOpenBox.mp hx
      have hxX : x ∈ X := hXEq.symm ▸ hxSpace
      refine mem_intersectionWithin.mpr ⟨hSpace.symm ▸ hxX, ?_⟩
      intro U hU
      obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hU
      rw [(hGraph i hi U).mp hiU]
      exact mem_productCylinder_iff.mpr ⟨hxX, hxValues i hi⟩
    · intro hx
      obtain ⟨hxSpace, hValues⟩ := mem_intersectionWithin.mp hx
      have hxX : x ∈ X := hSpace ▸ hxSpace
      refine mem_realHalfOpenBox.mpr ⟨hXEq ▸ hxX, ?_⟩
      intro i hi
      exact (mem_productCylinder_iff.mp (hValues _
        (mem_image_iff.mpr ⟨i, hi, (hGraph i hi _).mpr rfl⟩))).2
  rw [he]
  exact (borelSets_isSigmaAlgebra P).1.intersectionWithin_mem_of_finite hGFinite hGB

theorem realHalfOpenBox_mem_borelSets {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (_hb : b ∈ realCoordinateSpace n) :
    realHalfOpenBox n a b ∈
      borelSets (topologicalPower (realMetricTopologicalSpace : V) n) :=
  realHalfOpenBox_mem_borelSets_of_finite (IsFinite.of_mem_ω hn) ha

theorem realHalfOpenBoxes_subset_borelSets {n : V} (hn : n ∈ (ω : V)) :
    realHalfOpenBoxes n ⊆ borelSets (topologicalPower (realMetricTopologicalSpace : V) n) := by
  intro K hK
  rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
  · exact (borelSets_isSigmaAlgebra _).1.empty_mem
  · exact realHalfOpenBox_mem_borelSets hn ha hb

end LO.FirstOrder.SetTheory
