module

public import Foundation.FirstOrder.SetTheory.RealOpenIntervals
public import Foundation.FirstOrder.SetTheory.RealHalfOpenBoxes
public import Foundation.FirstOrder.SetTheory.CoordinateSubsetProducts
public import Foundation.FirstOrder.SetTheory.TopologicalPowers
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite products of coordinatewise open subsets are open in the native
Cartesian-power topology. The carrier is adjoined to the finite cylinder
family before intersection, so the empty-dimensional product is included
uniformly and no choice principle is used. -/
theorem coordinateSubsetProduct_mem_topology_of_finite {T I K : V}
    (hT : IsTopologicalSpace T) (hI : IsFinite I)
    (hEach : ∀ i ∈ I, K ‘ i ∈ Topology.topology T) :
    coordinateSubsetProduct (Topology.space T) I K ∈
      Topology.topology (topologicalPower T I) := by
  let F := constantTopologicalFamily T I
  let X := productSpace F I
  have hF : IsTopologicalFamilyOn F I := constantTopologicalFamily_isTopologicalFamily hT
  have hXEq : X = (Topology.space T) ^ I := by
    simpa only [topologicalPower, space_productTopologicalSpace, F, X] using
      space_topologicalPower (I := I) hT
  have hTop : IsTopologicalSpace (topologicalPower T I) := topologicalPower_isTopologicalSpace T I
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I (℘ X) (fun i ↦ productCylinder F I i (K ‘ i))
    (Language.DefinableFunction₄.comp (F := productCylinder)
      (Language.DefinableFunction.const F) (Language.DefinableFunction.const I)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.const K) (Language.DefinableFunction.projection 0)))
    (fun i _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_productCylinder_iff.mp hx).1))
  have hCylinder (i : V) (hi : i ∈ I) :
      productCylinder F I i (K ‘ i) ∈ Topology.topology (topologicalPower T I) := by
    have hCSub : productCylinder F I i (K ‘ i) ∈ productSubbasis F I := by
      apply hF.productCylinder_mem_subbasis hi
      simpa only [F, constantTopologicalFamily_value hi, Topology.topology_mk] using hEach i hi
    have hCOpen := (productSubbasis_isSubbasis_unconditional F I).mem_subbasisTopology hCSub
    simpa only [topologicalPower, topology_productTopologicalSpace, productTopology, F, X]
      using hCOpen
  let H := insert X (g “ I)
  have hHFinite : IsFinite H := by
    have he : H = {X} ∪ (g “ I) := by
      ext U
      simp only [H, mem_insert, mem_union_iff, mem_singleton_iff]
    rw [he]
    exact (IsFinite.singleton X).union (hI.image_of_mem_function hg (subset_refl I))
  have hHNonempty : IsNonempty H := ⟨X, mem_insert.mpr (Or.inl rfl)⟩
  letI : IsNonempty H := hHNonempty
  have hHOpen : H ⊆ Topology.topology (topologicalPower T I) := by
    intro U hU
    rcases mem_insert.mp hU with he | hUG
    · subst U
      simpa only [topologicalPower, space_productTopologicalSpace, F, X] using
        hTop.space_mem_topology
    · obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hUG
      rw [(hGraph i hi U).mp hiU]
      exact hCylinder i hi
  have he : coordinateSubsetProduct (Topology.space T) I K = ⋂ˢ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxFun, hValues⟩ := mem_coordinateSubsetProduct.mp hx
      have hxX : x ∈ X := hXEq.symm ▸ hxFun
      apply mem_sInter_iff_of_nonempty.mpr
      intro U hU
      rcases mem_insert.mp hU with he | hUG
      · exact he.symm ▸ hxX
      · obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hUG
        rw [(hGraph i hi U).mp hiU]
        exact mem_productCylinder_iff.mpr ⟨hxX, hValues i hi⟩
    · intro hx
      have hxX : x ∈ X := mem_sInter_iff_of_nonempty.mp hx X (mem_insert.mpr (Or.inl rfl))
      refine mem_coordinateSubsetProduct.mpr ⟨hXEq ▸ hxX, ?_⟩
      intro i hi
      have hCH : productCylinder F I i (K ‘ i) ∈ H := mem_insert.mpr (Or.inr
        (mem_image_iff.mpr ⟨i, hi, (hGraph i hi _).mpr rfl⟩))
      exact (mem_productCylinder_iff.mp (mem_sInter_iff_of_nonempty.mp hx _ hCH)).2
  rw [he]
  exact hTop.isTopologyOn.sInter_mem_of_finite_nonempty hHOpen hHFinite hHNonempty

/-- A function-coded Cartesian product of bounded open real intervals. -/
noncomputable def realOpenBox (I a b : V) : V :=
  {x ∈ realCoordinateSpace I; ∀ i ∈ I, x ‘ i ∈ realOpenInterval (a ‘ i) (b ‘ i)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realOpenBox {I a b x : V} :
    x ∈ realOpenBox I a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realOpenInterval (a ‘ i) (b ‘ i) := mem_sep_iff

instance realOpenBox.definable : ℒₛₑₜ-function₃[V] realOpenBox := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K I a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realOpenInterval (a ‘ i) (b ‘ i)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realOpenBox (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realOpenBox]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realOpenBox_subset_space (I a b : V) : realOpenBox I a b ⊆ realCoordinateSpace I :=
  fun _ hx ↦ (mem_realOpenBox.mp hx).1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realOpenBox_empty_dimension (a b : V) :
    realOpenBox ∅ a b = realCoordinateSpace (∅ : V) := by
  ext x
  simp only [mem_realOpenBox]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ False.elim (not_mem_empty hi)⟩⟩

theorem realOpenBox_mem_topology_of_finite {I a b : V} (hI : IsFinite I) :
    realOpenBox I a b ∈ Topology.topology (topologicalPower (realMetricTopologicalSpace : V) I) := by
  obtain ⟨K, hK, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I (℘ (reals : V)) (fun i ↦ realOpenInterval (a ‘ i) (b ‘ i)) (by definability)
    (fun i _ ↦ mem_power_iff.mpr (realOpenInterval_subset_reals (a ‘ i) (b ‘ i)))
  have hValue (i : V) (hi : i ∈ I) : K ‘ i = realOpenInterval (a ‘ i) (b ‘ i) :=
    value_eq_of_kpair_mem hK ((hGraph i hi _).mpr rfl)
  have hEach : ∀ i ∈ I, K ‘ i ∈ Topology.topology (realMetricTopologicalSpace : V) := by
    intro i hi
    rw [hValue i hi]
    exact realOpenInterval_mem_topology _ _
  have hOpen := coordinateSubsetProduct_mem_topology_of_finite
    realMetricTopologicalSpace_isTopologicalSpace hI hEach
  have he : coordinateSubsetProduct (Topology.space (realMetricTopologicalSpace : V)) I K =
      realOpenBox I a b := by
    ext x
    simp only [mem_coordinateSubsetProduct, mem_realOpenBox,
      space_realMetricTopologicalSpace, realCoordinateSpace]
    constructor
    · rintro ⟨hx, hValues⟩
      exact ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hValues i hi⟩
    · rintro ⟨hx, hValues⟩
      exact ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hValues i hi⟩
  simpa only [he] using hOpen

theorem realOpenBox_mem_topology {n a b : V} (hn : n ∈ (ω : V)) :
    realOpenBox n a b ∈ Topology.topology (topologicalPower (realMetricTopologicalSpace : V) n) :=
  realOpenBox_mem_topology_of_finite (IsFinite.of_mem_ω hn)

theorem realOpenBox_subset_realHalfOpenBox (I a b : V) :
    realOpenBox I a b ⊆ realHalfOpenBox I a b := by
  intro x hx
  obtain ⟨hxSpace, hValues⟩ := mem_realOpenBox.mp hx
  refine mem_realHalfOpenBox.mpr ⟨hxSpace, ?_⟩
  intro i hi
  exact realOpenInterval_subset_realHalfOpenInterval _ _ (x ‘ i) (hValues i hi)

/-- A half-open box is contained in an open enlarged box if each lower face
moves strictly outwards and each upper face does not move inwards. -/
theorem realHalfOpenBox_subset_realOpenBox {I a b l u : V}
    (hLower : ∀ i ∈ I, realLT (l ‘ i) (a ‘ i))
    (hUpper : ∀ i ∈ I, realLE (b ‘ i) (u ‘ i)) :
    realHalfOpenBox I a b ⊆ realOpenBox I l u := by
  intro x hx
  obtain ⟨hxSpace, hValues⟩ := mem_realHalfOpenBox.mp hx
  refine mem_realOpenBox.mpr ⟨hxSpace, ?_⟩
  intro i hi
  exact realHalfOpenInterval_subset_realOpenInterval (hLower i hi) (hUpper i hi)
    (x ‘ i) (hValues i hi)

end LO.FirstOrder.SetTheory
