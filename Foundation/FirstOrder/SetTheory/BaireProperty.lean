module

public import Foundation.FirstOrder.SetTheory.MeagerSets
public import Foundation.FirstOrder.SetTheory.SetSymmetricDifference
public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The Baire property of a subset, distinct from the Baire-space property:
the set agrees with an open set modulo a meager symmetric difference. -/
def HasBaireProperty (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ ∃ U ∈ Topology.topology T,
    IsMeager T (setSymmetricDifference A U)

instance HasBaireProperty.definable : ℒₛₑₜ-relation[V] HasBaireProperty := by
  unfold HasBaireProperty
  definability

noncomputable def bairePropertySets (T : V) : V :=
  {A ∈ ℘ (Topology.space T); HasBaireProperty T A}

@[simp] theorem mem_bairePropertySets {T A : V} :
    A ∈ bairePropertySets T ↔ HasBaireProperty T A := by
  simp only [bairePropertySets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

instance bairePropertySets.definable : ℒₛₑₜ-function₁[V] bairePropertySets := by
  have hd : ℒₛₑₜ-relation[V] (fun B T ↦ ∀ A, A ∈ B ↔ HasBaireProperty T A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = bairePropertySets (v 1) ↔ _
  simp only [mem_ext_iff, mem_bairePropertySets]

theorem IsTopologicalSpace.open_hasBaireProperty {T U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) : HasBaireProperty T U := by
  refine ⟨hT.isTopologyOn.member_subset_space hU, U, hU, ?_⟩
  rw [setSymmetricDifference_self]
  exact IsMeager.empty T

theorem IsMeager.hasBaireProperty {T A : V} (hA : IsMeager T A)
    (hT : IsTopologicalSpace T) : HasBaireProperty T A := by
  refine ⟨hA.1, ∅, hT.empty_mem_topology, ?_⟩
  simpa only [setSymmetricDifference_empty_right] using hA

variable [V ⊧ₘ* 𝗭𝗙]

/-- Replacing the open representative by its closure only adds its
nowhere-dense boundary. This finite modification needs no choice. -/
theorem HasBaireProperty.exists_closed_meager_difference {T A : V}
    (hA : HasBaireProperty T A) (hT : IsTopologicalSpace T) :
    ∃ C, IsClosed T C ∧ IsMeager T (setSymmetricDifference A C) := by
  obtain ⟨U, hU, hDiff⟩ := hA.2
  have hUCl : U ⊆ closure T U := fun x hx ↦
    hT.subset_closure x (mem_inter_iff.mpr ⟨hx, hT.isTopologyOn.member_subset_space hU x hx⟩)
  have hFringe : IsMeager T (setSymmetricDifference U (closure T U)) := by
    rw [setSymmetricDifference_eq_sdiff_of_subset hUCl]
    exact (hT.isNowhereDense_closure_sdiff_of_open hU).meager
  exact ⟨closure T U, hT.closure_isClosed,
    (hDiff.union hFringe).of_subset (setSymmetricDifference_triangle_subset A U (closure T U))⟩

theorem HasBaireProperty.complement {T A : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) : HasBaireProperty T (Topology.space T \ A) := by
  obtain ⟨C, hC, hDiff⟩ := hA.exists_closed_meager_difference hT
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, Topology.space T \ C, hC.complement_mem, ?_⟩
  rw [setSymmetricDifference_relative_complements hA.1 hC.subset_space]
  exact hDiff

/-- Closed sets have the Baire property without an internal choice
assumption, by complementing their open complements. -/
theorem IsClosed.hasBaireProperty {T C : V} (hC : IsClosed T C)
    (hT : IsTopologicalSpace T) : HasBaireProperty T C := by
  have hDouble := (hT.open_hasBaireProperty hC.complement_mem).complement hT
  have hEq : Topology.space T \ (Topology.space T \ C) = C := by
    ext x
    have hxC : x ∈ C → x ∈ Topology.space T := hC.subset_space x
    simp only [mem_sdiff_iff]
    tauto
  exact hEq ▸ hDouble

theorem HasBaireProperty.union {T A B : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) (hB : HasBaireProperty T B) : HasBaireProperty T (A ∪ B) := by
  classical
  obtain ⟨U, hU, hADiff⟩ := hA.2
  obtain ⟨W, hW, hBDiff⟩ := hB.2
  have hOpen : U ∪ W ∈ Topology.topology T := by
    have hFamily : insert U ({W} : V) ⊆ Topology.topology T := by
      intro O hO
      rcases mem_insert.mp hO with rfl | hO
      · exact hU
      · exact (mem_singleton_iff.mp hO).symm ▸ hW
    simpa only [sUnion_insert, sUnion_singleton_eq] using hT.isTopologyOn.sUnion_mem hFamily
  have hSub : setSymmetricDifference (A ∪ B) (U ∪ W) ⊆
      setSymmetricDifference A U ∪ setSymmetricDifference B W := by
    intro x hx
    simp only [mem_setSymmetricDifference, mem_union_iff] at hx ⊢
    tauto
  exact ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hA.1 x) (hB.1 x),
    U ∪ W, hOpen, (hADiff.union hBDiff).of_subset hSub⟩

theorem HasBaireProperty.inter {T A B : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) (hB : HasBaireProperty T B) : HasBaireProperty T (A ∩ B) := by
  have h := ((hA.complement hT).union hT (hB.complement hT)).complement hT
  have hEq : Topology.space T \ ((Topology.space T \ A) ∪ (Topology.space T \ B)) = A ∩ B := by
    ext x
    have hxA : x ∈ A → x ∈ Topology.space T := hA.1 x
    have hxB : x ∈ B → x ∈ Topology.space T := hB.1 x
    simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
    tauto
  simpa only [hEq] using h

/-- Baire-property sets are closed under finite difference without any
internal choice principle. -/
theorem HasBaireProperty.diff {T A B : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) (hB : HasBaireProperty T B) :
    HasBaireProperty T (A \ B) := by
  have hInter := hA.inter hT (hB.complement hT)
  have hEq : A ∩ (Topology.space T \ B) = A \ B := by
    ext x
    have hxSpace := hA.1 x
    simp only [mem_inter_iff, mem_sdiff_iff]
    tauto
  exact hEq ▸ hInter

/-- A set between a Baire-property lower set and a carrier-contained upper
set has the Baire property when their difference is meager. This finite
completion step needs no internal choice principle. -/
theorem HasBaireProperty.of_meager_sandwich {T L A H : V}
    (hL : HasBaireProperty T L) (hT : IsTopologicalSpace T)
    (hHSpace : H ⊆ Topology.space T) (hBelow : L ⊆ A) (hAbove : A ⊆ H)
    (hGap : IsMeager T (H \ L)) : HasBaireProperty T A := by
  have hDiff : IsMeager T (A \ L) := hGap.of_subset (by
    intro x hx
    obtain ⟨hxA, hxNotL⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hAbove x hxA, hxNotL⟩)
  have hUnion := hL.union hT (hDiff.hasBaireProperty hT)
  have hEq : L ∪ (A \ L) = A := by
    ext x
    have hxBelow := hBelow x
    simp only [mem_union_iff, mem_sdiff_iff]
    tauto
  rw [hEq] at hUnion
  exact ⟨subset_trans hAbove hHSpace, hUnion.2⟩

/-- Countable choice selects one open representative per member of the
countable family; their union is open and their error union is meager. -/
theorem hasBaireProperty_sUnion {T H : V} (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hCount : H ≤# (ω : V))
    (hEach : ∀ A ∈ H, HasBaireProperty T A) : HasBaireProperty T (⋃ˢ H) := by
  let R : V → V → Prop := fun A U ↦ IsMeager T (setSymmetricDifference A U)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation
    (Y := Topology.topology T) hCount R hR (fun A hA ↦ (hEach A hA).2)
  have hDiffDef : ℒₛₑₜ-function₁[V] (fun A ↦ setSymmetricDifference A (f ‘ A)) :=
    Language.DefinableFunction₂.comp (F := setSymmetricDifference) (.projection 0)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0))
  obtain ⟨d, hd, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (meagerSets T) (fun A ↦ setSymmetricDifference A (f ‘ A)) hDiffDef
    (fun A hA ↦ mem_meagerSets.mpr (hChosen A hA))
  have hDiffVal : ∀ A ∈ H, d ‘ A = setSymmetricDifference A (f ‘ A) :=
    fun A hA ↦ value_eq_of_kpair_mem hd ((hGraph A hA _).mpr rfl)
  have hError := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hd)
    (fun C hC ↦ mem_meagerSets.mp (range_subset_of_mem_function hd C hC))
  refine ⟨?_, ⋃ˢ range f, hT.isTopologyOn.sUnion_mem (range_subset_of_mem_function hf), ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (hEach A hA).1 x hxA
  · exact hError.of_subset (setSymmetricDifference_sUnion_range_subset hf hd hDiffVal)

theorem IsTopologicalSpace.bairePropertySets_isAlgebra {T : V} (hT : IsTopologicalSpace T) :
    IsAlgebraOfSubsetsOn (bairePropertySets T) (Topology.space T) where
  subset_space := fun _ hA ↦ (mem_bairePropertySets.mp hA).1
  empty_mem := mem_bairePropertySets.mpr (hT.open_hasBaireProperty hT.empty_mem_topology)
  space_mem := mem_bairePropertySets.mpr (hT.open_hasBaireProperty hT.space_mem_topology)
  union_mem := fun _ hA _ hB ↦ mem_bairePropertySets.mpr
    ((mem_bairePropertySets.mp hA).union hT (mem_bairePropertySets.mp hB))
  inter_mem := fun _ hA _ hB ↦ mem_bairePropertySets.mpr
    ((mem_bairePropertySets.mp hA).inter hT (mem_bairePropertySets.mp hB))
  compl_mem := fun _ hA ↦ mem_bairePropertySets.mpr ((mem_bairePropertySets.mp hA).complement hT)

theorem IsTopologicalSpace.bairePropertySets_isSigmaAlgebra {T : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V) :
    IsSigmaAlgebraOfSubsetsOn (bairePropertySets T) (Topology.space T) :=
  ⟨hT.bairePropertySets_isAlgebra, fun _ hH hCount ↦
    mem_bairePropertySets.mpr (hasBaireProperty_sUnion hT hCC hCount
      (fun A hA ↦ mem_bairePropertySets.mp (hH A hA)))⟩

theorem IsTopologicalSpace.borelSets_subset_bairePropertySets {T : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V) :
    borelSets T ⊆ bairePropertySets T :=
  generatedSigmaAlgebra_least (hT.bairePropertySets_isSigmaAlgebra hCC)
    (fun _ hU ↦ mem_bairePropertySets.mpr (hT.open_hasBaireProperty hU))

theorem IsTopologicalSpace.borel_hasBaireProperty {T A : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V) (hA : A ∈ borelSets T) :
    HasBaireProperty T A :=
  mem_bairePropertySets.mp (hT.borelSets_subset_bairePropertySets hCC A hA)

end LO.FirstOrder.SetTheory
