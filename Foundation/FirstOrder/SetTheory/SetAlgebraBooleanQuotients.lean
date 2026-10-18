module

public import Foundation.FirstOrder.SetTheory.BooleanSetDistributivity
public import Foundation.FirstOrder.SetTheory.BooleanQuotientCompleteness
public import Foundation.FirstOrder.SetTheory.SetSymmetricDifference
public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaHull

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Boolean algebra data calibrated to the literal set operations on an
algebra of subsets. The carrier must be nontrivial, as required by the
repository's Boolean algebra interface. -/
structure IsSetBooleanAlgebraOn (S X j m c : V) : Prop where
  algebra : IsBooleanAlgebraOn S j m c ∅ X
  sets : IsAlgebraOfSubsetsOn S X
  join_eq : ∀ a ∈ S, ∀ b ∈ S, j ‘ ⟨a, b⟩ₖ = a ∪ b
  meet_eq : ∀ a ∈ S, ∀ b ∈ S, m ‘ ⟨a, b⟩ₖ = a ∩ b
  compl_eq : ∀ a ∈ S, c ‘ a = X \ a

instance IsSetBooleanAlgebraOn.definable : ℒₛₑₜ-relation₅[V] IsSetBooleanAlgebraOn := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S X j m c ↦
      IsBooleanAlgebraOn S j m c ∅ X ∧ IsAlgebraOfSubsetsOn S X ∧
      (∀ a ∈ S, ∀ b ∈ S, j ‘ ⟨a, b⟩ₖ = a ∪ b) ∧
      (∀ a ∈ S, ∀ b ∈ S, m ‘ ⟨a, b⟩ₖ = a ∩ b) ∧
      (∀ a ∈ S, c ‘ a = X \ a)) := by
    apply Language.Definable.and
    · exact Language.Definable.substitution
        (f := ![fun v : Fin 5 → V ↦ v 0, fun v ↦ v 2, fun v ↦ v 3,
          fun v ↦ v 4, fun _ ↦ (∅ : V), fun v ↦ v 1])
        IsBooleanAlgebraOn.definable (by
          intro i
          fin_cases i <;> first
            | exact Language.DefinableFunction.projection _
            | exact Language.DefinableFunction.const _)
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.and
        · definability
        · apply Language.Definable.and <;> definability
  apply hd.of_iff
  intro v
  exact ⟨fun h ↦ ⟨h.algebra, h.sets, h.join_eq, h.meet_eq, h.compl_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem IsAlgebraOfSubsetsOn.exists_setBooleanAlgebra {S X : V}
    (hSets : IsAlgebraOfSubsetsOn S X) (hX : IsNonempty X) :
    ∃ j m c, IsSetBooleanAlgebraOn S X j m c := by
  obtain ⟨j, m, c, hAlgebra, hj, hm, hc⟩ := hSets.exists_booleanAlgebra hX
  exact ⟨j, m, c, hAlgebra, hSets, hj, hm, hc⟩

namespace IsSetBooleanAlgebraOn
variable {S X j m c : V} (h : IsSetBooleanAlgebraOn S X j m c)
include h

theorem difference_eq {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    booleanDifference m c a b = a \ b := by
  unfold booleanDifference
  rw [h.meet_eq a ha _ (h.algebra.compl_mem hb), h.compl_eq b hb]
  ext x
  have hxX := h.sets.subset_space a ha x
  simp only [mem_inter_iff, mem_sdiff_iff]
  tauto

theorem symmDiff_eq {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    booleanSymmDiff j m c a b = setSymmetricDifference a b := by
  unfold booleanSymmDiff
  rw [h.join_eq _ (h.algebra.difference_mem ha hb) _ (h.algebra.difference_mem hb ha),
    h.difference_eq ha hb, h.difference_eq hb ha]
  rfl

theorem order_iff_subset {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ⟨a, b⟩ₖ ∈ booleanOrder S m c ∅ ↔ a ⊆ b :=
  h.algebra.set_order_iff_subset h.meet_eq ha hb

/-- A proper set ideal restricts to a proper Boolean ideal on any literal
set algebra containing the empty set and the whole carrier. -/
theorem restricted_ideal {I : V} (hI : IsIdealOn I X) :
    IsBooleanIdealOn (I ∩ S) S j m c ∅ X := by
  refine ⟨fun a ha ↦ (mem_inter_iff.mp ha).2,
    mem_inter_iff.mpr ⟨hI.empty_mem, h.sets.empty_mem⟩, ?_, ?_, ?_⟩
  · intro hx
    exact hI.space_not_mem (mem_inter_iff.mp hx).1
  · intro a ha b hb
    obtain ⟨haI, haS⟩ := mem_inter_iff.mp ha
    obtain ⟨hbI, hbS⟩ := mem_inter_iff.mp hb
    rw [h.join_eq a haS b hbS]
    exact mem_inter_iff.mpr ⟨hI.union_mem a haI b hbI, h.sets.union_mem a haS b hbS⟩
  · intro a ha b hb hba
    obtain ⟨haI, haS⟩ := mem_inter_iff.mp ha
    exact mem_inter_iff.mpr ⟨hI.downward a haI b ((h.order_iff_subset hb haS).mp hba), hb⟩

/-- An existing literal union in the source algebra is its Boolean join;
no completeness assumption for other families is needed. -/
theorem union_isJoin {H : V} (hHS : H ⊆ S) (hUnion : ⋃ˢ H ∈ S) :
    IsBooleanJoin S m c ∅ H (⋃ˢ H) := by
  refine ⟨⟨hUnion, ?_⟩, ?_⟩
  · intro a ha
    exact (h.order_iff_subset (hHS a ha) hUnion).mpr (subset_sUnion_of_mem ha)
  · intro d hd
    apply (h.order_iff_subset hUnion hd.1).mpr
    intro x hx
    obtain ⟨a, ha, hxA⟩ := mem_sUnion_iff.mp hx
    exact (h.order_iff_subset (hHS a ha) hd.1).mp (hd.2 a ha) x hxA

/-- Carrier-relative intersection represents an existing Boolean meet,
including the empty family whose intersection is the carrier. -/
theorem intersection_isMeet {H : V} (hHS : H ⊆ S) (hInter : intersectionWithin X H ∈ S) :
    IsBooleanMeet S m c ∅ H (intersectionWithin X H) := by
  refine ⟨⟨hInter, ?_⟩, ?_⟩
  · intro a ha
    exact (h.order_iff_subset hInter (hHS a ha)).mpr
      (fun x hx ↦ (mem_intersectionWithin.mp hx).2 a ha)
  · intro d hd
    apply (h.order_iff_subset hd.1 hInter).mpr
    intro x hx
    refine mem_intersectionWithin.mpr ⟨h.sets.subset_space d hd.1 x hx, ?_⟩
    intro a ha
    exact (h.order_iff_subset hd.1 (hHS a ha)).mp (hd.2 a ha) x hx

/-- Canonical ideal relation membership is exactly literal symmetric
difference membership in the ambient set ideal. -/
theorem idealRelation_iff_symmDiff_mem (I : V) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ⟨a, b⟩ₖ ∈ booleanIdealRelation (I ∩ S) S j m c ↔ setSymmetricDifference a b ∈ I := by
  have hSymmMem : booleanSymmDiff j m c a b ∈ S :=
    h.algebra.join_mem (h.algebra.difference_mem ha hb) (h.algebra.difference_mem hb ha)
  simp only [mem_booleanIdealRelation, ha, hb, true_and, mem_inter_iff, hSymmMem, and_true]
  rw [h.symmDiff_eq ha hb]

omit h in
/-- Kernel equality reads quotient zero as ambient ideal membership. -/
theorem quotient_zero_iff_mem {I Z π a : V} (_h : IsSetBooleanAlgebraOn S X j m c)
    (hKer : booleanKernel π S Z = I ∩ S) (ha : a ∈ S) : π ‘ a = Z ↔ a ∈ I := by
  have hEq : a ∈ booleanKernel π S Z ↔ a ∈ I := by
    rw [hKer, mem_inter_iff]
    simp only [ha, and_true]
  simpa only [mem_booleanKernel, ha, true_and] using hEq

variable [V ⊧ₘ* 𝗭𝗙]

/-- Literal sigma-algebra closure supplies countable Boolean joins and
meets without selecting representatives or invoking choice. -/
theorem sigmaComplete (hSigma : IsSigmaAlgebraOfSubsetsOn S X) :
    IsSigmaCompleteBooleanAlgebraOn S j m c ∅ X := by
  refine ⟨h.algebra, ?_⟩
  intro H hHS hCount
  exact ⟨⟨⋃ˢ H, h.union_isJoin hHS (hSigma.2 H hHS hCount)⟩,
    ⟨intersectionWithin X H, h.intersection_isMeet hHS (hSigma.intersectionWithin_mem hHS hCount)⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem sigmaComplete_restricted_ideal {I : V}
    (hSigma : IsSigmaAlgebraOfSubsetsOn S X) (hSigmaI : IsSigmaCompleteIdealOn I X) :
    IsSigmaCompleteBooleanIdealOn (I ∩ S) S j m c ∅ X := by
  refine ⟨h.restricted_ideal hSigmaI.1, ?_⟩
  intro H hH hCount b hJoin
  have hHS : H ⊆ S := fun a ha ↦ (mem_inter_iff.mp (hH a ha)).2
  have hHI : H ⊆ I := fun a ha ↦ (mem_inter_iff.mp (hH a ha)).1
  have hUnionS := hSigma.2 H hHS hCount
  have hEq := h.algebra.booleanJoin_unique hJoin (h.union_isJoin hHS hUnionS)
  rw [hEq]
  exact mem_inter_iff.mpr ⟨hSigmaI.2 H hHI hCount, hUnionS⟩

/-- Quotient order is literal set difference modulo the given kernel.
Onto-ness is not needed for this pointwise characterization. -/
theorem quotient_order_iff_sdiff_mem {I Q J M C Z O π a b : V}
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π S Q j m c ∅ X J M C Z O)
    (hKer : booleanKernel π S Z = I ∩ S) (ha : a ∈ S) (hb : b ∈ S) :
    ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder Q M C Z ↔ a \ b ∈ I := by
  have hDiffMem := h.algebra.difference_mem ha hb
  have hOrder := hπ.difference_mem_kernel_iff h.algebra hQ ha hb
  rw [hKer, mem_inter_iff] at hOrder
  have hOrderI : ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder Q M C Z ↔ booleanDifference m c a b ∈ I := by
    simpa only [hDiffMem, and_true] using hOrder.symm
  simpa only [h.difference_eq ha hb] using hOrderI

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Identical quotient fibers are exactly literal symmetric differences
in the ambient ideal. Only the homomorphism and its kernel are used; no
family of source representatives or choice principle is required. -/
theorem quotient_eq_iff_symmDiff_mem {I Q J M C Z O π a b : V}
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π S Q j m c ∅ X J M C Z O)
    (hKer : booleanKernel π S Z = I ∩ S) (ha : a ∈ S) (hb : b ∈ S) :
    π ‘ a = π ‘ b ↔ setSymmetricDifference a b ∈ I := by
  have hSymmMem : booleanSymmDiff j m c a b ∈ S :=
    h.algebra.join_mem (h.algebra.difference_mem ha hb) (h.algebra.difference_mem hb ha)
  have hMapDiff (a b : V) (ha : a ∈ S) (hb : b ∈ S) :
      π ‘ (booleanDifference m c a b) = booleanDifference M C (π ‘ a) (π ‘ b) := by
    unfold booleanDifference
    rw [hπ.map_meet ha (h.algebra.compl_mem hb), hπ.map_compl hb]
  have hMap : π ‘ (booleanSymmDiff j m c a b) = booleanSymmDiff J M C (π ‘ a) (π ‘ b) := by
    unfold booleanSymmDiff
    rw [hπ.map_join (h.algebra.difference_mem ha hb) (h.algebra.difference_mem hb ha),
      hMapDiff a b ha hb, hMapDiff b a hb ha]
  letI := hQ.carrierAlgebra
  let u : {q : V // q ∈ Q} := ⟨π ‘ a, hπ.value_mem ha⟩
  let v : {q : V // q ∈ Q} := ⟨π ‘ b, hπ.value_mem hb⟩
  have hZero : booleanSymmDiff J M C (π ‘ a) (π ‘ b) = Z ↔ π ‘ a = π ‘ b := by
    constructor
    · intro hz
      have he : symmDiff u v = ⊥ := Subtype.ext hz
      exact congrArg Subtype.val (symmDiff_eq_bot.mp he)
    · intro he
      have hSub : u = v := Subtype.ext he
      exact congrArg Subtype.val (symmDiff_eq_bot.mpr hSub)
  have hFiber : booleanSymmDiff j m c a b ∈ booleanKernel π S Z ↔ π ‘ a = π ‘ b := by
    simp only [mem_booleanKernel, hSymmMem, true_and, hMap, hZero]
  rw [hKer, mem_inter_iff] at hFiber
  have hFiberI : π ‘ a = π ‘ b ↔ booleanSymmDiff j m c a b ∈ I := by
    simpa only [hSymmMem, and_true] using hFiber.symm
  simpa only [h.symmDiff_eq ha hb] using hFiberI

end IsSetBooleanAlgebraOn
end LO.FirstOrder.SetTheory
