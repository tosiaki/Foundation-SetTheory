module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderStep
public import Foundation.FirstOrder.SetTheory.WellOrderRestriction
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem godelOrderingLabelOrder_isWellOrderOn :
    IsWellOrderOn (godelOrderingLabelOrder : V) godelOrderingLabelDomain := by
  letI : IsOrdinal (5 : V) := IsOrdinal.nat (ofNat_mem_ω 5)
  letI : IsOrdinal (2 : V) := IsOrdinal.nat (ofNat_mem_ω 2)
  exact orderProd_isWellOrderOn IsOrdinal.wellOrderOn_memRelOn IsOrdinal.wellOrderOn_memRelOn

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Nested product coding gives the argument-first, operation-label-last
well-order, entirely inside the native set-theoretic carriers. -/
theorem godelOrderingCodeOrder_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S) :
    IsWellOrderOn (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S) :=
  orderProd_isWellOrderOn
    (orderProd_isWellOrderOn godelOrderingLabelOrder_isWellOrderOn hR) hR

theorem godelOrderingEvaluation_mem_function (S : V) :
    godelOrderingEvaluation S ∈ range (godelOrderingEvaluation S) ^ godelOrderingCodeDomain S := by
  simpa only [domain_godelOrderingEvaluation] using IsFunction.mem_function (godelOrderingEvaluation S)

/-- Operation-code outputs are exactly the five binary and five unary
primitive outputs. Unary codes use their first argument as the harmless
second argument, so this statement also covers the empty carrier. -/
theorem mem_range_godelOrderingEvaluation {S z : V} :
    z ∈ range (godelOrderingEvaluation S) ↔
      (∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
        ∃ a ∈ S, IsGodelUnaryOutput z a := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := mem_range_iff.mp h
    obtain ⟨hD,hz⟩ := kpair_mem_godelOrderingEvaluation.mp hc
    obtain ⟨p,hp,a,ha,rfl⟩ := mem_prod_iff.mp hD
    obtain ⟨l,hl,b,hb,rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨o,ho,t,ht,rfl⟩ := mem_prod_iff.mp hl
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
    obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 2 t).mp ht
    fin_cases j
    · exact Or.inl ⟨a,ha,b,hb,i,by
        simpa [godelOrderingCodeValue,godelOrderingLabelValue,
          internalGodelBinaryValue_fin] using hz⟩
    · exact Or.inr ⟨a,ha,i,by
        simpa [godelOrderingCodeValue,godelOrderingLabelValue,
          internalGodelUnaryValue_fin] using hz⟩
  · rintro (⟨a,ha,b,hb,i,rfl⟩ | ⟨a,ha,i,rfl⟩)
    · let c : V := ⟨⟨⟨(i.val : V),(0 : V)⟩ₖ,b⟩ₖ,a⟩ₖ
      have hc : c ∈ godelOrderingCodeDomain S := by
        refine kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨?_,hb⟩,ha⟩
        exact kpair_mem_iff.mpr
          ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,by simp⟩
      apply mem_range_iff.mpr
      refine ⟨c,kpair_mem_godelOrderingEvaluation.mpr ⟨hc,?_⟩⟩
      simp only [c,godelOrderingCodeValue,godelOrderingLabelValue,
        kpair.π₁_kpair,kpair.π₂_kpair,ite_true,internalGodelBinaryValue_fin]
    · let c : V := ⟨⟨⟨(i.val : V),(1 : V)⟩ₖ,a⟩ₖ,a⟩ₖ
      have hc : c ∈ godelOrderingCodeDomain S := by
        refine kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨?_,ha⟩,ha⟩
        exact kpair_mem_iff.mpr
          ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,by simp⟩
      apply mem_range_iff.mpr
      refine ⟨c,kpair_mem_godelOrderingEvaluation.mpr ⟨hc,?_⟩⟩
      simp only [c,godelOrderingCodeValue,godelOrderingLabelValue,
        kpair.π₁_kpair,kpair.π₂_kpair,one_ne_zero,ite_false,internalGodelUnaryValue_fin]

theorem godelOrderingNew_subset_range (S : V) :
    godelOrderingNew S ⊆ range (godelOrderingEvaluation S) :=
  fun _ h ↦ (mem_sdiff_iff.mp h).1

theorem godelOrderingNew_disjoint (S : V) : S ∩ godelOrderingNew S = ∅ := by
  apply mem_ext
  intro z
  constructor
  · intro h
    obtain ⟨hz,hnew⟩ := mem_inter_iff.mp h
    exact ((mem_sdiff_iff.mp hnew).2 hz).elim
  · intro h
    exact (not_mem_empty h).elim

/-- Forgetting the order gives exactly the already defined simultaneous
primitive-closure step. No nonempty-carrier exception is needed. -/
theorem godelOrderingStep_carrier (S : V) :
    S ∪ godelOrderingNew S = godelClosureStep S := by
  apply mem_ext
  intro z
  rw [mem_union_iff,mem_godelClosureStep]
  change (z ∈ S ∨ z ∈ range (godelOrderingEvaluation S) \ S) ↔ _
  rw [mem_sdiff_iff,mem_range_godelOrderingEvaluation]
  change (z ∈ S ∨
    (((∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
      ∃ a ∈ S, IsGodelUnaryOutput z a) ∧ z ∉ S)) ↔
    z ∈ S ∨ (∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
      ∃ a ∈ S, IsGodelUnaryOutput z a
  by_cases hz : z ∈ S <;> simp [hz]

/-- Every ordered closure round well-orders the correct next carrier,
with genuine many-to-one operation codes compared by their least code. -/
theorem godelOrderingStep_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S) :
    IsWellOrderOn (godelOrderingStep R S) (godelClosureStep S) := by
  have hCode := godelOrderingCodeOrder_isWellOrderOn hR
  have hImage := hCode.orderedImageOrder (godelOrderingEvaluation_mem_function S)
  have hNew := hImage.restrictTo (godelOrderingNew_subset_range S)
  rw [← godelOrderingStep_carrier S]
  exact orderedUnion_isWellOrderOn hR hNew (godelOrderingNew_disjoint S)

/-- The entire old carrier is an initial segment of its next round.
Only relation support, not a raw-input well-order guard, is used here. -/
theorem godelOrderingStep_endExtension {R S : V} (hR : R ⊆ S ×ˢ S) :
    IsOrderEndExtension R S (godelOrderingStep R S) (godelClosureStep S) := by
  refine ⟨subset_godelClosureStep S,orderedUnionRel_left_subset hR,?_,?_⟩
  · intro x hx y hy
    exact orderedUnionRel_left_iff (godelOrderingNew_disjoint S) hx hy
  · intro x hx y _hy hyx
    exact ((orderedUnionRel_left_predecessor_iff (godelOrderingNew_disjoint S) hx).mp hyx).1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem godelOrderingSeed_disjoint (A : V) : A ∩ ({A} : V) = ∅ := by
  apply mem_ext
  intro z
  constructor
  · intro h
    obtain ⟨hz,hzA⟩ := mem_inter_iff.mp h
    have he := mem_singleton_iff.mp hzA
    exact (mem_irrefl A (he ▸ hz)).elim
  · intro h
    exact (not_mem_empty h).elim

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The carrier itself is the last point of the initial seed, after its
previously ordered elements and before any new operation outputs. -/
theorem godelOrderingSeedOrder_isWellOrderOn {R A : V} (hR : IsWellOrderOn R A) :
    IsWellOrderOn (godelOrderingSeedOrder R A) (A ∪ {A}) :=
  orderedUnion_isWellOrderOn hR (singleton_isWellOrderOn A) (godelOrderingSeed_disjoint A)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem godelOrderingSeedOrder_endExtension {R A : V} (hR : R ⊆ A ×ˢ A) :
    IsOrderEndExtension R A (godelOrderingSeedOrder R A) (A ∪ {A}) := by
  refine ⟨fun x hx ↦ mem_union_iff.mpr (Or.inl hx),orderedUnionRel_left_subset hR,?_,?_⟩
  · intro x hx y hy
    exact orderedUnionRel_left_iff (godelOrderingSeed_disjoint A) hx hy
  · intro x hx y _hy hyx
    exact ((orderedUnionRel_left_predecessor_iff (godelOrderingSeed_disjoint A) hx).mp hyx).1

end LO.FirstOrder.SetTheory
