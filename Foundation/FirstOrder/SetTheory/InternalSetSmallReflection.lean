module

public import Foundation.FirstOrder.SetTheory.WitnessClosedHullCardinality
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.InternalSetHFEncoding
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A valid prepend is independent of an enlargement of its carrier.
Both graphs have the same native domain and the same values. -/
theorem assignmentPrepend_eq_of_carrier_subset {H A n v w : V}
    (hHA : H ⊆ A) (hv : IsInternalAssignment H n v) (hw : w ∈ H) :
    assignmentPrepend H n w v = assignmentPrepend A n w v := by
  have hvA : IsInternalAssignment A n v :=
    ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
  have hLeft := mem_function_of_mem_function_of_subset (hv.prepend hw).2 hHA
  have hRight := (hvA.prepend (hHA w hw)).2
  have hValues (i : V) (hi : i ∈ succ n) :
      (assignmentPrepend H n w v) ‘ i = (assignmentPrepend A n w v) ‘ i := by
    rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
    · rw [assignmentPrepend_zero hv hw,assignmentPrepend_zero hvA (hHA w hw)]
    · rw [assignmentPrepend_succ hv hw hj,assignmentPrepend_succ hvA (hHA w hw) hj]
  letI := IsFunction.of_mem hRight
  apply function_ext hLeft hRight
  intro i hi y _hy hiy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hRight).symm ▸ hi)).mp
  exact (hValues i hi).symm.trans (value_eq_of_kpair_mem hLeft hiy)

/-- Native hereditarily finite sets are countable under explicit AC.
This is a native omega union of internally finite stages, not an
external enumeration of standard finite sets. -/
theorem HasChoice.cumulativeHierarchy_omega_cardLE_omega (hAC : HasChoice V) :
    cumulativeHierarchy (ω : V) ≤# (ω : V) := by
  obtain ⟨f,hf,hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (cumulativeHierarchy (ω : V))) cumulativeHierarchy
    cumulativeHierarchy.definable (by
      intro n hn
      exact mem_power_iff.mpr (cumulativeHierarchy_mono (IsOrdinal.nat hn) IsOrdinal.ω
        (IsOrdinal.ω.transitive n hn)))
  have hValue n (hn : n ∈ (ω : V)) : f ‘ n = cumulativeHierarchy n :=
    value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  have hEqual : cumulativeHierarchy (ω : V) = ⋃ˢ range f := by
    apply mem_ext
    intro x
    constructor
    · intro hx
      obtain ⟨n,hn,hxn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
      exact mem_sUnion_iff.mpr ⟨f ‘ n,value_mem_range hf hn,(hValue n hn).symm ▸ hxn⟩
    · intro hx
      obtain ⟨B,hB,hxB⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf B hB) x hxB
  rw [hEqual]
  apply hAC.sUnion_cardLE_of_bound isCardinal_ω (fun _ hi ↦ hi) (hAC.range_cardLE hf)
  intro B hB
  obtain ⟨n,hnB⟩ := mem_range_iff.mp hB
  have hn := (mem_of_mem_functions hf hnB).1
  have hEq := (value_eq_of_kpair_mem hf hnB).symm.trans (hValue n hn)
  rw [hEq]
  exact (isFinite_cumulativeHierarchy_of_mem_omega hn).cardLE_of_omega_subset (fun _ hi ↦ hi)

private def reflectionBodyEval (A i t w : V) : Prop :=
  InternalSetEval A ∅ ∅ (assignmentPrepend A (domain t) w t) (kpair.π₁ i)

private instance reflectionBodyEval.definable : ℒₛₑₜ-relation₄[V] reflectionBodyEval := by
  unfold reflectionBodyEval
  exact Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₁.comp (F := domain) (Language.DefinableFunction.projection 2))
      (Language.DefinableFunction.projection 3)
      (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 1))

/-- Witnesses and counterexamples for a native body code in a fixed
set carrier. Indices are pairs (body, polarity) and are separate from
the parameter tuple; the hull need not contain its syntax codes. -/
def internalSetReflectionWitness (A i t w : V) : Prop :=
  w ∈ A ∧ ((kpair.π₂ i = (0 : V) ∧
      InternalSetEval A ∅ ∅ (assignmentPrepend A (domain t) w t) (kpair.π₁ i)) ∨
    (kpair.π₂ i = (1 : V) ∧
      ¬ InternalSetEval A ∅ ∅ (assignmentPrepend A (domain t) w t) (kpair.π₁ i)))

instance internalSetReflectionWitness.definable :
    ℒₛₑₜ-relation₄[V] internalSetReflectionWitness := by
  change ℒₛₑₜ-relation₄[V] (fun A i t w ↦
    w ∈ A ∧ ((kpair.π₂ i = (0 : V) ∧ reflectionBodyEval A i t w) ∨
      (kpair.π₂ i = (1 : V) ∧ ¬ reflectionBodyEval A i t w)))
  apply Language.Definable.and
  · definability
  · apply Language.Definable.or
    · apply Language.Definable.and
      · definability
      · exact Language.DefinableRel₄.comp (P := reflectionBodyEval)
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 1)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 3)
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.not
        exact Language.DefinableRel₄.comp (P := reflectionBodyEval)
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 1)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 3)

private instance reflectionWitness_fixed_definable (A : V) :
    ℒₛₑₜ-relation₃[V] (internalSetReflectionWitness A) :=
  Language.DefinableRel₄.comp (P := internalSetReflectionWitness)
    (Language.DefinableFunction.const A)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

private instance reflectionEval_fixed_definable (A : V) :
    ℒₛₑₜ-relation[V] (fun v p ↦ InternalSetEval A ∅ ∅ v p) :=
  Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.const A)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Witness and counterexample closure implies reflection of every
native semisentence in a set-sized ambient carrier. Bound contexts and
formula codes may be internally nonstandard. No ambient truth predicate
or external syntax decoding occurs in this native grammar induction. -/
theorem internalSetEval_iff_of_reflectionWitness_closed {H A n p v : V}
    (hHA : H ⊆ A)
    (hClosed : IsFamilyWitnessClosed (internalSetReflectionWitness A)
      (cumulativeHierarchy (ω : V) ×ˢ (2 : V)) H)
    (hp : IsInternalSetFormula (∅ : V) n p) (hv : IsInternalAssignment H n v) :
    InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p := by
  classical
  have hAll : ∀ v, IsInternalAssignment H n v →
      (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ v, IsInternalAssignment H n v →
        (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p))
      (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_rel hv hr ht hu,internalSetEval_rel hvA hr ht hu]
    · intro n r t u _hn hr ht hu v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_nrel hv hr ht hu,internalSetEval_nrel hvA hr ht hu]
    · intro n _hn v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hvA)
    · intro n _hn v _hv
      simp only [internalSetEval_falsum]
    · intro n p q hp hq ihp ihq v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_and hv hp hq,internalSetEval_and hvA hp hq,ihp v hv,ihq v hv]
    · intro n p q hp hq ihp ihq v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_or hv hp hq,internalSetEval_or hvA hp hq,ihp v hv,ihq v hv]
    · intro n p _hn hp ih v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      have hIndex : ⟨p,(1 : V)⟩ₖ ∈ cumulativeHierarchy (ω : V) ×ˢ (2 : V) :=
        kpair_mem_iff.mpr ⟨hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),by simp⟩
      have hI (w : V) (hw : w ∈ H) :
          InternalSetEval H ∅ ∅ (assignmentPrepend H n w v) p ↔
            InternalSetEval A ∅ ∅ (assignmentPrepend A n w v) p := by
        rw [← assignmentPrepend_eq_of_carrier_subset hHA hv hw]
        exact ih _ (hv.prepend hw)
      rw [internalSetEval_all hv hp,internalSetEval_all hvA hp]
      constructor
      · intro hHAll w hw
        by_contra hBad
        have hEx : ∃ z, internalSetReflectionWitness A ⟨p,(1 : V)⟩ₖ v z := by
          refine ⟨w,?_⟩
          simpa [internalSetReflectionWitness,hv.domain_eq] using And.intro hw hBad
        obtain ⟨z,hz,hzR⟩ := hClosed _ hIndex v hv.mem_internalFiniteAssignments hEx
        have hzBad : ¬ InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
          have hz' : z ∈ A ∧ ¬ InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
            simpa [internalSetReflectionWitness,hv.domain_eq] using hzR
          exact hz'.2
        exact hzBad ((hI z hz).mp (hHAll z hz))
      · intro hAAll w hw
        exact (hI w hw).mpr (hAAll w (hHA w hw))
    · intro n p _hn hp ih v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hHA⟩
      have hIndex : ⟨p,(0 : V)⟩ₖ ∈ cumulativeHierarchy (ω : V) ×ˢ (2 : V) :=
        kpair_mem_iff.mpr ⟨hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),by simp⟩
      have hI (w : V) (hw : w ∈ H) :
          InternalSetEval H ∅ ∅ (assignmentPrepend H n w v) p ↔
            InternalSetEval A ∅ ∅ (assignmentPrepend A n w v) p := by
        rw [← assignmentPrepend_eq_of_carrier_subset hHA hv hw]
        exact ih _ (hv.prepend hw)
      rw [internalSetEval_exs hv hp,internalSetEval_exs hvA hp]
      constructor
      · rintro ⟨w,hw,hP⟩
        exact ⟨w,hHA w hw,(hI w hw).mp hP⟩
      · rintro ⟨w,hw,hP⟩
        have hEx : ∃ z, internalSetReflectionWitness A ⟨p,(0 : V)⟩ₖ v z := by
          refine ⟨w,?_⟩
          simpa [internalSetReflectionWitness,hv.domain_eq] using And.intro hw hP
        obtain ⟨z,hz,hzR⟩ := hClosed _ hIndex v hv.mem_internalFiniteAssignments hEx
        have hzP : InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
          have hz' : z ∈ A ∧ InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
            simpa [internalSetReflectionWitness,hv.domain_eq] using hzR
          exact hz'.2
        exact ⟨z,hz,(hI z hz).mpr hzP⟩
  exact hAll v hv

/-- A small native elementary subset of a fixed set carrier, for all
native closed-free formula codes and all native finite assignments.
Only explicit set choice is used; syntax codes need not lie in the hull. -/
theorem exists_internalSet_small_reflecting_subset (hAC : HasChoice V) {A X : V}
    (hXA : X ⊆ A) :
    ∃ H, X ⊆ H ∧ H ⊆ A ∧ H ≤# (X ∪ (ω : V)) ∧
      ∀ n p, IsInternalSetFormula (∅ : V) n p →
        ∀ v, IsInternalAssignment H n v →
          (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p) := by
  let I := cumulativeHierarchy (ω : V) ×ˢ (2 : V)
  have hI : I ≤# (ω : V) :=
    ((hAC.cumulativeHierarchy_omega_cardLE_omega).prod
      ((IsFinite.of_mem_ω two_mem_ω).cardLE_of_omega_subset (fun _ hi ↦ hi))).trans
        (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (fun _ hi ↦ hi)).le
  have hA : IsFamilyWitnessClosed (internalSetReflectionWitness A) I A := by
    intro i _hi t _ht hEx
    obtain ⟨w,hw⟩ := hEx
    exact ⟨w,hw.1,hw⟩
  have hCard := hAC.card_spec (X ∪ (ω : V))
  have hων : (ω : V) ⊆ card (X ∪ (ω : V)) :=
    (cardLE_iff_subset_of_isCardinal isCardinal_ω hCard.1).mp
      ((cardLE_of_subset (subset_union_right _ _)).trans hCard.2.ge)
  obtain ⟨H,hXH,hHA,hSize,hClosed⟩ := exists_small_family_witness_closed_subhull hAC
    (internalSetReflectionWitness A) (reflectionWitness_fixed_definable A) hA hXA hCard.1 hων
    (hI.trans (cardLE_of_subset hων))
    ((cardLE_of_subset (subset_union_left _ _)).trans hCard.2.ge)
  exact ⟨H,hXH,hHA,hSize.trans hCard.2.le,fun _ _ hp _ hv ↦
    internalSetEval_iff_of_reflectionWitness_closed hHA hClosed hp hv⟩

/-- Uniform native elementarity for two set-sized membership structures.
This is one definable relation on internal sets, including native codes
and assignments of internally nonstandard finite arities. -/
def IsInternalSetElementarySubset (H A : V) : Prop :=
  H ⊆ A ∧ ∀ n p, IsInternalSetFormula (∅ : V) n p →
    ∀ v, IsInternalAssignment H n v →
      (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p)

instance IsInternalSetElementarySubset.definable :
    ℒₛₑₜ-relation[V] IsInternalSetElementarySubset := by
  unfold IsInternalSetElementarySubset
  apply Language.Definable.and
  · definability
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel₃.comp (P := IsInternalSetFormula)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.projection 0)
    · apply Language.Definable.all
      apply Language.Definable.imp
      · exact Language.DefinableRel₃.comp (P := IsInternalAssignment)
          (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 0)
      · apply Language.Definable.biconditional
        · exact Language.DefinableRel₅.comp (P := InternalSetEval)
            (Language.DefinableFunction.projection 3)
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.projection 1)
        · exact Language.DefinableRel₅.comp (P := InternalSetEval)
            (Language.DefinableFunction.projection 4)
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.projection 1)

/-- The small set-relative reflection theorem in its uniform definable
predicate form, ready for ambient Separation and Replacement. -/
theorem exists_internalSet_small_elementary_subset (hAC : HasChoice V) {A X : V}
    (hXA : X ⊆ A) :
    ∃ H, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧ IsInternalSetElementarySubset H A := by
  obtain ⟨H,hXH,hHA,hSize,hReflect⟩ := exists_internalSet_small_reflecting_subset hAC hXA
  exact ⟨H,hXH,hSize,⟨hHA,hReflect⟩⟩

end LO.FirstOrder.SetTheory
