module

public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments
public import Foundation.FirstOrder.SetTheory.BinarySubsetHull
public import Foundation.FirstOrder.SetTheory.FiniteSubsetCapture
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.WitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every native finite power of a set bounded by an infinite cardinal
has the same upper bound. Native induction includes internally
nonstandard finite lengths and does not enumerate their indices. -/
theorem function_cardLE_of_finite_domain_of_bound {B n ν : V}
    (hn : n ∈ (ω : V)) (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν)
    (hB : B ≤# ν) : B ^ n ≤# ν := by
  have hAll : ∀ n ∈ (ω : V), B ^ n ≤# ν := by
    apply naturalNumber_induction (P := fun n ↦ B ^ n ≤# ν) (by definability)
    · have hZero : B ^ (0 : V) = (1 : V) := by
        ext f
        simp only [mem_function_iff,zero_def,empty_prod,subset_empty_iff_eq_empty,
          not_mem_empty,false_implies,forall_const,and_true,one_def',mem_singleton_iff]
      rw [hZero]
      exact (IsFinite.of_mem_ω one_mem_ω).cardLE_of_omega_subset hων
    · intro k _hk ih
      exact (function_insert_cardLE_prod B k k).trans
        ((ih.prod hB).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le)
  exact hAll n hn

/-- All native finite assignments over a small set form a small set.
The union is indexed by native omega; no external standardness of the
assignment lengths, or countable family of chosen enumerations, occurs. -/
theorem HasChoice.internalFiniteAssignments_cardLE_of_bound (hAC : HasChoice V)
    {B ν : V} (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hB : B ≤# ν) :
    internalFiniteAssignments B ≤# ν := by
  obtain ⟨f,hf,hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (internalFiniteAssignments B)) (fun n ↦ B ^ n)
    (Language.DefinableFunction₂.comp (F := fun x y : V ↦ x ^ y)
      (Language.DefinableFunction.const B) (Language.DefinableFunction.projection 0))
    (by
      intro n hn
      exact mem_power_iff.mpr (fun t ht ↦
        (show IsInternalAssignment B n t from ⟨hn,ht⟩).mem_internalFiniteAssignments))
  have hValue (n : V) (hn : n ∈ (ω : V)) : f ‘ n = B ^ n :=
    value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  have hEqual : internalFiniteAssignments B = ⋃ˢ range f := by
    apply mem_ext
    intro t
    constructor
    · intro ht
      obtain ⟨n,hn,htn⟩ := mem_internalFiniteAssignments_iff_exists.mp ht
      exact mem_sUnion_iff.mpr ⟨f ‘ n,value_mem_range hf hn,
        (hValue n hn).symm ▸ htn⟩
    · intro ht
      obtain ⟨C,hC,htC⟩ := mem_sUnion_iff.mp ht
      exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) t htC
  rw [hEqual]
  apply hAC.sUnion_cardLE_of_bound hν hων
    ((hAC.range_cardLE hf).trans (cardLE_of_subset hων))
  intro C hC
  obtain ⟨n,hnC⟩ := mem_range_iff.mp hC
  have hn := (mem_of_mem_functions hf hnC).1
  have hEq := (value_eq_of_kpair_mem hf hnC).symm.trans (hValue n hn)
  rw [hEq]
  exact function_cardLE_of_finite_domain_of_bound hn hν hων hB

/-- Thin a witness-closed carrier to a small witness-closed subhull.
One set-coded selector is chosen on the realized triggers in the fixed
candidate carrier; subsequent stages are a definable omega iteration
with that selector as a parameter. No class choice is used. -/
theorem exists_small_family_witness_closed_subhull (hAC : HasChoice V)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) {I X A ν : V}
    (hA : IsFamilyWitnessClosed R I A) (hXA : X ⊆ A)
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hI : I ≤# ν) (hX : X ≤# ν) :
    ∃ H, X ⊆ H ∧ H ⊆ A ∧ H ≤# ν ∧ IsFamilyWitnessClosed R I H := by
  letI := hR
  let P (u w : V) : Prop := R (kpair.π₁ u) (kpair.π₂ u) w
  have hP : ℒₛₑₜ-relation[V] P := by unfold P; definability
  let D := sep (I ×ˢ internalFiniteAssignments A) (fun u ↦ ∃ w, P u w) (by
    letI := hP
    definability)
  obtain ⟨g,hg,hChosen⟩ := hAC.select_definable_relation D A P hP (by
    intro u hu
    obtain ⟨hu,hw⟩ := mem_sep_iff.mp hu
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_prod_iff.mp hu
    have hReal : ∃ w, R i t w := by
      simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hw
    simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hA i hi t ht hReal)
  let Z := sep (℘ A) (fun B ↦ B ≤# ν) (by definability)
  let F : V → V := fun B ↦ B ∪ (g “ (D ∩ (I ×ˢ internalFiniteAssignments B)))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hF (B : V) (hB : B ∈ Z) : F B ∈ Z := by
    obtain ⟨hBP,hSize⟩ := mem_sep_iff.mp hB
    have hBA := mem_power_iff.mp hBP
    have hDomain : D ∩ (I ×ˢ internalFiniteAssignments B) ⊆ D :=
      fun _ hu ↦ (mem_inter_iff.mp hu).1
    have hImage := hAC.image_cardLE_of_subset hg hDomain
    have hTriggers : D ∩ (I ×ˢ internalFiniteAssignments B) ≤# ν :=
      (cardLE_of_subset (fun _ hu ↦ (mem_inter_iff.mp hu).2)).trans
        ((hI.prod (hAC.internalFiniteAssignments_cardLE_of_bound hν hων hSize)).trans
          (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le)
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun w hw ↦
      (mem_union_iff.mp hw).elim (hBA w) (image_subset_of_mem_function hg w)),
      hAC.union_cardLE_of_bound hν hων hSize (hImage.trans hTriggers)⟩
  obtain ⟨f,hf,hf0,hfs⟩ := exists_bounded_omega_iteration F hFd
    (mem_sep_iff.mpr ⟨mem_power_iff.mpr hXA,hX⟩ : X ∈ Z) hF
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ Z :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hStep (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) := by
    rw [hfs n hn]
    exact subset_union_left _ _
  have hInc := subsetIncreasing_omega_of_successor hf hStep
  let H := ⋃ˢ range f
  have hHA : H ⊆ A := by
    intro w hw
    obtain ⟨B,hB,hwB⟩ := mem_sUnion_iff.mp hw
    exact mem_power_iff.mp (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).1 w hwB
  have hXH : X ⊆ H := hf0 ▸ subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)
  have hHSize : H ≤# ν := hAC.sUnion_cardLE_of_bound hν hων
    ((hAC.range_cardLE hf).trans (cardLE_of_subset hων))
    (fun B hB ↦ (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).2)
  refine ⟨H,hXH,hHA,hHSize,?_⟩
  intro i hi t ht hReal
  have hωne : (ω : V) ≠ ∅ := by intro he; exact not_mem_empty (he ▸ zero_mem_ω)
  obtain ⟨B,hB,htB⟩ :=
    (hInc.range_directed IsOrdinal.ω hωne).captures_internalFiniteAssignment ht
  obtain ⟨n,hnB⟩ := mem_range_iff.mp hB
  have hn := (mem_of_mem_functions hf hnB).1
  have htN : t ∈ internalFiniteAssignments (f ‘ n) :=
    (value_eq_of_kpair_mem hf hnB).symm ▸ htB
  have htA := internalFiniteAssignments_mono hHA t ht
  have huD : ⟨i,t⟩ₖ ∈ D :=
    mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi,htA⟩,by simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hReal⟩
  have huNext : ⟨i,t⟩ₖ ∈ D ∩ (I ×ˢ internalFiniteAssignments (f ‘ n)) :=
    mem_inter_iff.mpr ⟨huD,kpair_mem_iff.mpr ⟨hi,htN⟩⟩
  have hwImage : g ‘ ⟨i,t⟩ₖ ∈ g “ (D ∩ (I ×ˢ internalFiniteAssignments (f ‘ n))) := by
    obtain ⟨w,_hw,huw⟩ := exists_of_mem_function hg _ huD
    exact (value_eq_of_kpair_mem hg huw).symm ▸ mem_image_iff.mpr ⟨_,huNext,huw⟩
  have hwNext : g ‘ ⟨i,t⟩ₖ ∈ f ‘ (succ n) := by
    rw [hfs n hn]
    exact mem_union_iff.mpr (.inr hwImage)
  refine ⟨g ‘ ⟨i,t⟩ₖ,subset_sUnion_of_mem (value_mem_range hf (ω_succ_closed hn)) _ hwNext,?_⟩
  simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hChosen _ huD

/-- A small witness-closed hull for an indexed definable family, with
an arbitrary infinite cardinal bound on the seed and the index set. -/
theorem exists_small_family_witness_closed_hull (hAC : HasChoice V)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) {ν : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hI : I ≤# ν) (hX : X ≤# ν) :
    ∃ H, X ⊆ H ∧ H ≤# ν ∧ IsFamilyWitnessClosed R I H := by
  obtain ⟨A,hXA,hA⟩ := exists_family_witness_closed_hull R hR I X
  obtain ⟨H,hXH,_hHA,hSize,hClosed⟩ :=
    exists_small_family_witness_closed_subhull hAC R hR hA hXA hν hων hI hX
  exact ⟨H,hXH,hSize,hClosed⟩

/-- A finite or countable indexed family has a witness-closed hull
of size at most the seed together with omega. This is the usual
max(|X|,aleph-zero) bound, stated without identifying sets with cardinals. -/
theorem exists_countable_family_small_witness_closed_hull (hAC : HasChoice V)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V)
    (hI : I ≤# (ω : V)) :
    ∃ H, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧ IsFamilyWitnessClosed R I H := by
  have hCard := hAC.card_spec (X ∪ (ω : V))
  have hων : (ω : V) ⊆ card (X ∪ (ω : V)) :=
    (cardLE_iff_subset_of_isCardinal isCardinal_ω hCard.1).mp
      ((cardLE_of_subset (subset_union_right _ _)).trans hCard.2.ge)
  obtain ⟨H,hXH,hSize,hClosed⟩ := exists_small_family_witness_closed_hull hAC R hR I X
    hCard.1 hων (hI.trans (cardLE_of_subset hων))
    ((cardLE_of_subset (subset_union_left _ _)).trans hCard.2.ge)
  exact ⟨H,hXH,hSize.trans hCard.2.le,hClosed⟩

end LO.FirstOrder.SetTheory
