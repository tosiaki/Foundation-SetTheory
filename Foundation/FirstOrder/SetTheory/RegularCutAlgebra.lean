module

public import Foundation.FirstOrder.SetTheory.RegularCuts

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
namespace IsCutPreorderOn
variable {P R : V} (h : IsCutPreorderOn P R)
include h

theorem empty_regular : IsRegularCut P R ∅ := by
  letI := h.cutHeyting
  exact ⟨empty_cut, congrArg Subtype.val (Heyting.isRegular_bot
    (α := {U : V // IsDownwardCut P R U}))⟩
theorem whole_regular : IsRegularCut P R P := by
  letI := h.cutHeyting
  exact ⟨whole_cut, congrArg Subtype.val (Heyting.isRegular_top
    (α := {U : V // IsDownwardCut P R U}))⟩
theorem inter_regular {U W : V} (hU : IsRegularCut P R U) (hW : IsRegularCut P R W) :
    IsRegularCut P R (U ∩ W) := by
  letI := h.cutHeyting
  have hu : Heyting.IsRegular (⟨U, hU.1⟩ : {U : V // IsDownwardCut P R U}) := Subtype.ext hU.2
  have hw : Heyting.IsRegular (⟨W, hW.1⟩ : {U : V // IsDownwardCut P R U}) := Subtype.ext hW.2
  exact ⟨inter_cut hU.1 hW.1, congrArg Subtype.val (hu.inf hw)⟩

/-- The regular-cut Boolean algebra, with its actual internal operation graphs. -/
theorem regularCuts_algebra (hP : IsNonempty P) : ∃ J M C,
    IsBooleanAlgebraOn (regularCuts P R) J M C ∅ P ∧
    (∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, J ‘ ⟨U, W⟩ₖ = regularizeCut P R (U ∪ W)) ∧
    (∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, M ‘ ⟨U, W⟩ₖ = U ∩ W) ∧
    (∀ U ∈ regularCuts P R, C ‘ U = cutNeg P R U) := by
  let Q := regularCuts P R
  have hJoin : ∀ U ∈ Q, ∀ W ∈ Q, regularizeCut P R (U ∪ W) ∈ Q :=
    fun U _ W _ ↦ mem_regularCuts.mpr (h.regularize_regular (U ∪ W))
  have hMeet : ∀ U ∈ Q, ∀ W ∈ Q, U ∩ W ∈ Q :=
    fun U hU W hW ↦ mem_regularCuts.mpr (h.inter_regular (mem_regularCuts.mp hU) (mem_regularCuts.mp hW))
  have hNeg : ∀ U ∈ Q, cutNeg P R U ∈ Q :=
    fun U hU ↦ mem_regularCuts.mpr (h.neg_regular (mem_regularCuts.mp hU).1)
  obtain ⟨J, hJ, hJv⟩ := exists_binaryOperation_on Q (fun U W ↦ regularizeCut P R (U ∪ W)) (by definability) hJoin
  obtain ⟨M, hM, hMv⟩ := exists_binaryOperation_on Q (fun U W ↦ U ∩ W) (by definability) hMeet
  obtain ⟨C, hC, hCg⟩ := graph_exists_mem_function_of_definableFunction Q Q (cutNeg P R) (by definability) hNeg
  have hCv : ∀ U ∈ Q, C ‘ U = cutNeg P R U :=
    fun U hU ↦ value_eq_of_kpair_mem hC ((hCg U hU _).mpr rfl)
  letI := h.cutHeyting
  let view : (U : V) → U ∈ Q → Heyting.Regular {U : V // IsDownwardCut P R U} :=
    fun U hU ↦ ⟨⟨U, (mem_regularCuts.mp hU).1⟩, Subtype.ext (mem_regularCuts.mp hU).2⟩
  let val : Heyting.Regular {U : V // IsDownwardCut P R U} → V := fun U ↦ U.val.val
  refine ⟨J, M, C, ?_, hJv, hMv, hCv⟩
  change IsBooleanAlgebraOn Q J M C ∅ P
  refine ⟨hJ, hM, hC, mem_regularCuts.mpr h.empty_regular, mem_regularCuts.mpr h.whole_regular,
    (ne_empty_iff_isNonempty.mpr hP).symm, ?_, ?_, ?_⟩
  · intro U hU W hW
    simp only [hJv, hMv, hU, hW, hJoin, hMeet]
    exact ⟨congrArg val (sup_comm (view U hU) (view W hW)),
      congrArg val (inf_comm (view U hU) (view W hW)),
      congrArg val (sup_inf_self (a := view U hU) (b := view W hW)),
      congrArg val (inf_sup_self (a := view U hU) (b := view W hW))⟩
  · intro U hU W hW T hT
    simp only [hJv, hMv, hU, hW, hT, hJoin, hMeet]
    exact ⟨congrArg val (sup_assoc (view U hU) (view W hW) (view T hT)),
      congrArg val (inf_assoc (view U hU) (view W hW) (view T hT)),
      congrArg val (sup_inf_left (view U hU) (view W hW) (view T hT)),
      congrArg val (inf_sup_left (view U hU) (view W hW) (view T hT))⟩
  · intro U hU
    rw [hCv U hU, hJv U hU _ (hNeg U hU), hMv U hU _ (hNeg U hU)]
    exact ⟨congrArg val (sup_compl_eq_top (x := view U hU)), congrArg val (inf_compl_eq_bot (a := view U hU))⟩

end IsCutPreorderOn

theorem regularCut_order_iff {P R J M C U W : V}
    (hBA : IsBooleanAlgebraOn (regularCuts P R) J M C ∅ P)
    (hMv : ∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, M ‘ ⟨U, W⟩ₖ = U ∩ W)
    (hU : U ∈ regularCuts P R) (hW : W ∈ regularCuts P R) :
    ⟨U, W⟩ₖ ∈ booleanOrder (regularCuts P R) M C ∅ ↔ U ⊆ W := by
  rw [hBA.order_iff_meet_eq hU hW, hMv U hU W hW]
  constructor
  · intro he x hx
    exact (mem_inter_iff.mp (he.symm ▸ hx)).2
  · intro hSub
    ext x
    simp only [mem_inter_iff]
    exact ⟨And.left, fun hx ↦ ⟨hx, hSub x hx⟩⟩

namespace IsCutPreorderOn
variable {P R : V} (h : IsCutPreorderOn P R)
include h

theorem regularCuts_complete {J M C : V}
    (hBA : IsBooleanAlgebraOn (regularCuts P R) J M C ∅ P)
    (hMv : ∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, M ‘ ⟨U, W⟩ₖ = U ∩ W) :
    IsCompleteBooleanAlgebraOn (regularCuts P R) J M C ∅ P := by
  refine ⟨hBA, ?_⟩
  intro H hH
  have hReg : ∀ U ∈ H, IsRegularCut P R U := fun U hU ↦ mem_regularCuts.mp (hH U hU)
  have hUnion : IsDownwardCut P R (⋃ˢ H) := by
    constructor
    · intro x hx
      obtain ⟨U, hU, hx⟩ := mem_sUnion_iff.mp hx
      exact (hReg U hU).1.1 x hx
    · intro x hx y hy hyx
      obtain ⟨U, hU, hx⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨U, hU, (hReg U hU).1.2 x hx y hy hyx⟩
  have hSup := mem_regularCuts.mpr (h.regularize_regular (⋃ˢ H))
  have hInf := mem_regularCuts.mpr (h.intersection_regular hReg)
  refine ⟨⟨regularizeCut P R (⋃ˢ H), ⟨⟨hSup, ?_⟩, ?_⟩⟩,
    ⟨intersectionWithin P H, ⟨⟨hInf, ?_⟩, ?_⟩⟩⟩
  · intro U hU
    exact (regularCut_order_iff hBA hMv (hH U hU) hSup).mpr
      (subset_trans (subset_sUnion_of_mem hU) (h.subset_regularize hUnion))
  · intro W hW
    apply (regularCut_order_iff hBA hMv hSup hW.1).mpr
    apply h.regularize_least _ (mem_regularCuts.mp hW.1)
    intro x hx
    obtain ⟨U, hU, hx⟩ := mem_sUnion_iff.mp hx
    exact (regularCut_order_iff hBA hMv (hH U hU) hW.1).mp (hW.2 U hU) x hx
  · intro U hU
    exact (regularCut_order_iff hBA hMv hInf (hH U hU)).mpr
      (fun x hx ↦ (mem_intersectionWithin.mp hx).2 U hU)
  · intro W hW
    apply (regularCut_order_iff hBA hMv hW.1 hInf).mpr
    intro x hx
    exact mem_intersectionWithin.mpr ⟨(mem_regularCuts.mp hW.1).1.1 x hx, fun U hU ↦
      (regularCut_order_iff hBA hMv hW.1 (hH U hU)).mp (hW.2 U hU) x hx⟩

end IsCutPreorderOn
end LO.FirstOrder.SetTheory
