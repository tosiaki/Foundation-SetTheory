module

public import Foundation.FirstOrder.SetTheory.BooleanPrincipalCuts

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The embedding formulation of completion. It retains the identification
with the dense copy explicitly, rather than treating B and its image as
equal sets. The earlier `IsBooleanCompletionOn` is the literal-inclusion form. -/
def IsBooleanCompletionEmbedding (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanEmbedding f B D j m c z o J M C Z O ∧
    IsCompleteBooleanAlgebraOn D J M C Z O ∧
    IsDenseBooleanSubalgebraOn (range f) D J M C Z O

instance IsBooleanCompletionEmbedding.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 13 → V ↦ IsBooleanCompletionEmbedding (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanCompletionEmbedding
  apply Language.Definable.and
  · exact IsBooleanEmbedding.definable
  · apply Language.Definable.and
    · exact IsCompleteBooleanAlgebraOn.definable.retraction ![2, 8, 9, 10, 11, 12]
    · unfold IsDenseBooleanSubalgebraOn IsBooleanSubalgebraOn booleanOrder booleanDifference
      definability

/-- The least regular extension is also the intersection of all regular
extensions, with the empty-family intersection interpreted inside P. -/
theorem IsCutPreorderOn.regularize_eq_intersection {P R U : V}
    (h : IsCutPreorderOn P R) (hU : IsDownwardCut P R U) :
    regularizeCut P R U = intersectionWithin P {W ∈ regularCuts P R ; U ⊆ W} := by
  apply subset_antisymm
  · intro x hx
    refine mem_intersectionWithin.mpr ⟨(h.regularize_cut U).1 x hx, ?_⟩
    intro W hW
    obtain ⟨hW, hUW⟩ := mem_sep_iff.mp hW
    exact h.regularize_least hUW (mem_regularCuts.mp hW) x hx
  · intro x hx
    exact (mem_intersectionWithin.mp hx).2 _
      (mem_sep_iff.mpr ⟨mem_regularCuts.mpr (h.regularize_regular U), h.subset_regularize hU⟩)

theorem cutNeg_union (P R U W : V) : cutNeg P R (U ∪ W) = cutNeg P R U ∩ cutNeg P R W := by
  ext x
  simp only [mem_cutNeg, mem_inter_iff, mem_union_iff, not_or, forall_and]
  tauto

theorem mem_cutNeg_iff_disjoint {P R U x : V} :
    x ∈ cutNeg P R U ↔ x ∈ P ∧ principalCut P R x ∩ U = ∅ := by
  rw [mem_cutNeg]
  apply and_congr_right
  intro _
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      obtain ⟨hyC, hyU⟩ := mem_inter_iff.mp hy
      obtain ⟨hyP, hyx⟩ := mem_principalCut.mp hyC
      exact False.elim (h y hyP hyx hyU)
    · intro hy
      exact False.elim (not_mem_empty hy)
  · intro he y hy hyx hyU
    exact not_mem_empty (he ▸ mem_inter_iff.mpr ⟨mem_principalCut.mpr ⟨hy, hyx⟩, hyU⟩)

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem principal_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    principalCut (booleanPositive B z) (booleanOrder B m c z) (j ‘ ⟨a, b⟩ₖ) =
    regularizeCut (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a ∪
       principalCut (booleanPositive B z) (booleanOrder B m c z) b) := by
  unfold regularizeCut
  rw [cutNeg_union, h.neg_principal ha, h.neg_principal hb,
    ← h.principal_meet (h.compl_mem ha) (h.compl_mem hb),
    h.neg_principal (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)),
    h.deMorgan_meet (h.compl_mem ha) (h.compl_mem hb), h.compl_involutive ha, h.compl_involutive hb]

/-- Every internal Boolean algebra has a complete regular-cut algebra and
a dense embedding into it, given by principal cuts. This is choice-free.
The image is the literal dense subalgebra; it is isomorphic to B. -/
theorem exists_regularCut_completion :
    let P := booleanPositive B z
    let R := booleanOrder B m c z
    let Q := regularCuts P R
    ∃ J M C f,
      IsCompleteBooleanAlgebraOn Q J M C ∅ P ∧
      IsBooleanEmbedding f B Q j m c z o J M C ∅ P ∧
      IsDenseBooleanSubalgebraOn (range f) Q J M C ∅ P ∧
      (∀ a ∈ B, f ‘ a = principalCut P R a) ∧
      (∀ U ∈ Q, ∀ W ∈ Q, J ‘ ⟨U, W⟩ₖ = regularizeCut P R (U ∪ W)) ∧
      (∀ U ∈ Q, ∀ W ∈ Q, M ‘ ⟨U, W⟩ₖ = U ∩ W) ∧
      (∀ U ∈ Q, C ‘ U = cutNeg P R U) := by
  let P := booleanPositive B z
  let R := booleanOrder B m c z
  let Q := regularCuts P R
  have hPre := h.positive_cutPreorder
  obtain ⟨J, M, C, hQ, hJv, hMv, hCv⟩ := hPre.regularCuts_algebra h.positive_nonempty
  have hComplete := hPre.regularCuts_complete hQ hMv
  have hPr : ∀ a ∈ B, principalCut P R a ∈ Q := fun a ha ↦ mem_regularCuts.mpr (h.principal_regular ha)
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction B Q (principalCut P R) (by definability) hPr
  have hfv : ∀ a ∈ B, f ‘ a = principalCut P R a :=
    fun a ha ↦ value_eq_of_kpair_mem hf ((hfg a ha _).mpr rfl)
  have hHom : IsBooleanHomomorphism f B Q j m c z o J M C ∅ P := by
    refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hfv z h.zero_mem).trans h.principal_zero
    · exact (hfv o h.one_mem).trans h.principal_one
    · intro a ha b hb
      rw [hfv _ (h.join_mem ha hb), hfv a ha, hfv b hb, hJv _ (hPr a ha) _ (hPr b hb)]
      exact h.principal_join ha hb
    · intro a ha b hb
      rw [hfv _ (h.meet_mem ha hb), hfv a ha, hfv b hb, hMv _ (hPr a ha) _ (hPr b hb)]
      exact h.principal_meet ha hb
    · intro a ha
      rw [hfv _ (h.compl_mem ha), hfv a ha, hCv _ (hPr a ha)]
      exact (h.neg_principal ha).symm
  have hInj : Injective f := by
    intro a b t hat hbt
    have ha := (mem_of_mem_functions hf hat).1
    have hb := (mem_of_mem_functions hf hbt).1
    apply h.principal_injective ha hb
    rw [← hfv a ha, ← hfv b hb]
    exact (value_eq_of_kpair_mem hf hat).trans (value_eq_of_kpair_mem hf hbt).symm
  have hDense : IsDenseBooleanSubalgebraOn (range f) Q J M C ∅ P := by
    refine ⟨hHom.range_isSubalgebra h, ?_⟩
    intro U hU hUNe
    obtain ⟨a, ha, _, hNe, hSub⟩ := h.cut_contains_principal (mem_regularCuts.mp hU).1
      (ne_empty_iff_isNonempty.mp hUNe)
    refine ⟨principalCut P R a, ?_, ne_empty_iff_isNonempty.mpr hNe, ?_⟩
    · rw [← hfv a ha]
      exact value_mem_range hf ha
    · exact (regularCut_order_iff hQ hMv (hPr a ha) hU).mpr hSub
  exact ⟨J, M, C, f, hComplete, ⟨hHom, hInj⟩, hDense, hfv, hJv, hMv, hCv⟩

/-- Packaging the dense image using the earlier literal-subalgebra notion
of completion. No identification of unequal internal sets is implicit. -/
theorem exists_completion_of_isomorphic_copy :
    ∃ A Q J M C Z O f : V,
      IsBooleanCompletionOn A (J ↾ (A ×ˢ A)) (M ↾ (A ×ˢ A)) (C ↾ A) Z O Q J M C ∧
      IsBooleanIsomorphism f B A j m c z o (J ↾ (A ×ˢ A)) (M ↾ (A ×ˢ A)) (C ↾ A) Z O := by
  obtain ⟨J, M, C, f, hQ, hEmb, hDense, _⟩ := h.exists_regularCut_completion
  exact ⟨range f, regularCuts (booleanPositive B z) (booleanOrder B m c z), J, M, C, ∅,
    booleanPositive B z, f, ⟨hQ, hDense, rfl, rfl, rfl⟩, (hEmb.isomorphism_to_range h hQ.1).2⟩

/-- Every Boolean algebra has a completion, with its dense embedding part
of the data. All carriers and maps are internal sets, and AC is not assumed. -/
theorem exists_completion : ∃ D J M C Z O f : V, IsBooleanCompletionEmbedding f B D j m c z o J M C Z O := by
  obtain ⟨J, M, C, f, hQ, hEmb, hDense, _⟩ := h.exists_regularCut_completion
  exact ⟨regularCuts (booleanPositive B z) (booleanOrder B m c z), J, M, C, ∅,
    booleanPositive B z, f, hEmb, hQ, hDense⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
