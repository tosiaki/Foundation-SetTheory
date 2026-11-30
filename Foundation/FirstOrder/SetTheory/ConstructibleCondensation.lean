module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalHistories
public import Foundation.FirstOrder.SetTheory.ElementaryCollapseOrdinals
public import Foundation.FirstOrder.SetTheory.ConstructibleStageCharacterization

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A finite fixed sentence asking for every local ordinal's L stage.
Its interpretation is local; soundness will identify its witnesses. -/
def localConstructibleStageClosureSentence : Sentence ℒₛₑₜ :=
  ∀⁰ ((∼ IsOrdinal.dfn) ⋎ (∃⁰ localConstructibleHierarchyFormula))

/-- A finite fixed sentence saying that local L stages cover the carrier. -/
def localConstructibleCoverageSentence : Sentence ℒₛₑₜ :=
  ∀⁰ (∃⁰ (∃⁰ (.rel Language.Set.Rel.mem ![#2,#0] ⋏
    localConstructibleHierarchyFormula.subst ![#0,#1])))

variable {V : Type*} [SetStructure V]

private theorem condensation_notOrdinal {M α : V} (hM : IsTransitive M) (hα : α ∈ M) :
    evalInSet M ![α] Empty.elim (∼ IsOrdinal.dfn) ↔ ¬IsOrdinal α := by
  have h := isOrdinal_membershipBounded.neg.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) ![α] Empty.elim
    (Fin.cases hα (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j)
  exact h.trans (by
    simp only [LogicalConnective.HomClass.map_neg,LogicalConnective.Prop.neg_eq,
      Defined.eval_iff,Matrix.cons_val_zero])

private theorem condensation_stageClosure_raw {M : V} (hM : IsTransitive M) :
    setModelsSentence M localConstructibleStageClosureSentence ↔
      ∀ α ∈ M, ¬IsOrdinal α ∨ ∃ Y ∈ M,
        evalInSet M ![Y,α] Empty.elim localConstructibleHierarchyFormula := by
  rw [setModelsSentence,localConstructibleStageClosureSentence,evalInSet_all_iff]
  apply forall_congr' (fun α ↦ imp_congr_right (fun hα ↦ ?_))
  change evalInSet M ![α] Empty.elim
    ((∼ IsOrdinal.dfn) ⋎ (∃⁰ localConstructibleHierarchyFormula)) ↔ _
  rw [evalInSet_or_iff,condensation_notOrdinal hM hα]
  rfl

private theorem condensation_coverage_raw_aux (M : V) (ψ : Semisentence ℒₛₑₜ 2) :
    evalInSet M ![] Empty.elim
      (∀⁰ (∃⁰ (∃⁰ (.rel Language.Set.Rel.mem ![#2,#0] ⋏ ψ.subst ![#0,#1])))) ↔
      ∀ x ∈ M, ∃ α ∈ M, ∃ Y ∈ M, x ∈ Y ∧
        evalInSet M ![Y,α] Empty.elim ψ := by
  simp only [evalInSet_all_iff,evalInSet_exs_iff]
  apply forall_congr' (fun x ↦ imp_congr_right (fun hx ↦ ?_))
  apply exists_congr (fun α ↦ and_congr_right (fun hα ↦ ?_))
  apply exists_congr (fun Y ↦ and_congr_right (fun hY ↦ ?_))
  rw [evalInSet_and_iff,evalInSet_rel_iff,
    evalInSet_closed_subst M _ _ _
      (Fin.cases hY (Fin.cases hα (Fin.cases hx (fun i ↦ Fin.elim0 i))))]
  have hValues : (fun i : Fin 2 ↦
      ((![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).valm V ![Y,α,x] Empty.elim) =
        ![Y,α] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i
  rw [hValues]
  rfl

private theorem condensation_coverage_raw {M : V} :
    setModelsSentence M localConstructibleCoverageSentence ↔
      ∀ x ∈ M, ∃ α ∈ M, ∃ Y ∈ M, x ∈ Y ∧
        evalInSet M ![Y,α] Empty.elim localConstructibleHierarchyFormula :=
  condensation_coverage_raw_aux M localConstructibleHierarchyFormula

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Sound local hierarchy witnesses suffice to recognize ambient stage
closure. Completeness of that checker inside M, or a ZF model structure
on M, is not assumed. -/
theorem isConstructibleStageClosed_of_localSentences {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M)
    (hStage : setModelsSentence M localConstructibleStageClosureSentence)
    (hCoverage : setModelsSentence M localConstructibleCoverageSentence) :
    IsConstructibleStageClosed M := by
  have hs := (condensation_stageClosure_raw hTrans).mp hStage
  have hc := condensation_coverage_raw.mp hCoverage
  constructor
  · intro α hαM hα
    rcases hs α hαM with hn | ⟨Y,hYM,hEval⟩
    · exact False.elim (hn hα)
    · have hSound := evalInSet_localConstructibleHierarchyFormula_sound
        hTrans hClosed hEmpty ![Y,α]
        (Fin.cases hYM (Fin.cases hαM (fun i ↦ Fin.elim0 i))) hEval
      change IsOrdinal α ∧ Y = constructibleHierarchy α at hSound
      exact hSound.2 ▸ hYM
  · intro x hx
    obtain ⟨α,hαM,Y,hYM,hxY,hEval⟩ := hc x hx
    have hSound := evalInSet_localConstructibleHierarchyFormula_sound
      hTrans hClosed hEmpty ![Y,α]
      (Fin.cases hYM (Fin.cases hαM (fun i ↦ Fin.elim0 i))) hEval
    change IsOrdinal α ∧ Y = constructibleHierarchy α at hSound
    exact ⟨α,hαM,hSound.1,hSound.2 ▸ hxY⟩

theorem setModels_localConstructibleStageClosureSentence_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    setModelsSentence (constructibleHierarchy δ) localConstructibleStageClosureSentence := by
  apply (condensation_stageClosure_raw (constructibleHierarchy_isTransitive hδ.1)).mpr
  intro α hαM
  by_cases hα : IsOrdinal α
  · right
    have hY := (isConstructibleStageClosed_limit hδ).1 α hαM hα
    refine ⟨constructibleHierarchy α,hY,?_⟩
    exact (evalInSet_localConstructibleHierarchyFormula_constructibleHierarchy_limit hδ
      ![constructibleHierarchy α,α]
      (Fin.cases hY (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mpr ⟨hα,rfl⟩
  · exact Or.inl hα

theorem setModels_localConstructibleCoverageSentence_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    setModelsSentence (constructibleHierarchy δ) localConstructibleCoverageSentence := by
  apply condensation_coverage_raw.mpr
  intro x hx
  obtain ⟨α,hαM,hα,hxα⟩ := (isConstructibleStageClosed_limit hδ).2 x hx
  have hY := (isConstructibleStageClosed_limit hδ).1 α hαM hα
  refine ⟨α,hαM,constructibleHierarchy α,hY,hxα,?_⟩
  exact (evalInSet_localConstructibleHierarchyFormula_constructibleHierarchy_limit hδ
    ![constructibleHierarchy α,α]
    (Fin.cases hY (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mpr ⟨hα,rfl⟩

/-- Transfer of two fixed actual sentences supplies the ambient stage
closure of the collapse. Only soundness, not local completeness, is used
on the target of the collapse. -/
theorem IsInternalSetElementarySubset.collapse_isConstructibleStageClosed
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) : IsConstructibleStageClosed (setMembershipCollapse X) := by
  have hA := constructibleHierarchy_isTransitive hδ.1
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  apply isConstructibleStageClosed_of_localSentences (setMembershipCollapse_isTransitive X) hc he
  · exact (hX.collapse_setModelsSentence_iff hA localConstructibleStageClosureSentence).mp
      (setModels_localConstructibleStageClosureSentence_limit hδ)
  · exact (hX.collapse_setModelsSentence_iff hA localConstructibleCoverageSentence).mp
      (setModels_localConstructibleCoverageSentence_limit hδ)

theorem IsInternalSetElementarySubset.collapse_eq_constructibleHierarchy_ordinalPart
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) :
    setMembershipCollapse X = constructibleHierarchy (ordinalPart (setMembershipCollapse X)) :=
  (hX.collapse_isConstructibleStageClosed hδ).eq_constructibleHierarchy
    (setMembershipCollapse_isTransitive X)

/-- Set-sized condensation with the canonical collapse and the original
index bound. Both indices are genuine native ordinals, without Choice. -/
theorem IsInternalSetElementarySubset.collapse_exists_limit_constructibleHierarchy
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧ setMembershipCollapse X = constructibleHierarchy β := by
  have hClosed := hX.collapse_isConstructibleStageClosed hδ
  have hTrans := setMembershipCollapse_isTransitive X
  have hEq := hX.collapse_eq_constructibleHierarchy_ordinalPart hδ
  have hNonzero : ordinalPart (setMembershipCollapse X) ≠ (0 : V) := by
    intro hz
    have he := (hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ).1
    rw [hz,constructibleHierarchy_zero] at hEq
    exact not_mem_empty (hEq ▸ he)
  exact ⟨ordinalPart (setMembershipCollapse X),
    (hClosed.height_zero_or_limit hTrans).resolve_left hNonzero,
    hX.collapse_ordinalPart_subset_constructibleHierarchy hδ.1,hEq⟩

/-- Condensation for arbitrary limit constructible stages: every native
elementary subset is canonically membership-isomorphic to an earlier
limit stage. No local-stage ZF model or axiom of choice is assumed. -/
theorem constructible_condensation {X δ : V} (hδ : IsLimitOrdinal δ)
    (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ)) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧
      setMembershipCollapse X = constructibleHierarchy β ∧
      IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
        (fun y : V ↦ y ∈ constructibleHierarchy β) (setMembershipCollapseMap X) := by
  obtain ⟨β,hβ,hβδ,hEq⟩ := hX.collapse_exists_limit_constructibleHierarchy hδ
  refine ⟨β,hβ,hβδ,hEq,?_⟩
  rw [← hEq]
  exact hX.collapse_isClassMembershipIso (constructibleHierarchy_isTransitive hδ.1)

end LO.FirstOrder.SetTheory
