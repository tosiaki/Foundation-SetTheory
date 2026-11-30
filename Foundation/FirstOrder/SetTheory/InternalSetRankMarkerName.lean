module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedMarkerIteration
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIdentity

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

/-- Include the guard actually present in the canonical successor-name
AST. In particular the fresh argument variable is inside a universal
binder; an unguarded substitution for the name would give a different code. -/
def rankMarkerCanonicalNumeralSucc : Semisentence L 1 :=
  let G := (internalSetClosedGraphGuard (n := 1) (m := 2) ![0]).lMap ι
  let N : Semisentence L 3 := .rel (.inr (.inr ⟨rfl⟩)) ![#0]
  let A := isSucc.nestFormulae (fun i : Fin 2 ↦
    (“#0 = #((![1,0] : Fin 2 → Fin 2) i).succ” : Semisentence ℒₛₑₜ 3))
  ∃⁰ ((∀⁰ (G ➝ N)) ⋏ A.lMap ι)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A call with only variable arguments is precisely the indicated
closed bound renaming. Neither the formula nor its depth is quoted. -/
theorem internalSetPredicateCall_boundIndices {n m : ℕ} (σ : Fin n → Fin m) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetPredicateCall (ω : V) (m : V) p (fun i ↦ internalSetBvar ((σ i).val : V)) =
      internalSetClosedBoundRename σ p := by
  let v (i : Fin n) := internalSetBvar ((σ i).val : V)
  have ht (i : Fin n) : v i ∈ internalSetTerms (ω : V) (m : V) :=
    mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨ofNat_mem_ω _,(mem_natCast_iff_exists_fin m _).mpr ⟨σ i,rfl⟩⟩)
  apply internalSetSubst_eq_of_agree hp (ofNat_mem_ω _) (ofNat_mem_ω _)
    (quoteInternalAssignment_valid v ht).2 (internalSetClosedBoundRenamingMap_mem_function σ)
    (IsInternalAssignment.empty _).2 (IsInternalAssignment.empty _).2 (subset_refl _) (subset_refl _)
  · intro i hi
    obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
    exact (quoteInternalAssignment_value v ht j).trans (internalSetClosedBoundRenamingMap_value σ j).symm
  · exact fun _ h ↦ (not_mem_empty h).elim

/-- Raw interpretation of an identity-argument atom is exactly the
supplied native formula, even at nonstandard depth. -/
theorem internalSetPredicateCall_boundIdentity {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetPredicateCall (ω : V) (n : V) p (fun i : Fin n ↦ internalSetBvar (i.val : V)) = p := by
  trans internalSetClosedBoundRename (fun i : Fin n ↦ i) p
  · exact internalSetPredicateCall_boundIndices (fun i : Fin n ↦ i) hp
  apply internalSetSubst_eq_self hp (D := (∅ : V))
  refine ⟨ofNat_mem_ω n,internalSetClosedBoundRenamingMap_mem_function id,
    (IsInternalAssignment.empty _).2,empty_subset _,?_,fun _ h ↦ (not_mem_empty h).elim⟩
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  exact internalSetClosedBoundRenamingMap_value id j

theorem nativeSetExpansion_value_pure_closed {E : ℕ → Type} (P : {r : ℕ} → E r → V)
    (hP : ∀ {r} (z : E r), IsInternalSetFormula (∅ : V) (r : V) (P z))
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (nativeSetExpansion P hP).value ((φ.lMap (Language.toSetWithRelations E)) : SyntacticSemiformula _ n) =
      quoteSetSemisentence φ := by
  change (nativeSetExpansion P hP).value (Rewriting.emb (φ.lMap _)) = _
  rw [← Semiformula.lMap_emb,nativeSetExpansion_value_lMap]
  induction n with
  | zero => exact quoteFormula_coe_sentence φ
  | succ n ih =>
    have h := ih (∀⁰ φ)
    change quoteFormula setFuncCode setRelCode (natCode (V := V)) (Rew.emb ▹ (∀⁰ φ)) =
      internalSetAll (quoteSetSemisentence φ) at h
    rw [Rewriting.app_all,Rew.q_emb] at h
    exact (kpair_iff.mp h).2

/-- Literal code equality with the independently compiled successor
numeral. The unused binary slots and the new unary slot are independent. -/
theorem rankMarker_value_canonicalNumeralSucc {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    (nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)).value
      (rankMarkerCanonicalNumeralSucc : SyntacticSemiformula L 1) = internalSetSuccName name := by
  let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)
  let G := internalSetClosedGraphGuard (n := 1) (m := 2) ![0]
  let N : Semisentence L 3 := .rel (.inr (.inr ⟨rfl⟩)) ![#0]
  let σ : Fin 2 → Fin 2 := ![1,0]
  let A := isSucc.nestFormulae (fun i : Fin 2 ↦ (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ 3))
  change I.value (Rew.emb ▹ (∃⁰ ((∀⁰ (G.lMap ι ➝ N)) ⋏ A.lMap ι))) = _
  rw [Rewriting.app_exs,Rew.q_emb,LogicalConnective.HomClass.map_and,Rewriting.app_all,Rew.q_emb,
    LogicalConnective.HomClass.map_imply]
  change internalSetExs (internalSetAnd (internalSetAll (internalSetOr (I.value (∼_)) (I.value _))) (I.value _)) = _
  rw [I.value_neg]
  have hg := nativeSetExpansion_value_pure_closed (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn) G
  have ha := nativeSetExpansion_value_pure_closed (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn) A
  change I.value (Rew.emb ▹ G.lMap ι) = _ at hg
  change I.value (Rew.emb ▹ A.lMap ι) = _ at ha
  rw [hg,ha]
  have hN : I.value (Rew.emb ▹ N) = internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast 2) name := by
    change internalSetPredicateCall (ω : V) _ name _ = _
    convert internalSetPredicateCall_boundIndices (fun i : Fin 1 ↦ i.addCast 2) hn using 2
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hN,← internalSetClosedGraphCall_quote (V := V) σ isSucc]
  unfold internalSetSuccName internalSetClosedGraphCall
  rw [show ((1 : ℕ) : V) = succ (0 : V) from rfl,internalSetAllClosure_succ_commute _ zero_mem_ω,
    internalSetAllClosure_zero]
  rfl

section Comparison
variable [s : Structure L V] [Structure.Eq L V]
variable (hr : s.lMap ι = standardStructure V)
include hr

omit [V ⊧ₘ* 𝗭𝗙] [Structure.Eq L V] in
theorem eval_canonicalRankMarkerSucc (e : Fin 1 → V) :
    Semiformula.Eval s e Empty.elim rankMarkerCanonicalNumeralSucc ↔
      Semiformula.Eval s e Empty.elim rankMarkerNumeralSucc := by
  let N := fun x : V ↦ s.rel (.inr (.inr ⟨rfl⟩)) ![x]
  letI : L-predicate[V] N via rankMarkerNumeral := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) Matrix.fun_eq_vec_one).to_iff⟩
  have hg (u : Fin 3 → V) : V ⊧/u (internalSetClosedGraphGuard (n := 1) (m := 2) ![0]) ↔ u 0 = u 1 := by
    simp [internalSetClosedGraphGuard,Matrix.conj]
    rfl
  let σ : Fin 2 → Fin 2 := ![1,0]
  have hs (v : Fin 2 → V) : V ⊧/v isSucc ↔ v 0 = succ (v 1) := by
    rw [val_isSucc_iff]
    exact ⟨fun h ↦ mem_ext_iff.mpr fun x ↦ (h x).trans mem_succ_iff.symm,fun h x ↦ h ▸ mem_succ_iff⟩
  have hA (v : Fin 2 → V) :
      V ⊧/v (isSucc.nestFormulae (fun i : Fin 2 ↦ (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ 3))) ↔
        v 1 = succ (v 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![v 1,v 0] (by simp [σ,Fin.forall_fin_succ])]
    exact hs _
  simp [rankMarkerCanonicalNumeralSucc,rankMarkerNumeralSucc,Semiformula.eval_lMap,hr,hg,hA,hs,N,σ]

end Comparison

theorem expandedZF_proves_rankMarkerCorrectedConclusion :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢
      rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc ➝
      rankMarkerAgree rankMarkerFollowing rankMarkerCanonicalNumeralSucc := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,rankMarkerAgree,eval_canonicalRankMarkerSucc hr]

/-- Interpreting the direct application of a semisentence commutes with
arbitrary native predicate assignment; in particular it only depends on
the fully interpreted code of the applied semisentence. -/
theorem NativeSetRelationAssignment.value_closed_application {K : Language} [K.Relational]
    (I : NativeSetRelationAssignment K V) {k m : ℕ} (P : Semisentence K k)
    (v : Fin k → ClosedSemiterm K m) :
    I.value ((P ⇜ v : Semisentence K m) : SyntacticSemiformula K m) =
      internalSetPredicateCall (ω : V) (m : V) (I.value (P : SyntacticSemiformula K k))
        (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (Rew.emb (v i) : SyntacticSemiterm K m))) := by
  rw [Rewriting.emb_subst_eq_subst_emb]
  exact I.value_operator P (fun i ↦ Rew.emb (v i))

theorem value_rankMarkerAgree_congr (I J : NativeSetRelationAssignment L V)
    (R R' : Semisentence L 2) (N N' : Semisentence L 1)
    (hR : I.value (R : SyntacticSemiformula L 2) = J.value (R' : SyntacticSemiformula L 2))
    (hN : I.value (N : SyntacticSemiformula L 1) = J.value (N' : SyntacticSemiformula L 1)) :
    I.value (rankMarkerAgree R N : SyntacticFormula L) = J.value (rankMarkerAgree R' N' : SyntacticFormula L) := by
  let b : Fin 2 → ClosedSemiterm L 2 := ![#1,#0]
  let u : Fin 1 → ClosedSemiterm L 2 := ![#0]
  have hB : I.value ((R ⇜ b : Semisentence L 2) : SyntacticSemiformula L 2) =
      J.value ((R' ⇜ b : Semisentence L 2) : SyntacticSemiformula L 2) := by
    rw [I.value_closed_application,J.value_closed_application,hR]
  have hU : I.value ((N ⇜ u : Semisentence L 2) : SyntacticSemiformula L 2) =
      J.value ((N' ⇜ u : Semisentence L 2) : SyntacticSemiformula L 2) := by
    rw [I.value_closed_application,J.value_closed_application,hN]
  change I.value (Rew.emb ▹ (∀⁰ (∀⁰ ((∼(R ⇜ b) ⋎ (N ⇜ u)) ⋏ (∼(N ⇜ u) ⋎ (R ⇜ b)))))) =
    J.value (Rew.emb ▹ (∀⁰ (∀⁰ ((∼(R' ⇜ b) ⋎ (N' ⇜ u)) ⋏ (∼(N' ⇜ u) ⋎ (R' ⇜ b))))))
  simp only [Rewriting.app_all,Rew.q_emb,LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_neg]
  change internalSetAll (internalSetAll (internalSetAnd (internalSetOr (I.value (∼_)) (I.value _))
    (internalSetOr (I.value (∼_)) (I.value _)))) =
    internalSetAll (internalSetAll (internalSetAnd (internalSetOr (J.value (∼_)) (J.value _))
    (internalSetOr (J.value (∼_)) (J.value _))))
  rw [I.value_neg,I.value_neg,J.value_neg,J.value_neg,hB,hU]

/-- Consume the exact conclusion of nativeRankMarkerCongruence. The
result has the unchanged agreement template, the next marker in the
first binary slot, and the actual independently generated successor name
in the unary slot. No typing or depth condition is imposed on their ranks. -/
theorem nativeRankMarkerCanonicalSucc {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)
    let J := nativeSetExpansion (rankMarkerBodies next next (internalSetSuccName name))
      (rankMarkerBodies_typed hq hq hn.succName)
    InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc : SyntacticFormula L)) →
      InternalSetZFProvable (J.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula L)) := by
  intro I J h
  have hi := expandedSetZFTheory_replay (rankMarkerBodies prev next name)
    (rankMarkerBodies_typed hp hq hn) expandedZF_proves_rankMarkerCorrectedConclusion
  change InternalSetZFProvable (I.value ((rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc ➝
    rankMarkerAgree rankMarkerFollowing rankMarkerCanonicalNumeralSucc : Sentence L) : SyntacticFormula L)) at hi
  rw [I.value_sentence_imp] at hi
  have hN : J.value (rankMarkerNumeral : SyntacticSemiformula L 1) = internalSetSuccName name := by
    change internalSetPredicateCall (ω : V) _ (internalSetSuccName name) _ = _
    convert internalSetPredicateCall_boundIdentity hn.succName using 2
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  have hCode := value_rankMarkerAgree_congr I J rankMarkerFollowing rankMarkerPrevious
    rankMarkerCanonicalNumeralSucc rankMarkerNumeral rfl ((rankMarker_value_canonicalNumeralSucc hp hq hn).trans hN.symm)
  exact hCode ▸ hi.modusPonens h

end LO.FirstOrder.SetTheory
