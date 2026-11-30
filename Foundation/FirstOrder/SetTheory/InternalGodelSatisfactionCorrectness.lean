module

public import Foundation.FirstOrder.SetTheory.InternalGodelSatisfactionCompilation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

private theorem code_mem {A n v : V} (hv : IsInternalAssignment A n v) :
    internalGodelTupleCode n v ∈ internalGodelTupleProduct n A :=
  (mem_internalGodelTupleProduct_iff_exists hv.1 A _).mpr ⟨v,hv.2,rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bound_term {n t : V} (ht : IsInternalSetTerm (∅ : V) n t) :
    ∃ i ∈ n, t = internalSetBvar i := by
  rcases ht.2 with h | ⟨x,hx,_⟩
  · exact h
  · exact False.elim (not_mem_empty hx)

private theorem coordinate_pair {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n)
    (env z x : V) :
    ⟨z,x⟩ₖ ∈ internalGodelEval env (internalGodelCoordinateExpr n i) ↔
      z ∈ internalGodelTupleProduct n (env ‘ (0 : V)) ∧ x = internalGodelTupleRead i z := by
  rw [mem_eval_internalGodelCoordinateExpr hn hi]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj h
    exact ⟨ht,rfl⟩
  · rintro ⟨hz,rfl⟩
    exact ⟨z,hz,rfl⟩

theorem internalGodelSatAtomTemplate_valid (r : Language.Set.Rel 2)
    {n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) :
    IsInternalGodelExpression (1 : V) (internalGodelSatAtomTemplate r n i j) :=
  (godelAtomicSieveExpr (V := V) r).internalCode_valid _
    (Fin.cases (internalGodelTupleProductExpr_valid hn)
      (Fin.cases (internalGodelCoordinateExpr_valid hn (IsOrdinal.ω.transitive _ hn _ hi))
        (Fin.cases (internalGodelCoordinateExpr_valid hn (IsOrdinal.ω.transitive _ hn _ hj))
          (fun k ↦ Fin.elim0 k))))

theorem mem_eval_internalGodelSatAtomTemplate (r : Language.Set.Rel 2)
    {n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (env z : V) :
    z ∈ internalGodelEval env (internalGodelSatAtomTemplate r n i j) ↔
      z ∈ internalGodelTupleProduct n (env ‘ (0 : V)) ∧
        (standardStructure V).rel r ![internalGodelTupleRead i z,internalGodelTupleRead j z] := by
  rw [internalGodelSatAtomTemplate,GodelExpr.eval_internalCode]
  have hValues : (fun k : Fin 3 ↦ internalGodelEval env
      (![internalGodelTupleProductExpr n,internalGodelCoordinateExpr n i,
        internalGodelCoordinateExpr n j] k)) =
      ![internalGodelTupleProduct n (env ‘ (0 : V)),
        internalGodelEval env (internalGodelCoordinateExpr n i),
        internalGodelEval env (internalGodelCoordinateExpr n j)] := by
    funext k
    exact Fin.cases (eval_internalGodelTupleProductExpr hn env)
      (Fin.cases rfl (Fin.cases rfl (fun l ↦ Fin.elim0 l))) k
  rw [hValues,mem_eval_godelAtomicSieveExpr]
  constructor
  · rintro ⟨hz,x,y,hx,hy,hRel⟩
    have hX := (coordinate_pair hn hi env z x).mp hx
    have hY := (coordinate_pair hn hj env z y).mp hy
    exact ⟨hz,hX.2 ▸ (hY.2 ▸ hRel)⟩
  · rintro ⟨hz,hRel⟩
    exact ⟨hz,internalGodelTupleRead i z,internalGodelTupleRead j z,
      (coordinate_pair hn hi env _ _).mpr ⟨hz,rfl⟩,
      (coordinate_pair hn hj env _ _).mpr ⟨hz,rfl⟩,hRel⟩

theorem internalGodelSatAtom_valid {n r i j : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) :
    IsInternalGodelExpression (1 : V) (internalGodelSatAtom n r i j) := by
  unfold internalGodelSatAtom
  split_ifs <;> exact internalGodelSatAtomTemplate_valid _ hn hi hj

theorem internalGodelSatAtom_subset {n r i j : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (env : V) :
    internalGodelEval env (internalGodelSatAtom n r i j) ⊆
      internalGodelTupleProduct n (env ‘ (0 : V)) := by
  intro z hz
  unfold internalGodelSatAtom at hz
  split_ifs at hz <;> exact ((mem_eval_internalGodelSatAtomTemplate _ hn hi hj env z).mp hz).1

theorem internalGodelSatAtom_code {n r i j env v : V}
    (hv : IsInternalAssignment (env ‘ (0 : V)) n v) (hr : r ∈ (2 : V))
    (hi : i ∈ n) (hj : j ∈ n) :
    internalGodelTupleCode n v ∈ internalGodelEval env (internalGodelSatAtom n r i j) ↔
      InternalSetAtomicTruth (∅ : V) v r (internalSetBvar i) (internalSetBvar j) := by
  rcases (mem_two_iff r).mp hr with rfl | rfl
  · simp only [internalGodelSatAtom,if_true]
    rw [mem_eval_internalGodelSatAtomTemplate .eq hv.1 hi hj]
    simp only [code_mem hv,true_and,(internalGodelTupleCode_spec hv.1 v).2 i hi,
      (internalGodelTupleCode_spec hv.1 v).2 j hj,internalSetAtomicTruth_eq,internalSetTermValue_bvar]
    rfl
  · simp only [internalGodelSatAtom,one_ne_zero,if_false]
    rw [mem_eval_internalGodelSatAtomTemplate .mem hv.1 hi hj]
    simp only [code_mem hv,true_and,(internalGodelTupleCode_spec hv.1 v).2 i hi,
      (internalGodelTupleCode_spec hv.1 v).2 j hj,internalSetAtomicTruth_mem,internalSetTermValue_bvar]
    rfl

/-- The strengthened native compilation invariant keeps a box bound in
addition to exact truth on genuine assignment codes. This handles
quantifier projection without guessing or decoding an external tuple. -/
def IsInternalGodelSatProgram (n p c : V) : Prop :=
  IsInternalGodelExpression (1 : V) c ∧ ∀ env : V,
    internalGodelEval env c ⊆ internalGodelTupleProduct n (env ‘ (0 : V)) ∧
      ∀ v : V, IsInternalAssignment (env ‘ (0 : V)) n v →
        (internalGodelTupleCode n v ∈ internalGodelEval env c ↔
          InternalSetEval (env ‘ (0 : V)) ∅ ∅ v p)

instance IsInternalGodelSatProgram.definable : ℒₛₑₜ-relation₃[V] IsInternalGodelSatProgram := by
  unfold IsInternalGodelSatProgram
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  apply Language.Definable.biconditional
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction₂.comp (F := internalGodelEval)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 4))
      (Language.DefinableFunction₂.comp (F := internalGodelTupleCode)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0))
  · exact Language.DefinableRel₅.comp (P := InternalSetEval)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.const 0))
      (Language.DefinableFunction.const ∅) (Language.DefinableFunction.const ∅)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 3)

private theorem false_valid : IsInternalGodelExpression (1 : V) (internalGodelSatFalseExpr : V) :=
  isInternalGodelExpression_binary_iff.mpr ⟨opcode 3,
    isInternalGodelExpression_var_iff.mpr ⟨one_mem_ω,zero_mem_one⟩,
    isInternalGodelExpression_var_iff.mpr ⟨one_mem_ω,zero_mem_one⟩⟩

private theorem union_valid {p q : V} (hp : IsInternalGodelExpression (1 : V) p)
    (hq : IsInternalGodelExpression (1 : V) q) :
    IsInternalGodelExpression (1 : V) (internalGodelSatUnion p q) :=
  isInternalGodelExpression_unary_iff.mpr ⟨opcode 0,
    isInternalGodelExpression_binary_iff.mpr ⟨opcode 0,hp,hq⟩⟩

private theorem eval_false (env : V) :
    internalGodelEval env (internalGodelSatFalseExpr : V) = ∅ := by
  rw [internalGodelSatFalseExpr,internalGodelEval_binary,internalGodelBinaryValue_three]
  ext z
  simp only [mem_sdiff_iff,not_mem_empty,and_not_self]

private theorem eval_union (env p q : V) :
    internalGodelEval env (internalGodelSatUnion p q) =
      internalGodelEval env p ∪ internalGodelEval env q := by
  rw [internalGodelSatUnion,internalGodelEval_unary,internalGodelUnaryValue_zero,
    internalGodelEval_binary,internalGodelBinaryValue_zero]
  rfl

theorem internalGodelSatExpr_program {n p : V} (hp : IsInternalSetFormula (∅ : V) n p) :
    IsInternalGodelSatProgram n p (internalGodelSatExpr n p) := by
  apply IsInternalSetFormula.induction
    (fun n p ↦ IsInternalGodelSatProgram n p (internalGodelSatExpr n p)) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    obtain ⟨i,hi,rfl⟩ := bound_term ht
    obtain ⟨j,hj,rfl⟩ := bound_term hu
    rw [internalGodelSatExpr_rel hn]
    refine ⟨internalGodelSatAtom_valid hn hi hj,fun env ↦ ⟨internalGodelSatAtom_subset hn hi hj env,?_⟩⟩
    intro v hv
    rw [internalGodelSatAtom_code hv hr hi hj,internalSetEval_rel hv hr ht hu]
  · intro n r t u hn hr ht hu
    obtain ⟨i,hi,rfl⟩ := bound_term ht
    obtain ⟨j,hj,rfl⟩ := bound_term hu
    rw [internalGodelSatExpr_nrel hn]
    refine ⟨isInternalGodelExpression_binary_iff.mpr
      ⟨opcode 3,internalGodelTupleProductExpr_valid hn,internalGodelSatAtom_valid hn hi hj⟩,?_⟩
    intro env
    rw [internalGodelEval_binary,internalGodelBinaryValue_three,eval_internalGodelTupleProductExpr hn]
    refine ⟨fun _ hz ↦ (mem_sdiff_iff.mp hz).1,?_⟩
    intro v hv
    rw [mem_sdiff_iff,internalGodelSatAtom_code hv hr hi hj,internalSetEval_nrel hv hr ht hu]
    exact and_iff_right (code_mem hv)
  · intro n hn
    rw [internalGodelSatExpr_verum hn]
    refine ⟨internalGodelTupleProductExpr_valid hn,?_⟩
    intro env
    rw [eval_internalGodelTupleProductExpr hn]
    exact ⟨subset_refl _,fun v hv ↦ iff_of_true (code_mem hv) (internalSetEval_verum hv)⟩
  · intro n hn
    rw [internalGodelSatExpr_falsum hn]
    refine ⟨false_valid,?_⟩
    intro env
    rw [eval_false]
    exact ⟨empty_subset _,fun v _hv ↦ iff_of_false not_mem_empty (internalSetEval_falsum _ _ _ _)⟩
  · intro n p q hp hq ihp ihq
    rw [internalGodelSatExpr_and hp.context_mem_omega]
    refine ⟨isInternalGodelExpression_binary_iff.mpr ⟨opcode 4,ihp.1,ihq.1⟩,?_⟩
    intro env
    rw [internalGodelEval_binary,internalGodelBinaryValue_four]
    refine ⟨fun z hz ↦ (ihp.2 env).1 z (mem_inter_iff.mp hz).1,?_⟩
    intro v hv
    rw [mem_inter_iff,(ihp.2 env).2 v hv,(ihq.2 env).2 v hv,internalSetEval_and hv hp hq]
  · intro n p q hp hq ihp ihq
    rw [internalGodelSatExpr_or hp.context_mem_omega]
    refine ⟨union_valid ihp.1 ihq.1,?_⟩
    intro env
    rw [eval_union]
    refine ⟨?_,?_⟩
    · intro z hz
      exact (mem_union_iff.mp hz).elim ((ihp.2 env).1 z) ((ihq.2 env).1 z)
    · intro v hv
      rw [mem_union_iff,(ihp.2 env).2 v hv,(ihq.2 env).2 v hv,internalSetEval_or hv hp hq]
  · intro n p hn hp ih
    rw [internalGodelSatExpr_all hn]
    refine ⟨isInternalGodelExpression_binary_iff.mpr
      ⟨opcode 3,internalGodelTupleProductExpr_valid hn,
        isInternalGodelExpression_unary_iff.mpr ⟨opcode 1,
          isInternalGodelExpression_binary_iff.mpr
            ⟨opcode 3,internalGodelTupleProductExpr_valid (ω_succ_closed hn),ih.1⟩⟩⟩,?_⟩
    intro env
    rw [internalGodelEval_binary,internalGodelBinaryValue_three,
      eval_internalGodelTupleProductExpr hn,internalGodelEval_unary,internalGodelUnaryValue_one,
      internalGodelEval_binary,internalGodelBinaryValue_three,
      eval_internalGodelTupleProductExpr (ω_succ_closed hn)]
    refine ⟨fun _ hz ↦ (mem_sdiff_iff.mp hz).1,?_⟩
    intro v hv
    rw [mem_sdiff_iff,internalSetEval_all hv hp]
    refine (and_iff_right (code_mem hv)).trans ?_
    rw [mem_domain_iff]
    constructor
    · intro h a ha
      by_contra hBad
      apply h
      refine ⟨a,mem_sdiff_iff.mpr ⟨?_,?_⟩⟩
      · rw [← internalGodelTupleCode_prepend hv ha]
        exact code_mem (hv.prepend ha)
      · rw [← internalGodelTupleCode_prepend hv ha,(ih.2 env).2 _ (hv.prepend ha)]
        exact hBad
    · intro h
      rintro ⟨a,ha⟩
      have hBox := (mem_sdiff_iff.mp ha).1
      rw [internalGodelTupleProduct_succ hn] at hBox
      have haA := (kpair_mem_iff.mp hBox).2
      have hNot := (mem_sdiff_iff.mp ha).2
      rw [← internalGodelTupleCode_prepend hv haA,(ih.2 env).2 _ (hv.prepend haA)] at hNot
      exact hNot (h a haA)
  · intro n p hn hp ih
    rw [internalGodelSatExpr_exs hn]
    refine ⟨isInternalGodelExpression_unary_iff.mpr ⟨opcode 1,ih.1⟩,?_⟩
    intro env
    rw [internalGodelEval_unary,internalGodelUnaryValue_one]
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨a,ha⟩ := mem_domain_iff.mp hz
      have hBox := (ih.2 env).1 _ ha
      rw [internalGodelTupleProduct_succ hn] at hBox
      exact (kpair_mem_iff.mp hBox).1
    · intro v hv
      rw [mem_domain_iff,internalSetEval_exs hv hp]
      constructor
      · rintro ⟨a,ha⟩
        have hBox := (ih.2 env).1 _ ha
        rw [internalGodelTupleProduct_succ hn] at hBox
        have haA := (kpair_mem_iff.mp hBox).2
        refine ⟨a,haA,?_⟩
        apply ((ih.2 env).2 _ (hv.prepend haA)).mp
        simpa only [internalGodelTupleCode_prepend hv haA] using ha
      · rintro ⟨a,ha,h⟩
        refine ⟨a,?_⟩
        rw [← internalGodelTupleCode_prepend hv ha,(ih.2 env).2 _ (hv.prepend ha)]
        exact h

theorem internalGodelSatExpr_valid {n p : V} (hp : IsInternalSetFormula (∅ : V) n p) :
    IsInternalGodelExpression (1 : V) (internalGodelSatExpr n p) :=
  (internalGodelSatExpr_program hp).1

theorem internalGodelSatExpr_subset {n p : V} (hp : IsInternalSetFormula (∅ : V) n p) (env : V) :
    internalGodelEval env (internalGodelSatExpr n p) ⊆
      internalGodelTupleProduct n (env ‘ (0 : V)) :=
  ((internalGodelSatExpr_program hp).2 env).1

theorem internalGodelSatExpr_code {n p env v : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (hv : IsInternalAssignment (env ‘ (0 : V)) n v) :
    internalGodelTupleCode n v ∈ internalGodelEval env (internalGodelSatExpr n p) ↔
      InternalSetEval (env ‘ (0 : V)) ∅ ∅ v p :=
  ((internalGodelSatExpr_program hp).2 env).2 v hv

theorem mem_eval_internalGodelSatExpr {n p : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (env z : V) :
    z ∈ internalGodelEval env (internalGodelSatExpr n p) ↔
      z ∈ internalGodelTupleProduct n (env ‘ (0 : V)) ∧
        InternalSetEval (env ‘ (0 : V)) ∅ ∅ (internalGodelTupleDecode n z) p := by
  constructor
  · intro hz
    have hBox := internalGodelSatExpr_subset hp env z hz
    have hShape := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).1
    have hDecode := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).2
    refine ⟨hBox,(internalGodelSatExpr_code hp ⟨hp.context_mem_omega,hDecode⟩).mp ?_⟩
    simpa only [internalGodelTupleCode_decode hShape] using hz
  · rintro ⟨hBox,h⟩
    have hShape := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).1
    have hDecode := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).2
    have hMem := (internalGodelSatExpr_code hp ⟨hp.context_mem_omega,hDecode⟩).mpr h
    simpa only [internalGodelTupleCode_decode hShape] using hMem

end LO.FirstOrder.SetTheory
