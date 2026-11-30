module

public import Foundation.FirstOrder.SetTheory.InternalGodelTuples
public import Foundation.FirstOrder.SetTheory.GodelRelationalTemplates
public import Foundation.FirstOrder.SetTheory.GodelNativeTemplateIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def godelTupleProductStep : GodelExpr (Fin 2) := .prod (.var 0) (.var 1)
def godelTupleProductSeed : GodelExpr (Fin 1) :=
  (GodelExpr.diff (.var 0) (.var 0)).singleton

private theorem inputCode_valid :
    IsInternalGodelExpression (1 : V) (internalGodelVar (0 : V)) :=
  isInternalGodelExpression_var_iff.mpr ⟨one_mem_ω,zero_mem_one⟩

/-- Fully expanded native code for the product of all tuples of the
given internal finite arity over its sole set input. Zero arity retains
the empty tuple, so no positive-arity exception is needed. -/
noncomputable def internalGodelTupleProductExpr (n : V) : V :=
  internalGodelTemplateIterate godelTupleProductStep (internalGodelVar (0 : V)) n
    (godelTupleProductSeed.internalCode ![internalGodelVar (0 : V)])

instance internalGodelTupleProductExpr.definable :
    ℒₛₑₜ-function₁[V] internalGodelTupleProductExpr := by
  unfold internalGodelTupleProductExpr
  definability

theorem internalGodelTupleProductExpr_valid {n : V} (hn : n ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelTupleProductExpr n) :=
  internalGodelTemplateIterate_valid godelTupleProductStep inputCode_valid
    (godelTupleProductSeed.internalCode_valid _
      (Fin.cases inputCode_valid (fun i ↦ Fin.elim0 i))) hn

private theorem productValueIteration {n : V} (hn : n ∈ (ω : V)) (A : V) :
    godelTemplateIterate godelTupleProductStep A n ({∅} : V) = internalGodelTupleProduct n A := by
  have hAll : ∀ n ∈ (ω : V),
      godelTemplateIterate godelTupleProductStep A n ({∅} : V) = internalGodelTupleProduct n A := by
    apply naturalNumber_induction (P := fun n ↦
      godelTemplateIterate godelTupleProductStep A n ({∅} : V) = internalGodelTupleProduct n A)
      (by definability)
    ·
      rw [godelTemplateIterate_zero,internalGodelTupleProduct_zero]
    · intro n hn ih
      rw [godelTemplateIterate_succ godelTupleProductStep A ({∅} : V) hn,
        internalGodelTupleProduct_succ hn]
      change (godelTemplateIterate godelTupleProductStep A n ({∅} : V)) ×ˢ A =
        internalGodelTupleProduct n A ×ˢ A
      rw [ih]
  exact hAll n hn

theorem eval_internalGodelTupleProductExpr {n : V} (hn : n ∈ (ω : V)) (env : V) :
    internalGodelEval env (internalGodelTupleProductExpr n) =
      internalGodelTupleProduct n (env ‘ (0 : V)) := by
  rw [internalGodelTupleProductExpr,eval_internalGodelTemplateIterate _ _ _ _ hn,
    GodelExpr.eval_internalCode,internalGodelEval_var]
  have hSeed : godelTupleProductSeed.eval
      (fun i : Fin 1 ↦ internalGodelEval env (![internalGodelVar (0 : V)] i)) = ({∅} : V) := by
    simp [godelTupleProductSeed,GodelExpr.eval]
    ext z
    simp
  rw [hSeed]
  exact productValueIteration hn _

noncomputable def godelTupleLeftStep : GodelExpr (Fin 2) :=
  (godelAdvanceExpr (V := V) false).rename (fun _ : Fin 1 ↦ (0 : Fin 2))

noncomputable def internalGodelTupleIdentityExpr (n : V) : V :=
  (godelIdentityExpr (V := V)).internalCode ![internalGodelTupleProductExpr n]

instance internalGodelTupleIdentityExpr.definable : ℒₛₑₜ-function₁[V] internalGodelTupleIdentityExpr := by
  unfold internalGodelTupleIdentityExpr
  simpa only [Matrix.constant_eq_singleton] using
    (godelIdentityExpr (V := V)).internalCode_definable
      (fun _ : Fin 1 ↦ internalGodelTupleProductExpr (V := V))
      (fun _ ↦ internalGodelTupleProductExpr.definable)

theorem internalGodelTupleIdentityExpr_valid {n : V} (hn : n ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelTupleIdentityExpr n) :=
  (godelIdentityExpr (V := V)).internalCode_valid _
    (Fin.cases (internalGodelTupleProductExpr_valid hn) (fun i ↦ Fin.elim0 i))

/-- The graph of dropping a native number of coordinates, still as a
finite expression in the original ten constructors. -/
noncomputable def internalGodelTupleTailExpr (n i : V) : V :=
  internalGodelTemplateIterate (godelTupleLeftStep (V := V)) (internalGodelVar (0 : V)) i (internalGodelTupleIdentityExpr n)

instance internalGodelTupleTailExpr.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleTailExpr := by
  unfold internalGodelTupleTailExpr
  definability

theorem internalGodelTupleTailExpr_valid {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelTupleTailExpr n i) :=
  internalGodelTemplateIterate_valid (godelTupleLeftStep (V := V)) inputCode_valid
    ((godelIdentityExpr (V := V)).internalCode_valid _
      (Fin.cases (internalGodelTupleProductExpr_valid hn) (fun j ↦ Fin.elim0 j))) hi

/-- Read a native coordinate by first following the left projections,
then the right projection. Tuple shape is used only in its semantic
theorem, not assumed in the grammar recognizer. -/
noncomputable def internalGodelCoordinateExpr (n i : V) : V :=
  (godelAdvanceExpr (V := V) true).internalCode ![internalGodelTupleTailExpr n i]

instance internalGodelCoordinateExpr.definable :
    ℒₛₑₜ-function₂[V] internalGodelCoordinateExpr := by
  unfold internalGodelCoordinateExpr
  simpa only [Matrix.constant_eq_singleton] using
    (godelAdvanceExpr (V := V) true).internalCode_function_definable
      (fun _ : Fin 1 ↦ fun v : Fin 2 → V ↦ internalGodelTupleTailExpr (v 0) (v 1))
      (fun _ ↦ internalGodelTupleTailExpr.definable)

theorem internalGodelCoordinateExpr_valid {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelCoordinateExpr n i) :=
  (godelAdvanceExpr (V := V) true).internalCode_valid _
    (Fin.cases (internalGodelTupleTailExpr_valid hn hi) (fun j ↦ Fin.elim0 j))

theorem eval_internalGodelTupleIdentityExpr {n : V} (hn : n ∈ (ω : V)) (env : V) :
    internalGodelEval env (internalGodelTupleIdentityExpr n) =
      (godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n (env ‘ (0 : V))] := by
  rw [internalGodelTupleIdentityExpr,GodelExpr.eval_internalCode]
  apply congrArg (GodelExpr.eval (godelIdentityExpr (V := V)))
  funext i
  exact Fin.cases (eval_internalGodelTupleProductExpr hn env) (fun j ↦ Fin.elim0 j) i

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem leftTemplateValue (A X : V) :
    godelTemplateValue (godelTupleLeftStep (V := V)) A X =
      (godelAdvanceExpr (V := V) false).eval ![X] := by
  change ((godelAdvanceExpr (V := V) false).rename _).eval ![X,A] = _
  rw [GodelExpr.eval_rename]
  apply congrArg (GodelExpr.eval (godelAdvanceExpr (V := V) false))
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

private theorem tailValueIteration {n i : V} (hn : n ∈ (ω : V))
    (hi : i ∈ (ω : V)) (hin : i ⊆ n) (A z : V) :
    z ∈ godelTemplateIterate (godelTupleLeftStep (V := V)) A i
        ((godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n A]) ↔
      ∃ t ∈ internalGodelTupleProduct n A, z = ⟨t,internalGodelTupleTail i t⟩ₖ := by
  have hAll : ∀ i ∈ (ω : V), i ⊆ n → ∀ z : V,
      z ∈ godelTemplateIterate (godelTupleLeftStep (V := V)) A i
        ((godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n A]) ↔
      ∃ t ∈ internalGodelTupleProduct n A, z = ⟨t,internalGodelTupleTail i t⟩ₖ := by
    apply naturalNumber_induction (P := fun i ↦ i ⊆ n → ∀ z : V,
      z ∈ godelTemplateIterate (godelTupleLeftStep (V := V)) A i
        ((godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n A]) ↔
      ∃ t ∈ internalGodelTupleProduct n A, z = ⟨t,internalGodelTupleTail i t⟩ₖ)
      (by definability)
    · intro _hsub z
      rw [godelTemplateIterate_zero,mem_eval_godelIdentityExpr]
      simp only [internalGodelTupleTail_zero]
    · intro j hj ih hsub z
      have hjn : j ∈ n := hsub j (mem_succ_self j)
      have hjsub : j ⊆ n := by
        intro x hx
        exact hsub x (mem_succ_iff.mpr (Or.inr hx))
      rw [godelTemplateIterate_succ _ _ _ hj,leftTemplateValue,mem_eval_godelAdvanceExpr]
      simp only [Bool.false_eq_true,if_false]
      constructor
      · rintro ⟨x,a,b,hRow,hz⟩
        obtain ⟨t,ht,hxt⟩ := (ih hjsub _).mp hRow
        have hShape := ((mem_internalGodelTupleProduct_iff hn A t).mp ht).1.2.2 j hjn
        have hLeft := (kpair_inj hxt).1
        have hParts := kpair_inj ((kpair_inj hxt).2.trans hShape)
        exact ⟨t,ht,hz.trans (congrArg₂ kpair hLeft hParts.1)⟩
      · rintro ⟨t,ht,hz⟩
        have hShape := ((mem_internalGodelTupleProduct_iff hn A t).mp ht).1.2.2 j hjn
        refine ⟨t,internalGodelTupleTail (succ j) t,internalGodelTupleRead j t,
          (ih hjsub _).mpr ⟨t,ht,?_⟩,hz⟩
        exact congrArg (kpair t) hShape.symm
  exact hAll i hi hin z

/-- Exact tail-graph semantics up through the tuple arity. Native subset
comparison includes the boundary i=n, whose second value is empty. -/
theorem mem_eval_internalGodelTupleTailExpr {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) (hin : i ⊆ n) (env z : V) :
    z ∈ internalGodelEval env (internalGodelTupleTailExpr n i) ↔
      ∃ t ∈ internalGodelTupleProduct n (env ‘ (0 : V)),
        z = ⟨t,internalGodelTupleTail i t⟩ₖ := by
  rw [internalGodelTupleTailExpr,eval_internalGodelTemplateIterate _ _ _ _ hi,
    eval_internalGodelTupleIdentityExpr hn,internalGodelEval_var]
  exact tailValueIteration hn hi hin _ z

/-- The coordinate graph is exact for every internal finite index below
the arity. Both the tuple code and the index can be nonstandard, and no
malformed row is admitted by the product/shape invariant. -/
theorem mem_eval_internalGodelCoordinateExpr {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (env z : V) :
    z ∈ internalGodelEval env (internalGodelCoordinateExpr n i) ↔
      ∃ t ∈ internalGodelTupleProduct n (env ‘ (0 : V)),
        z = ⟨t,internalGodelTupleRead i t⟩ₖ := by
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _ hn _ hi
  have hin : i ⊆ n := (IsOrdinal.nat hn).transitive i hi
  rw [internalGodelCoordinateExpr,GodelExpr.eval_internalCode]
  have hValues : (fun j : Fin 1 ↦
      internalGodelEval env (![internalGodelTupleTailExpr n i] j)) =
      ![internalGodelEval env (internalGodelTupleTailExpr n i)] := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  rw [hValues,mem_eval_godelAdvanceExpr]
  simp only [if_true]
  constructor
  · rintro ⟨x,a,b,hRow,hz⟩
    obtain ⟨t,ht,hxt⟩ := (mem_eval_internalGodelTupleTailExpr hn hiω hin env _).mp hRow
    have hShape := ((mem_internalGodelTupleProduct_iff hn (env ‘ (0 : V)) t).mp ht).1.2.2 i hi
    have hLeft := (kpair_inj hxt).1
    have hParts := kpair_inj ((kpair_inj hxt).2.trans hShape)
    exact ⟨t,ht,hz.trans (congrArg₂ kpair hLeft hParts.2)⟩
  · rintro ⟨t,ht,hz⟩
    have hShape := ((mem_internalGodelTupleProduct_iff hn (env ‘ (0 : V)) t).mp ht).1.2.2 i hi
    refine ⟨t,internalGodelTupleTail (succ i) t,internalGodelTupleRead i t,
      (mem_eval_internalGodelTupleTailExpr hn hiω hin env _).mpr ⟨t,ht,?_⟩,hz⟩
    exact congrArg (kpair t) hShape.symm

end LO.FirstOrder.SetTheory
