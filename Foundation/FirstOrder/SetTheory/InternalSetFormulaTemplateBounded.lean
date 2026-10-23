module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundRenameBounded
public import Foundation.FirstOrder.SetTheory.InternalSetNaturalFreeFormulaBounded
public import Foundation.FirstOrder.SetTheory.InternalSetNegationContainerBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaTemplate

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The code of the fixed relation atom occurring in an external
template. Only this finite template, never the native input formula,
is represented by an external set-code expression. -/
def internalSetFormulaTemplateRelExpr {m : ℕ} (r : (ℒₛₑₜ).Rel 2) (i j : Fin m) : SetCodeExpr :=
  .pair (.nat 0) (.pair (.nat 2) (.pair (setRelCodeExpr 2 r)
    (.pair (.pair (.nat 0) (.nat i.val)) (.pair (.pair (.nat 0) (.nat j.val)) .empty))))

/-- Recursive compilation of a fixed template. Arguments y,p,W. The
recursion is external only on the fixed template, not on its arbitrary
native formula input. Source grammar is checked once by the wrapper. -/
def boundedInternalSetFormulaTemplateBody {n : ℕ} :
    {m : ℕ} → InternalSetFormulaTemplate n m → Semisentence ℒₛₑₜ 3
  | _, .rel r i j => boundedSetCodeExprGraph (internalSetFormulaTemplateRelExpr r i j) #0
  | _, .hole σ => boundedInternalSetBoundRenameWitness σ
  | _, .neg a => membershipBex #2
      ((boundedInternalSetFormulaTemplateBody a).subst ![#0,#2,#3] ⋏
        boundedInternalSetNegContainerWitness.subst ![#1,#0,#3])
  | _, .and a b => membershipBex #2 (membershipBex #3
      ((boundedInternalSetFormulaTemplateBody a).subst ![#1,#3,#4] ⋏
        ((boundedInternalSetFormulaTemplateBody b).subst ![#0,#3,#4] ⋏
          boundedInternalSetAndGraph #2 #1 #0)))
  | _, .or a b => membershipBex #2 (membershipBex #3
      ((boundedInternalSetFormulaTemplateBody a).subst ![#1,#3,#4] ⋏
        ((boundedInternalSetFormulaTemplateBody b).subst ![#0,#3,#4] ⋏
          boundedInternalSetOrGraph #2 #1 #0)))
  | _, .all a => membershipBex #2
      ((boundedInternalSetFormulaTemplateBody a).subst ![#0,#2,#3] ⋏ boundedInternalSetAllGraph #1 #0)
  | _, .exs a => membershipBex #2
      ((boundedInternalSetFormulaTemplateBody a).subst ![#0,#2,#3] ⋏ boundedInternalSetExsGraph #1 #0)

theorem boundedInternalSetFormulaTemplateBody_membershipBounded {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) : IsMembershipBounded (boundedInternalSetFormulaTemplateBody a) := by
  induction a with
  | rel r i j => exact boundedSetCodeExprGraph_membershipBounded _ _
  | hole σ => exact boundedInternalSetBoundRenameWitness_membershipBounded σ
  | neg a ih => exact .bex #2 (.and (ih.subst _) (boundedInternalSetNegContainerWitness_membershipBounded.subst _))
  | and a b ihA ihB =>
      exact .bex #2 (.bex #3
        (.and (ihA.subst _) (.and (ihB.subst _) (boundedInternalSetAndGraph_membershipBounded _ _ _))))
  | or a b ihA ihB =>
      exact .bex #2 (.bex #3
        (.and (ihA.subst _) (.and (ihB.subst _) (boundedInternalSetOrGraph_membershipBounded _ _ _))))
  | all a ih => exact .bex #2 (.and (ih.subst _) (boundedInternalSetAllGraph_membershipBounded _ _))
  | exs a ih => exact .bex #2 (.and (ih.subst _) (boundedInternalSetExsGraph_membershipBounded _ _))

/-- Even a constant template with no holes checks the input's native
grammar in the prescribed source context. Arguments y,p,W. -/
def boundedInternalSetFormulaTemplateWitness {n m : ℕ} (a : InternalSetFormulaTemplate n m) :
    Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetNaturalFreeFormulaWitness n).subst ![#1,#2] ⋏
    boundedInternalSetFormulaTemplateBody a

theorem boundedInternalSetFormulaTemplateWitness_membershipBounded {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) : IsMembershipBounded (boundedInternalSetFormulaTemplateWitness a) :=
  .and ((boundedInternalSetNaturalFreeFormulaWitness_membershipBounded n).subst _)
    (boundedInternalSetFormulaTemplateBody_membershipBounded a)

def internalSetFormulaTemplateCertificateGraph {n m : ℕ} (a : InternalSetFormulaTemplate n m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedInternalSetFormulaTemplateWitness a).subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetFormulaTemplateBody_rel_iff {n m : ℕ}
    (r : (ℒₛₑₜ).Rel 2) (i j : Fin m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.rel r i j : InternalSetFormulaTemplate n m)) ↔
      e 0 = internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V)) := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateBody,eval_boundedSetCodeExprGraph_iff,
    internalSetFormulaTemplateRelExpr,SetCodeExpr.value,internalSetRel,internalSetBvar]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetFormulaTemplateBody_neg_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.neg a)) ↔
      ∃ c ∈ e 2, (V ⊧/![c,e 1,e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        V ⊧/![e 0,c,e 2] boundedInternalSetNegContainerWitness := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateBody,Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetFormulaTemplateBody_and_iff {n m : ℕ}
    (a b : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.and a b)) ↔
      ∃ c ∈ e 2, ∃ d ∈ e 2, (V ⊧/![c,e 1,e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        (V ⊧/![d,e 1,e 2] (boundedInternalSetFormulaTemplateBody b)) ∧ e 0 = internalSetAnd c d := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateBody,eval_boundedInternalSetAndGraph_iff,
    Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetFormulaTemplateBody_or_iff {n m : ℕ}
    (a b : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.or a b)) ↔
      ∃ c ∈ e 2, ∃ d ∈ e 2, (V ⊧/![c,e 1,e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        (V ⊧/![d,e 1,e 2] (boundedInternalSetFormulaTemplateBody b)) ∧ e 0 = internalSetOr c d := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateBody,eval_boundedInternalSetOrGraph_iff,
    Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetFormulaTemplateBody_all_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n (m + 1)) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.all a)) ↔
      ∃ c ∈ e 2, (V ⊧/![c,e 1,e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        e 0 = internalSetAll c := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateBody,eval_boundedInternalSetAllGraph_iff,
    Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetFormulaTemplateBody_exs_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n (m + 1)) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.exs a)) ↔
      ∃ c ∈ e 2, (V ⊧/![c,e 1,e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        e 0 = internalSetExs c := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateBody,eval_boundedInternalSetExsGraph_iff,
    Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetFormulaTemplateWitness_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateWitness a) ↔
      (V ⊧/![e 1,e 2] (boundedInternalSetNaturalFreeFormulaWitness n)) ∧
        V ⊧/e (boundedInternalSetFormulaTemplateBody a) := by
  simp [-Defined.eval_iff,boundedInternalSetFormulaTemplateWitness,Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetFormulaTemplateBody_mono_support {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,p,W] (boundedInternalSetFormulaTemplateBody a)) :
    V ⊧/![y,p,D] (boundedInternalSetFormulaTemplateBody a) := by
  induction a generalizing y W D with
  | rel r i j =>
      exact (eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![y,p,D]).mpr
        ((eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![y,p,W]).mp h)
  | hole σ => exact boundedInternalSetBoundRenameWitness_mono_support σ hWD h
  | neg a ih =>
      obtain ⟨c,hc,hChild,hNeg⟩ := (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![y,p,W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![y,p,D]).mpr
        ⟨c,hWD _ hc,ih hWD hChild,boundedInternalSetNegContainerWitness_mono_support hWD hNeg⟩
  | and a b ihA ihB =>
      obtain ⟨c,hc,d,hd,hA,hB,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![y,p,W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![y,p,D]).mpr
        ⟨c,hWD _ hc,d,hWD _ hd,ihA hWD hA,ihB hWD hB,hEq⟩
  | or a b ihA ihB =>
      obtain ⟨c,hc,d,hd,hA,hB,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![y,p,W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![y,p,D]).mpr
        ⟨c,hWD _ hc,d,hWD _ hd,ihA hWD hA,ihB hWD hB,hEq⟩
  | all a ih =>
      obtain ⟨c,hc,hChild,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![y,p,W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![y,p,D]).mpr
        ⟨c,hWD _ hc,ih hWD hChild,hEq⟩
  | exs a ih =>
      obtain ⟨c,hc,hChild,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![y,p,W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![y,p,D]).mpr
        ⟨c,hWD _ hc,ih hWD hChild,hEq⟩

theorem boundedInternalSetFormulaTemplateWitness_mono_support {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,p,W] (boundedInternalSetFormulaTemplateWitness a)) :
    V ⊧/![y,p,D] (boundedInternalSetFormulaTemplateWitness a) := by
  obtain ⟨hParse,hBody⟩ := (eval_boundedInternalSetFormulaTemplateWitness_iff a ![y,p,W]).mp h
  exact (eval_boundedInternalSetFormulaTemplateWitness_iff a ![y,p,D]).mpr
    ⟨boundedInternalSetNaturalFreeFormulaWitness_mono_support n hWD hParse,
      boundedInternalSetFormulaTemplateBody_mono_support a hWD hBody⟩

theorem boundedInternalSetFormulaTemplateBody_sound {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W : V}
    (h : V ⊧/![y,p,W] (boundedInternalSetFormulaTemplateBody a)) : y = a.nativeValue p := by
  induction a generalizing y W with
  | rel r i j => exact (eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![y,p,W]).mp h
  | hole σ => exact (boundedInternalSetBoundRenameWitness_sound σ h).2
  | neg a ih =>
      obtain ⟨c,_hc,hChild,hNeg⟩ := (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![y,p,W]).mp h
      simpa only [InternalSetFormulaTemplate.nativeValue,ih hChild] using
        (boundedInternalSetNegContainerWitness_sound hNeg).2
  | and a b ihA ihB =>
      obtain ⟨c,_hc,d,_hd,hA,hB,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![y,p,W]).mp h
      simpa only [InternalSetFormulaTemplate.nativeValue,ihA hA,ihB hB] using hEq
  | or a b ihA ihB =>
      obtain ⟨c,_hc,d,_hd,hA,hB,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![y,p,W]).mp h
      simpa only [InternalSetFormulaTemplate.nativeValue,ihA hA,ihB hB] using hEq
  | all a ih =>
      obtain ⟨c,_hc,hChild,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![y,p,W]).mp h
      simpa only [InternalSetFormulaTemplate.nativeValue,ih hChild] using hEq
  | exs a ih =>
      obtain ⟨c,_hc,hChild,hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![y,p,W]).mp h
      simpa only [InternalSetFormulaTemplate.nativeValue,ih hChild] using hEq

theorem boundedInternalSetFormulaTemplateWitness_sound {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W : V}
    (h : V ⊧/![y,p,W] (boundedInternalSetFormulaTemplateWitness a)) :
    IsInternalSetFormula (ω : V) (n : V) p ∧ y = a.nativeValue p := by
  obtain ⟨hParse,hBody⟩ := (eval_boundedInternalSetFormulaTemplateWitness_iff a ![y,p,W]).mp h
  have hp := boundedInternalSetNaturalFreeFormulaWitness_sound n hParse
  exact ⟨hp,boundedInternalSetFormulaTemplateBody_sound a hBody⟩

private theorem exists_hf_support_with_two_values {x y A B : V}
    (hx : x ∈ cumulativeHierarchy (ω : V)) (hy : y ∈ cumulativeHierarchy (ω : V))
    (hA : A ∈ cumulativeHierarchy (ω : V)) (hB : B ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V), x ∈ W ∧ y ∈ W ∧ A ⊆ W ∧ B ⊆ W := by
  let W : V := insert x (insert y (A ∪ B))
  have hW : W ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx
    (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB))
  refine ⟨W,hW,mem_insert.mpr (.inl rfl),mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))),?_,?_⟩
  · intro z hz
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union_iff.mpr (.inl hz)))))
  · intro z hz
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union_iff.mpr (.inr hz)))))

/-- Every fixed template has HF support for every native source formula.
Only the fixed template is externally traversed; its source formula may
be internally nonstandard and is never decoded as Lean syntax. -/
theorem exists_hf_boundedInternalSetFormulaTemplateBody {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![a.nativeValue p,p,W] (boundedInternalSetFormulaTemplateBody a) := by
  induction a with
  | rel r i j =>
      refine ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,?_⟩
      exact (eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![_,p,(∅ : V)]).mpr rfl
  | hole σ => exact exists_hf_boundedInternalSetBoundRenameWitness σ hp
  | neg a ih =>
      obtain ⟨A,hA,hChild⟩ := ih
      have hc := (a.formula hp).mem_cumulativeHierarchy_omega
      obtain ⟨B,hB,hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hc
      obtain ⟨W,hW,hcW,_hcW,hAW,hBW⟩ := exists_hf_support_with_two_values hc hc hA hB
      refine ⟨W,hW,(eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![_,p,W]).mpr ?_⟩
      exact ⟨a.nativeValue p,hcW,boundedInternalSetFormulaTemplateBody_mono_support a hAW hChild,
        boundedInternalSetNegContainerWitness_mono_support hBW hNeg⟩
  | and a b ihA ihB =>
      obtain ⟨A,hA,hChildA⟩ := ihA
      obtain ⟨B,hB,hChildB⟩ := ihB
      obtain ⟨W,hW,hcW,hdW,hAW,hBW⟩ := exists_hf_support_with_two_values
        (a.formula hp).mem_cumulativeHierarchy_omega (b.formula hp).mem_cumulativeHierarchy_omega hA hB
      refine ⟨W,hW,(eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![_,p,W]).mpr ?_⟩
      exact ⟨a.nativeValue p,hcW,b.nativeValue p,hdW,
        boundedInternalSetFormulaTemplateBody_mono_support a hAW hChildA,
        boundedInternalSetFormulaTemplateBody_mono_support b hBW hChildB,rfl⟩
  | or a b ihA ihB =>
      obtain ⟨A,hA,hChildA⟩ := ihA
      obtain ⟨B,hB,hChildB⟩ := ihB
      obtain ⟨W,hW,hcW,hdW,hAW,hBW⟩ := exists_hf_support_with_two_values
        (a.formula hp).mem_cumulativeHierarchy_omega (b.formula hp).mem_cumulativeHierarchy_omega hA hB
      refine ⟨W,hW,(eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![_,p,W]).mpr ?_⟩
      exact ⟨a.nativeValue p,hcW,b.nativeValue p,hdW,
        boundedInternalSetFormulaTemplateBody_mono_support a hAW hChildA,
        boundedInternalSetFormulaTemplateBody_mono_support b hBW hChildB,rfl⟩
  | all a ih =>
      obtain ⟨A,hA,hChild⟩ := ih
      have hc := (a.formula hp).mem_cumulativeHierarchy_omega
      obtain ⟨W,hW,hcW,_hcW,hAW,_hAW⟩ := exists_hf_support_with_two_values hc hc hA hA
      refine ⟨W,hW,(eval_boundedInternalSetFormulaTemplateBody_all_iff a ![_,p,W]).mpr ?_⟩
      exact ⟨a.nativeValue p,hcW,boundedInternalSetFormulaTemplateBody_mono_support a hAW hChild,rfl⟩
  | exs a ih =>
      obtain ⟨A,hA,hChild⟩ := ih
      have hc := (a.formula hp).mem_cumulativeHierarchy_omega
      obtain ⟨W,hW,hcW,_hcW,hAW,_hAW⟩ := exists_hf_support_with_two_values hc hc hA hA
      refine ⟨W,hW,(eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![_,p,W]).mpr ?_⟩
      exact ⟨a.nativeValue p,hcW,boundedInternalSetFormulaTemplateBody_mono_support a hAW hChild,rfl⟩

theorem exists_hf_boundedInternalSetFormulaTemplateWitness {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![a.nativeValue p,p,W] (boundedInternalSetFormulaTemplateWitness a) := by
  obtain ⟨A,hA,hParse⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWitness n hp
  obtain ⟨B,hB,hBody⟩ := exists_hf_boundedInternalSetFormulaTemplateBody a hp
  let W : V := A ∪ B
  have hAW : A ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inl hx)
  have hBW : B ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inr hx)
  exact ⟨W,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB,
    (eval_boundedInternalSetFormulaTemplateWitness_iff a ![_,p,W]).mpr
      ⟨boundedInternalSetNaturalFreeFormulaWitness_mono_support n hAW hParse,
        boundedInternalSetFormulaTemplateBody_mono_support a hBW hBody⟩⟩

@[simp] theorem eval_internalSetFormulaTemplateCertificateGraph_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) (e : Fin 2 → V) :
    V ⊧/e (internalSetFormulaTemplateCertificateGraph a) ↔
      IsInternalSetFormula (ω : V) (n : V) (e 1) ∧ e 0 = a.nativeValue (e 1) := by
  have hEval : V ⊧/e (internalSetFormulaTemplateCertificateGraph a) ↔
      ∃ W, V ⊧/![e 0,e 1,W] (boundedInternalSetFormulaTemplateWitness a) := by
    simp [-Defined.eval_iff,internalSetFormulaTemplateCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨W,hAccept⟩
    exact boundedInternalSetFormulaTemplateWitness_sound a hAccept
  · rintro ⟨hp,hy⟩
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetFormulaTemplateWitness a hp
    exact ⟨W,hy.symm ▸ hAccept⟩

instance internalSetFormulaTemplateCertificateGraph.defined {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (n : V) p ∧ y = a.nativeValue p)
      via internalSetFormulaTemplateCertificateGraph a :=
  ⟨eval_internalSetFormulaTemplateCertificateGraph_iff a⟩

theorem eval_internalSetFormulaTemplateCertificateGraph_iff_original {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    V ⊧/![y,p] (internalSetFormulaTemplateCertificateGraph a) ↔ V ⊧/![y,p] a.dfn := by simp [hp]

end LO.FirstOrder.SetTheory
