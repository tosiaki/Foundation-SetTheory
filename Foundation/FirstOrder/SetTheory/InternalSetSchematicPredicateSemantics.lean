module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicPredicateIteration
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Evaluation of a simultaneous predicate call computes the values of
its arguments before evaluating its possibly nonstandard native body.
The set carrier need not be nonempty or transitive. -/
theorem internalSetEval_predicateCall {k : ℕ} {A X n ε v p : V} {t : Fin k → V}
    (hp : IsInternalSetFormula (∅ : V) (k : V) p) (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetPredicateCall X n p t) ↔
      InternalSetEval A ∅ ∅ (quoteInternalAssignment A (fun i ↦ internalSetTermValue ε v (t i))) p := by
  have ht' i := mem_internalSetTerms.mpr (ht i)
  have hb := (quoteInternalAssignment_valid t ht').2
  have ha i := (ht i).value_mem hε hv
  rw [internalSetPredicateCall,internalSetEval_subst hp hv.1 hb (IsInternalAssignment.empty _).2 hε hv,
    internalSetSubstitutionValues_empty]
  have eq := (internalSetSubstitutionValues_assignment (ofNat_mem_ω k) hb hε hv).ext_fin
    (quoteInternalAssignment_valid _ ha) (fun i ↦
      (internalSetSubstitutionValues_value hb hε hv ((mem_natCast_iff_exists_fin k _).mpr ⟨i,rfl⟩)).trans
      ((congrArg (internalSetTermValue ε v) (quoteInternalAssignment_value t ht' i)).trans
        (quoteInternalAssignment_value _ ha i).symm))
  rw [eq]

/-- Quotation of a valuation already living in the subtype carrier. -/
noncomputable def quoteNativeSetTuple (A : V) {n : ℕ} (e : Fin n → {x : V // x ∈ A}) : V :=
  quoteInternalAssignment A (fun i ↦ (e i).1)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem quoteNativeSetTuple_valid {A : V} {n : ℕ} (e : Fin n → {x : V // x ∈ A}) :
    IsInternalAssignment A (n : V) (quoteNativeSetTuple A e) :=
  quoteInternalAssignment_valid _ (fun i ↦ (e i).2)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem quoteNativeSetTuple_cons {A : V} {n : ℕ} (a : {x : V // x ∈ A}) (e : Fin n → {x : V // x ∈ A}) :
    quoteNativeSetTuple A (a :> e) = assignmentPrepend A (n : V) a.1 (quoteNativeSetTuple A e) := by
  unfold quoteNativeSetTuple
  have h : (fun i ↦ ((a :> e) i).1) = (a.1 :> (fun i ↦ (e i).1)) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h,quoteInternalAssignment_cons]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem nativeClosedTerm {L : Language} [L.Relational] {A : V} (s : Structure L {x : V // x ∈ A})
    {n : ℕ} (t : ClosedSemiterm L n) (e : Fin n → {x : V // x ∈ A}) :
    let u := quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (Rew.emb (ξ := ℕ) t))
    IsInternalSetTerm (∅ : V) (n : V) u ∧ internalSetTermValue ∅ (quoteNativeSetTuple A e) u =
      (t.val s e Empty.elim).1 := by
  cases t with
  | bvar i =>
    exact ⟨isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n,(mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩⟩,
      (internalSetTermValue_bvar _ _ _).trans (quoteInternalAssignment_value _ (fun i ↦ (e i).2) i)⟩
  | fvar x => exact x.elim
  | func f _ => exact isEmptyElim f

private theorem eval_nativeAtom {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) (A : V) (s : Structure L {x : V // x ∈ A})
    (hRel : ∀ {k : ℕ} (a : L.Rel k) (v : Fin k → {x : V // x ∈ A}),
      InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v) (I.body a) ↔ s.rel a v)
    {n k : ℕ} (a : L.Rel k) (t : Fin k → ClosedSemiterm L n) (v : Fin n → {x : V // x ∈ A}) :
      InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v)
        (I.value ((Semiformula.rel a t : Semisentence L n) : SyntacticSemiformula L n)) ↔
      s.rel a (fun i ↦ (t i).val s v Empty.elim) := by
    let u := fun i ↦ quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (Rew.emb (ξ := ℕ) (t i)))
    have ht (X : V) (i : Fin k) : IsInternalSetTerm X (n : V) (u i) := by
      have h := (nativeClosedTerm s (t i) v).1
      exact h.mono_free (empty_subset _)
    change InternalSetEval _ _ _ _ (internalSetPredicateCall ω (n : V) (I.body a) u) ↔ _
    rw [internalSetPredicateCall_eq_of_typed (I.typed a) (ofNat_mem_ω n) (ht ω) (ht ∅),
      internalSetEval_predicateCall (I.typed a) (ht ∅) (IsInternalAssignment.empty A).2 (quoteNativeSetTuple_valid v)]
    have eq := funext (fun i ↦ (nativeClosedTerm s (t i) v).2)
    change InternalSetEval _ _ _ (quoteInternalAssignment A
      (fun i ↦ internalSetTermValue ∅ (quoteNativeSetTuple A v) (u i))) _ ↔ _
    rw [show (fun i ↦ internalSetTermValue ∅ (quoteNativeSetTuple A v) (u i)) = _ from eq]
    exact hRel a _

/-- Any relational structure on the subtype carrier denoting the assigned
native predicates agrees with native interpretation on every closed template. -/
theorem NativeSetRelationAssignment.eval_value_semisentence {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) (A : V) (s : Structure L {x : V // x ∈ A})
    (hRel : ∀ {k : ℕ} (a : L.Rel k) (v : Fin k → {x : V // x ∈ A}),
      InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v) (I.body a) ↔ s.rel a v)
    {n : ℕ} (φ : Semisentence L n) (e : Fin n → {x : V // x ∈ A}) :
    InternalSetEval A ∅ ∅ (quoteNativeSetTuple A e) (I.value (φ : SyntacticSemiformula L n)) ↔
      Semiformula.Eval s e Empty.elim φ := by
  induction φ with
  | rel a t => exact eval_nativeAtom I A s hRel a t e
  | nrel a t =>
    exact (internalSetEval_neg (ε := (∅ : V)) (quoteNativeSetTuple_valid e)
      (I.value_semisentence_formula (.rel a t))).trans (not_congr (eval_nativeAtom I A s hRel a t e))
  | verum => exact iff_of_true (internalSetEval_verum (quoteNativeSetTuple_valid e)) trivial
  | falsum => exact iff_of_false (internalSetEval_falsum _ _ _ _) id
  | and p q ih jh =>
    exact (internalSetEval_and (ε := (∅ : V)) (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p) (I.value_semisentence_formula q)).trans (and_congr (ih e) (jh e))
  | or p q ih jh =>
    exact (internalSetEval_or (ε := (∅ : V)) (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p) (I.value_semisentence_formula q)).trans (or_congr (ih e) (jh e))
  | all p ih =>
    change InternalSetEval _ _ _ _ (I.value (Rew.emb ▹ (∀⁰ p))) ↔ ∀ a, _
    rw [Rewriting.app_all,Rew.q_emb]
    change InternalSetEval _ _ _ _ (internalSetAll _) ↔ _
    rw [internalSetEval_all (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p)]
    constructor
    · intro h a
      apply (ih (a :> e)).mp
      rw [quoteNativeSetTuple_cons]
      exact h a.1 a.2
    · intro h a ha
      have h' := (ih (⟨a,ha⟩ :> e)).mpr (h ⟨a,ha⟩)
      rwa [quoteNativeSetTuple_cons] at h'
  | exs p ih =>
    change InternalSetEval _ _ _ _ (I.value (Rew.emb ▹ (∃⁰ p))) ↔ ∃ a, _
    rw [Rewriting.app_exs,Rew.q_emb]
    change InternalSetEval _ _ _ _ (internalSetExs _) ↔ _
    rw [internalSetEval_exs (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p)]
    constructor
    · rintro ⟨a,ha,h⟩
      refine ⟨⟨a,ha⟩,(ih (⟨a,ha⟩ :> e)).mp ?_⟩
      rwa [quoteNativeSetTuple_cons]
    · rintro ⟨a,h⟩
      refine ⟨a.1,a.2,?_⟩
      have h' := (ih (a :> e)).mpr h
      rwa [quoteNativeSetTuple_cons] at h'

variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- Actual equality and membership on the set carrier, expanded by the
native r-place relation evaluated there. Even the empty set is allowed. -/
def nativePredicateSetStructure (A p : V) : Structure S[r] {x : V // x ∈ A} where
  func := fun _ f ↦ isEmptyElim f
  rel := fun _ a v ↦ match a with
    | .inl .eq => v 0 = v 1
    | .inl .mem => (v 0).1 ∈ (v 1).1
    | .inr h => InternalSetEval A ∅ ∅ (quoteNativeSetTuple A (fun i : Fin r ↦ v (i.cast h.down))) p

theorem internalSetEval_schematicPredicateStep_iff {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    (A : V) (φ : Semisentence S[r] n) (e : Fin n → {x : V // x ∈ A}) :
    InternalSetEval A ∅ ∅ (quoteNativeSetTuple A e) (schematicPredicateStep φ p) ↔
      Semiformula.Eval (nativePredicateSetStructure A p) e Empty.elim φ := by
  rw [schematicPredicateStep_eq φ hp]
  apply (nativeSetPredicateExpansion hp).eval_value_semisentence
  intro k a v
  cases a with
  | inr h => obtain ⟨rfl⟩ := h; rfl
  | inl R =>
    have prim (R : Language.Set.Rel 2) (v : Fin 2 → {x : V // x ∈ A}) :
        InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v) (nativePrimitiveRelationBody R) ↔
        InternalSetAtomicTruth (∅ : V) (quoteNativeSetTuple A v) (setRelCode 2 R)
          (internalSetBvar (natCode 0)) (internalSetBvar (natCode 1)) := by
      apply internalSetEval_rel (quoteNativeSetTuple_valid v)
      · cases R <;> simp [setRelCode]
      · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 2,by simp [natCode]⟩
      · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 2,by simp [natCode]⟩
    cases R <;> refine (prim _ v).trans ?_
    all_goals
      have h0 : value (quoteNativeSetTuple A v) (natCode 0) = (v 0).1 :=
        quoteInternalAssignment_value _ (fun i ↦ (v i).2) 0
      have h1 : value (quoteNativeSetTuple A v) (natCode 1) = (v 1).1 :=
        quoteInternalAssignment_value _ (fun i ↦ (v i).2) 1
      simp only [setRelCode,internalSetAtomicTruth_eq,internalSetAtomicTruth_mem,internalSetTermValue_bvar,h0,h1]
    · exact Subtype.ext_iff.symm
    · rfl

theorem internalSetEval_schematicPredicateStep_assignment_iff {p A v : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (φ : Semisentence S[r] n)
    (hv : IsInternalAssignment A (n : V) v) :
    InternalSetEval A ∅ ∅ v (schematicPredicateStep φ p) ↔
      Semiformula.Eval (nativePredicateSetStructure A p) (fun i ↦ ⟨v ‘ ((i : ℕ) : V),hv.value_mem_fin i⟩)
        Empty.elim φ := by
  simpa only [quoteNativeSetTuple,quoteInternalAssignment_eta hv] using
    internalSetEval_schematicPredicateStep_iff hp A φ (fun i ↦ ⟨_,hv.value_mem_fin i⟩)

end LO.FirstOrder.SetTheory
