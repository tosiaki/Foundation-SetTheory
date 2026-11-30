module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicPredicateIteration
public import Foundation.FirstOrder.SetTheory.InternalSetBoundRenaming
public import Foundation.FirstOrder.Basic.Operator

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

def replaceFreshAtom {ξ : Type*} {k n : ℕ} (body : Semisentence S[r] r)
    (a : S[r].Rel k) (v : Fin k → Semiterm S[r] ξ n) : Semiformula S[r] ξ n :=
  match a with
  | .inl R => .rel (.inl R) v
  | .inr h => (Semiformula.Operator.mk body).operator (fun i ↦ v (i.cast h.down))

/-- Substitute a closed template for the fresh relation, without
changing bound/free variables or the interpretation of membership/equality.
Arguments to the template are substituted capture-avoidantly. -/
def replaceFreshRelation {ξ : Type*} (body : Semisentence S[r] r) :
    {n : ℕ} → Semiformula S[r] ξ n → Semiformula S[r] ξ n
  | _,.rel a v => replaceFreshAtom body a v
  | _,.nrel a v => ∼(replaceFreshAtom body a v)
  | _,.verum => ⊤
  | _,.falsum => ⊥
  | _,.and p q => replaceFreshRelation body p ⋏ replaceFreshRelation body q
  | _,.or p q => replaceFreshRelation body p ⋎ replaceFreshRelation body q
  | _,.all p => ∀⁰ (replaceFreshRelation body p)
  | _,.exs p => ∃⁰ (replaceFreshRelation body p)

/-- Reinterpret just the distinguished relation in an existing structure. -/
def freshRelationStructure {M : Type*} (s : Structure S[r] M) (P : (Fin r → M) → Prop) :
    Structure S[r] M where
  func := s.func
  rel := fun _ a v ↦ match a with
    | .inl R => s.rel (.inl R) v
    | .inr h => P (fun i ↦ v (i.cast h.down))

/-- Reinterpreting the fresh symbol does not change the pure set reduct. -/
theorem freshRelationStructure_reduct {M : Type*} (s : Structure S[r] M) (P : (Fin r → M) → Prop) :
    (freshRelationStructure s P).lMap (Language.toSetWithRelations (Language.SingleSetRelation r)) =
      s.lMap (Language.toSetWithRelations (Language.SingleSetRelation r)) := rfl

private theorem val_freshRelationStructure {M ξ : Type*} (s : Structure S[r] M) (P : (Fin r → M) → Prop)
    {n : ℕ} (e : Fin n → M) (ε : ξ → M) (t : Semiterm S[r] ξ n) :
    t.val (freshRelationStructure s P) e ε = t.val s e ε := by
  cases t with
  | bvar => rfl
  | fvar => rfl
  | func f _ => exact isEmptyElim f

theorem eval_replaceFreshRelation {M ξ : Type*} (s : Structure S[r] M) (body : Semisentence S[r] r)
    {n : ℕ} (φ : Semiformula S[r] ξ n) (e : Fin n → M) (ε : ξ → M) :
    Semiformula.Eval s e ε (replaceFreshRelation body φ) ↔
      Semiformula.Eval (freshRelationStructure s (fun v ↦ Semiformula.Eval s v Empty.elim body)) e ε φ := by
  let s' := freshRelationStructure s (fun v ↦ Semiformula.Eval s v Empty.elim body)
  have atom {n k : ℕ} (a : S[r].Rel k) (v : Fin k → Semiterm S[r] ξ n) (e : Fin n → M) :
      Semiformula.Eval s e ε (replaceFreshAtom body a v) ↔
        s'.rel a (fun i ↦ (v i).val s' e ε) := by
    simp only [s',val_freshRelationStructure]
    cases a with
    | inl R => rfl
    | inr h => exact Semiformula.eval_operator
  induction φ with
  | rel a v => exact atom a v e
  | nrel a v =>
    change Semiformula.Eval s e ε (∼(replaceFreshAtom body a v)) ↔ ¬ _
    simpa using not_congr (atom a v e)
  | verum => rfl
  | falsum => rfl
  | and p q hp hq => exact and_congr (hp e) (hq e)
  | or p q hp hq => exact or_congr (hp e) (hq e)
  | all p hp => exact forall_congr' (fun w ↦ hp (w :> e))
  | exs p hp => exact exists_congr (fun w ↦ hp (w :> e))

private theorem emb_replaceFreshAtom {k n : ℕ} (body : Semisentence S[r] r) (a : S[r].Rel k)
    (v : Fin k → ClosedSemiterm S[r] n) :
    Rewriting.emb (ξ := ℕ) (replaceFreshAtom body a v) =
      replaceFreshAtom body a (fun i ↦ Rew.emb (v i)) := by
  cases a with
  | inl R => rfl
  | inr h =>
    obtain ⟨rfl⟩ := h
    change Rewriting.emb ((Rewriting.emb body : Semisentence _ r) ⇜ v) =
      Rewriting.emb body ⇜ (fun i ↦ Rew.emb (v i))
    have hid : (Rewriting.emb body : Semisentence _ r) = body := by simp [Rewriting.emb]
    rw [hid]
    exact Rewriting.emb_subst_eq_subst_emb body v

/-- Filling the slot in a semisentence and then embedding it among formulas
with free names introduces no names. -/
theorem coe_replaceFreshRelation (body : Semisentence S[r] r) {n : ℕ} (φ : Semisentence S[r] n) :
    ((replaceFreshRelation body φ : Semisentence S[r] n) : SyntacticSemiformula S[r] n) =
      replaceFreshRelation body (φ : SyntacticSemiformula S[r] n) := by
  induction φ with
  | rel a v => exact emb_replaceFreshAtom body a v
  | nrel a v =>
    change Rew.emb ▹ ∼(replaceFreshAtom body a v) = ∼(_)
    exact (Semiformula.rewAux_neg Rew.emb _).trans (congrArg (∼·) (emb_replaceFreshAtom body a v))
  | verum => rfl
  | falsum => rfl
  | and p q hp hq => exact congrArg₂ (· ⋏ ·) hp hq
  | or p q hp hq => exact congrArg₂ (· ⋎ ·) hp hq
  | all p hp =>
    change Rew.emb ▹ (∀⁰ _) = replaceFreshRelation body (Rew.emb ▹ (∀⁰ p))
    rw [Rewriting.app_all,Rewriting.app_all,Rew.q_emb]
    exact congrArg (∀⁰ ·) hp
  | exs p hp =>
    change Rew.emb ▹ (∃⁰ _) = replaceFreshRelation body (Rew.emb ▹ (∃⁰ p))
    rw [Rewriting.app_exs,Rewriting.app_exs,Rew.q_emb]
    exact congrArg (∃⁰ ·) hp

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native interpretation of a closed external template applied to terms
is *literally* the native predicate call of its interpreted code. -/
theorem NativeSetRelationAssignment.value_operator {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n k : ℕ} (body : Semisentence L k)
    (v : Fin k → SyntacticSemiterm L n) :
    I.value ((Semiformula.Operator.mk body).operator v) = internalSetPredicateCall (ω : V) (n : V)
      (I.value (body : SyntacticSemiformula L k))
      (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (v i))) := by
  let vs := fun i ↦ quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (v i))
  have ht i : vs i ∈ internalSetTerms (ω : V) (n : V) :=
    mem_internalSetTerms.mpr (IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
  let b := quoteInternalAssignment (internalSetTerms (ω : V) (n : V)) vs
  have hb := (quoteInternalAssignment_valid vs ht).2
  have hf := internalSetFreeIdentityMap_mem_function_context (V := V) (ofNat_mem_ω n)
  trans internalSetSubst (ω : V) (n : V) b internalSetFreeIdentityMap (I.value (body : SyntacticSemiformula L k))
  · symm
    exact I.subst_value_of_actions (Rew.subst v) _ hb hf
      (fun i ↦ quoteInternalAssignment_value vs ht i) (fun j ↦ internalSetFreeIdentityMap_value (ofNat_mem_ω j))
  · exact internalSetSubst_eq_of_agree (I.value_semisentence_formula body) (ofNat_mem_ω n) (ofNat_mem_ω n)
      hb hb hf (IsInternalAssignment.empty _).2 (empty_subset _) (subset_refl _)
      (fun _ _ ↦ rfl) (fun _ h ↦ (not_mem_empty h).elim)

theorem nativeSetPredicateExpansion_value_replaceFreshRelation {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (body : Semisentence S[r] r)
    {n : ℕ} (φ : SyntacticSemiformula S[r] n) :
    (nativeSetPredicateExpansion hp).value (replaceFreshRelation body φ) =
      (nativeSetPredicateExpansion ((nativeSetPredicateExpansion hp).value_semisentence_formula body)).value φ := by
  let I := nativeSetPredicateExpansion hp
  let J := nativeSetPredicateExpansion (I.value_semisentence_formula body)
  have atom {n k : ℕ} (a : S[r].Rel k) (v : Fin k → SyntacticSemiterm S[r] n) :
      I.value (replaceFreshAtom body a v) = J.value (.rel a v) := by
    cases a with
    | inl R => rfl
    | inr h =>
      obtain ⟨rfl⟩ := h
      exact I.value_operator body v
  induction φ with
  | rel a v => exact atom a v
  | nrel a v => exact (I.value_neg _).trans (congrArg internalSetNeg (atom a v))
  | verum => rfl
  | falsum => rfl
  | and p q hp hq => exact congrArg₂ internalSetAnd hp hq
  | or p q hp hq => exact congrArg₂ internalSetOr hp hq
  | all p hp => exact congrArg internalSetAll hp
  | exs p hp => exact congrArg internalSetExs hp

theorem nativeSetPredicateExpansion_value_replaceFreshRelation_semisentence {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (body : Semisentence S[r] r)
    {n : ℕ} (φ : Semisentence S[r] n) :
    (nativeSetPredicateExpansion hp).value
      ((replaceFreshRelation body φ : Semisentence S[r] n) : SyntacticSemiformula S[r] n) =
      (nativeSetPredicateExpansion ((nativeSetPredicateExpansion hp).value_semisentence_formula body)).value
        (φ : SyntacticSemiformula S[r] n) := by
  rw [coe_replaceFreshRelation]
  exact nativeSetPredicateExpansion_value_replaceFreshRelation hp body _

end LO.FirstOrder.SetTheory
