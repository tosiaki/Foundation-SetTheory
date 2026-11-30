module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicPredicateComposition

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {E F : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

def mixedVariableTerm {ξ : Type*} {n : ℕ} : Semiterm L[E] ξ n → Semiterm L[F] ξ n
  | .bvar i => .bvar i
  | .fvar i => .fvar i
  | .func f _ => isEmptyElim f

private theorem setVariableTerm_mixed {ξ : Type*} {n : ℕ} (t : Semiterm L[E] ξ n) :
    setVariableTerm (mixedVariableTerm (F := F) t) = setVariableTerm t := by
  cases t with | bvar => rfl | fvar => rfl | func f _ => exact isEmptyElim f

def replaceSetRelationsAtom {ξ : Type*} {n k} (B : {r : ℕ} → E r → Semisentence L[F] r)
    (a : L[E].Rel k) (v : Fin k → Semiterm L[E] ξ n) : Semiformula L[F] ξ n :=
  match a with
  | .inl R => .rel (.inl R) (fun i ↦ mixedVariableTerm (v i))
  | .inr j => (Semiformula.Operator.mk (B j)).operator (fun i ↦ mixedVariableTerm (v i))

/-- Simultaneously substitute templates for relations of any arities, possibly
into a different expanded language. The rewritten arguments remain variables. -/
def replaceSetRelations {ξ : Type*} (B : {r : ℕ} → E r → Semisentence L[F] r) :
    {n : ℕ} → Semiformula L[E] ξ n → Semiformula L[F] ξ n
  | _,.rel a v => replaceSetRelationsAtom B a v
  | _,.nrel a v => ∼(replaceSetRelationsAtom B a v)
  | _,.verum => ⊤
  | _,.falsum => ⊥
  | _,.and a b => replaceSetRelations B a ⋏ replaceSetRelations B b
  | _,.or a b => replaceSetRelations B a ⋎ replaceSetRelations B b
  | _,.all a => ∀⁰ (replaceSetRelations B a)
  | _,.exs a => ∃⁰ (replaceSetRelations B a)

def setRelationSatisfies (Q : {k : ℕ} → E k → Prop) {k : ℕ} : L[E].Rel k → Prop
  | .inl _ => True
  | .inr i => Q i

/-- Only symbols actually present in the formula are relevant. In particular
a proof can ignore an unmentioned slot whose native code need not be the
interpretation of any external template. -/
def setRelationsSatisfy {ξ : Type*} (Q : {k : ℕ} → E k → Prop) :
    {n : ℕ} → Semiformula L[E] ξ n → Prop
  | _,.rel a _ | _,.nrel a _ => setRelationSatisfies Q a
  | _,.verum | _,.falsum => True
  | _,.and a b | _,.or a b => setRelationsSatisfy Q a ∧ setRelationsSatisfy Q b
  | _,.all a | _,.exs a => setRelationsSatisfy Q a

def mixedRelationStructure {M : Type*} (s : Structure L[F] M)
    (Q : {k : ℕ} → E k → (Fin k → M) → Prop) : Structure L[E] M where
  func := s.func
  rel := fun _ a v ↦ match a with | .inl R => s.rel (.inl R) v | .inr j => Q j v

theorem mixedRelationStructure_reduct {M : Type*} (s : Structure L[F] M)
    (Q : {k : ℕ} → E k → (Fin k → M) → Prop) :
    (mixedRelationStructure s Q).lMap (Language.toSetWithRelations E) = s.lMap (Language.toSetWithRelations F) := rfl

private theorem mixedVariableTerm_val {M ξ : Type*} (s : Structure L[F] M)
    (Q : {k : ℕ} → E k → (Fin k → M) → Prop) {n} (t : Semiterm L[E] ξ n) (e : Fin n → M) (ε : ξ → M) :
    (mixedVariableTerm t).val s e ε = t.val (mixedRelationStructure s Q) e ε := by
  cases t with | bvar => rfl | fvar => rfl | func f _ => exact isEmptyElim f

theorem eval_replaceSetRelations {M ξ : Type*} (s : Structure L[F] M)
    (B : {k : ℕ} → E k → Semisentence L[F] k) {n} (φ : Semiformula L[E] ξ n) (e : Fin n → M) (ε : ξ → M) :
    Semiformula.Eval s e ε (replaceSetRelations B φ) ↔
      Semiformula.Eval (mixedRelationStructure s (fun j x ↦ Semiformula.Eval s x Empty.elim (B j))) e ε φ := by
  let Q {k : ℕ} (j : E k) (x : Fin k → M) := Semiformula.Eval s x Empty.elim (B j)
  let s' := mixedRelationStructure s Q
  have atom {n k} (a : L[E].Rel k) (v : Fin k → Semiterm L[E] ξ n) (e : Fin n → M) :
      Semiformula.Eval s e ε (replaceSetRelationsAtom B a v) ↔ s'.rel a (fun i ↦ (v i).val s' e ε) := by
    have hv : (fun i ↦ (mixedVariableTerm (v i)).val s e ε) = (fun i ↦ (v i).val s' e ε) :=
      funext (fun i ↦ mixedVariableTerm_val s Q (v i) e ε)
    cases a with
    | inl R => exact (congrArg (s.rel (.inl R)) hv).to_iff
    | inr j =>
      apply Semiformula.eval_operator.trans
      exact (congrArg (Q j) hv).to_iff
  induction φ with
  | rel a v => exact atom a v e
  | nrel a v =>
    change Semiformula.Eval s e ε (∼(replaceSetRelationsAtom B a v)) ↔ ¬ _
    simpa using not_congr (atom a v e)
  | verum => rfl
  | falsum => rfl
  | and a b h k => exact and_congr (h e) (k e)
  | or a b h k => exact or_congr (h e) (k e)
  | all a h => exact forall_congr' (fun x ↦ h (x :> e))
  | exs a h => exact exists_congr (fun x ↦ h (x :> e))

private theorem mixedVariableTerm_emb {n} (t : ClosedSemiterm L[E] n) :
    Rew.emb (ξ := ℕ) (mixedVariableTerm (F := F) t) = mixedVariableTerm (Rew.emb t) := by
  cases t with | bvar => rfl | fvar i => exact i.elim | func f _ => exact isEmptyElim f

private theorem emb_replaceSetRelationsAtom (B : {r : ℕ} → E r → Semisentence L[F] r)
    {k n} (a : L[E].Rel k) (v : Fin k → ClosedSemiterm L[E] n) :
    Rewriting.emb (ξ := ℕ) (replaceSetRelationsAtom B a v) = replaceSetRelationsAtom B a (fun i ↦ Rew.emb (v i)) := by
  have h := funext (fun i ↦ mixedVariableTerm_emb (F := F) (v i))
  cases a with
  | inl R => exact congrArg (Semiformula.rel (L := L[F]) (Sum.inl R)) h
  | inr j =>
    change Rewriting.emb ((Rewriting.emb (B j) : Semisentence _ k) ⇜ _) = Rewriting.emb (B j) ⇜ _
    have hid : (Rewriting.emb (B j) : Semisentence _ k) = B j := by simp [Rewriting.emb]
    rw [hid, Rewriting.emb_subst_eq_subst_emb, h]

theorem coe_replaceSetRelations (B : {r : ℕ} → E r → Semisentence L[F] r) {n : ℕ}
    (φ : Semisentence L[E] n) :
    ((replaceSetRelations B φ : Semisentence L[F] n) : SyntacticSemiformula L[F] n) =
      replaceSetRelations B (φ : SyntacticSemiformula L[E] n) := by
  induction φ with
  | rel a v => exact emb_replaceSetRelationsAtom B a v
  | nrel a v =>
    change Rew.emb ▹ ∼(replaceSetRelationsAtom B a v) = ∼(_)
    exact (Semiformula.rewAux_neg Rew.emb _).trans (congrArg (∼·) (emb_replaceSetRelationsAtom B a v))
  | verum => rfl
  | falsum => rfl
  | and p q h k => exact congrArg₂ (· ⋏ ·) h k
  | or p q h k => exact congrArg₂ (· ⋎ ·) h k
  | all p h =>
    change Rew.emb ▹ (∀⁰ _) = replaceSetRelations B (Rew.emb ▹ (∀⁰ p))
    simp only [Rewriting.app_all,Rew.q_emb]
    exact congrArg (∀⁰ ·) h
  | exs p h =>
    change Rew.emb ▹ (∃⁰ _) = replaceSetRelations B (Rew.emb ▹ (∃⁰ p))
    simp only [Rewriting.app_exs,Rew.q_emb]
    exact congrArg (∃⁰ ·) h

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Literal equality of native syntax, including at binders and for nonstandard
slot bodies. Agreement is needed only on the source formula's support. -/
theorem nativeSetExpansion_value_replaceSetRelations
    (B : {k : ℕ} → E k → Semisentence L[F] k) (Q : {k : ℕ} → E k → Prop)
    (src : {k : ℕ} → E k → V) (hs : ∀ {k} (i : E k), IsInternalSetFormula (∅ : V) (k : V) (src i))
    (dst : {k : ℕ} → F k → V) (ht : ∀ {k} (i : F k), IsInternalSetFormula (∅ : V) (k : V) (dst i))
    (hAgree : ∀ {k} (i : E k), Q i → (nativeSetExpansion dst ht).value (B i : SyntacticSemiformula L[F] k) = src i)
    {n} (φ : SyntacticSemiformula L[E] n) :
    setRelationsSatisfy Q φ → (nativeSetExpansion dst ht).value (replaceSetRelations B φ) =
      (nativeSetExpansion src hs).value φ := by
  let I := nativeSetExpansion dst ht
  let J := nativeSetExpansion src hs
  have atom {n k} (a : L[E].Rel k) (v : Fin k → SyntacticSemiterm L[E] n) (H : setRelationSatisfies Q a) :
      I.value (replaceSetRelationsAtom B a v) = J.value (.rel a v) := by
    cases a with
    | inl R =>
      change internalSetPredicateCall _ _ _ (fun i ↦ quoteTerm _ _ (setVariableTerm (mixedVariableTerm (F := F) (v i)))) = _
      rw [show (fun i ↦ quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (mixedVariableTerm (F := F) (v i)))) =
        (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (v i))) from
          funext (fun i ↦ congrArg (quoteTerm _ _) (setVariableTerm_mixed (F := F) (v i)))]
      rfl
    | inr j =>
      apply (I.value_operator (B j) _).trans
      change internalSetPredicateCall _ _ (I.value (B j : SyntacticSemiformula L[F] k)) _ =
        internalSetPredicateCall _ _ (src j) _
      rw [show I.value (B j : SyntacticSemiformula L[F] k) = src j from hAgree j H]
      exact congrArg (internalSetPredicateCall (ω : V) (n : V) (src j))
        (funext (fun i ↦ congrArg (quoteTerm _ _) (setVariableTerm_mixed (F := F) (v i))))
  induction φ with
  | rel a v => exact atom a v
  | nrel a v => exact fun h ↦ (I.value_neg _).trans (congrArg internalSetNeg (atom a v h))
  | verum => exact fun _ ↦ rfl
  | falsum => exact fun _ ↦ rfl
  | and a b h k => exact fun hs ↦ congrArg₂ internalSetAnd (h hs.1) (k hs.2)
  | or a b h k => exact fun hs ↦ congrArg₂ internalSetOr (h hs.1) (k hs.2)
  | all a h => exact fun hs ↦ congrArg internalSetAll (h hs)
  | exs a h => exact fun hs ↦ congrArg internalSetExs (h hs)

/-- The common case of collapsing any supported family of symbols to one
native hole. The hole code itself is never decoded as external syntax. -/
theorem nativeSetPredicateExpansion_value_replaceSetRelations {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    (B : {k : ℕ} → E k → Semisentence L[Language.SingleSetRelation r] k) (Q : {k : ℕ} → E k → Prop)
    (src : {k : ℕ} → E k → V) (hs : ∀ {k} (i : E k), IsInternalSetFormula (∅ : V) (k : V) (src i))
    (hAgree : ∀ {k} (i : E k), Q i → schematicPredicateStep (B i) p = src i)
    {n} (φ : Semisentence L[E] n) (hSupport : setRelationsSatisfy Q (φ : SyntacticSemiformula L[E] n)) :
    (nativeSetPredicateExpansion hp).value ((replaceSetRelations B φ : Semisentence L[Language.SingleSetRelation r] n) :
      SyntacticSemiformula L[Language.SingleSetRelation r] n) = (nativeSetExpansion src hs).value (φ : SyntacticSemiformula L[E] n) := by
  rw [coe_replaceSetRelations]
  exact nativeSetExpansion_value_replaceSetRelations B Q src hs (fun {_} (_ : Language.SingleSetRelation r _) ↦ p)
    (fun i ↦ i.down ▸ hp) (fun i hi ↦ (schematicPredicateStep_eq (B i) hp).symm.trans (hAgree i hi)) _ hSupport

end LO.FirstOrder.SetTheory
