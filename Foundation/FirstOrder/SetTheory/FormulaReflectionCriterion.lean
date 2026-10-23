module

public import Foundation.FirstOrder.SetTheory.SetModelSemantics
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

/-- Evaluation of one fixed external formula with its quantifiers restricted
to a class. This is recursion on external syntax, not an ambient truth
predicate for arbitrary internal formula codes. -/
def evalInClass (U : V → Prop) : {n : ℕ} →
    (Fin n → V) → Semisentence ℒₛₑₜ n → Prop
  | _, _, ⊤ => True
  | _, _, ⊥ => False
  | _, e, .rel r v => Semiformula.Evalbm V e (.rel r v)
  | _, e, .nrel r v => Semiformula.Evalbm V e (.nrel r v)
  | _, e, φ ⋏ ψ => evalInClass U e φ ∧ evalInClass U e ψ
  | _, e, φ ⋎ ψ => evalInClass U e φ ∨ evalInClass U e ψ
  | _, e, ∀⁰ φ => ∀ x, U x → evalInClass U (x :> e) φ
  | _, e, ∃⁰ φ => ∃ x, U x ∧ evalInClass U (x :> e) φ

omit [SetStructure V] in
private theorem reflection_tuple_eta {n : ℕ} (e : Fin (n + 1) → V) :
    e 0 :> (fun i : Fin n ↦ e i.succ) = e := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Class evaluation is definable for each fixed formula whenever the
class is definable. Parameters in a definition of the class are allowed. -/
theorem evalInClass_definable (U : V → Prop) (hU : ℒₛₑₜ-predicate[V] U)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    Language.Definable ℒₛₑₜ (fun e : Fin n → V ↦ evalInClass U e φ) := by
  letI := hU
  induction φ with
  | verum => exact Language.Definable.const True
  | falsum => exact Language.Definable.const False
  | rel r v =>
    exact (show Defined (fun e ↦ Semiformula.Evalbm V e (.rel r v)) (.rel r v) from
      ⟨fun _ ↦ Iff.rfl⟩).to_definable
  | nrel r v =>
    exact (show Defined (fun e ↦ Semiformula.Evalbm V e (.nrel r v)) (.nrel r v) from
      ⟨fun _ ↦ Iff.rfl⟩).to_definable
  | and φ ψ ihφ ihψ => exact ihφ.and ihψ
  | or φ ψ ihφ ihψ => exact ihφ.or ihψ
  | all φ ih =>
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinablePred.comp (Language.DefinableFunction.projection 0)
    · simpa only [reflection_tuple_eta] using ih
  | exs φ ih =>
    apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinablePred.comp (Language.DefinableFunction.projection 0)
    · simpa only [reflection_tuple_eta] using ih

theorem evalInClass_univ {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) :
    evalInClass (fun _ : V ↦ True) e φ ↔ V ⊧/e φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ ψ ihφ ihψ => simpa [evalInClass] using and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ => simpa [evalInClass] using or_congr (ihφ e) (ihψ e)
  | all φ ih => simpa [evalInClass] using (forall_congr' (fun x ↦ ih (x :> e)))
  | exs φ ih => simpa [evalInClass] using (exists_congr (fun x ↦ ih (x :> e)))

private theorem reflection_term_relativize {n : ℕ} (A : V) (e : Fin n → V)
    (t : Semiterm ℒₛₑₜ Empty n) :
    Semiterm.valm V e (setRelativizedAssignment A Empty.elim)
      (Rew.rewriteMap some t) = Semiterm.valm V e Empty.elim t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

/-- Class evaluation specializes to the established set relativization,
including empty carriers and parameter tuples not lying in the carrier. -/
theorem evalInClass_mem_iff_evalInSet {n : ℕ} (A : V)
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) :
    evalInClass (fun x ↦ x ∈ A) e φ ↔ evalInSet A e Empty.elim φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    unfold evalInClass evalInSet
    simp only [Semiformula.relativizeToSet, Semiformula.eval_rel,
      reflection_term_relativize]
  | nrel r v =>
    unfold evalInClass evalInSet
    simp only [Semiformula.relativizeToSet, Semiformula.eval_nrel,
      reflection_term_relativize]
  | and φ ψ ihφ ihψ =>
    simpa only [evalInClass, evalInSet, Semiformula.relativizeToSet,
      LogicalConnective.HomClass.map_and] using and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ =>
    simpa only [evalInClass, evalInSet, Semiformula.relativizeToSet,
      LogicalConnective.HomClass.map_or] using or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    change (∀ x, x ∈ A → evalInClass (fun x ↦ x ∈ A) (x :> e) φ) ↔ _
    simp only [evalInSet, Semiformula.relativizeToSet, Semiformula.eval_ball]
    exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ ih (x :> e)))
  | exs φ ih =>
    change (∃ x, x ∈ A ∧ evalInClass (fun x ↦ x ∈ A) (x :> e) φ) ↔ _
    simp only [evalInSet, Semiformula.relativizeToSet, Semiformula.eval_bexs]
    exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ ih (x :> e)))

/-- A quantifier body and whether it asks for a witness or a counterexample.
Universal quantifiers must contribute counterexample requirements. -/
structure FormulaWitnessRule where
  arity : ℕ
  body : Semisentence ℒₛₑₜ (arity + 1)
  positive : Bool

/-- The finite collection of witness requirements for all subformulas. -/
def formulaWitnessRules : {n : ℕ} → Semisentence ℒₛₑₜ n → List FormulaWitnessRule
  | _, ⊤ => []
  | _, ⊥ => []
  | _, .rel _ _ => []
  | _, .nrel _ _ => []
  | _, φ ⋏ ψ => formulaWitnessRules φ ++ formulaWitnessRules ψ
  | _, φ ⋎ ψ => formulaWitnessRules φ ++ formulaWitnessRules ψ
  | n, ∀⁰ φ => ⟨n, φ, false⟩ :: formulaWitnessRules φ
  | n, ∃⁰ φ => ⟨n, φ, true⟩ :: formulaWitnessRules φ

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- One rule, read from a native finite assignment of parameter values.
The witness is required to be in the ambient class being reflected. -/
def FormulaWitnessRule.Holds (r : FormulaWitnessRule) (U : V → Prop) (t w : V) : Prop :=
  U w ∧ if r.positive then
    evalInClass U (w :> fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) r.body
  else ¬evalInClass U (w :> fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) r.body

theorem FormulaWitnessRule.holds_definable (r : FormulaWitnessRule)
    (U : V → Prop) (hU : ℒₛₑₜ-predicate[V] U) :
    ℒₛₑₜ-relation[V] (r.Holds U) := by
  letI := hU
  have hBody : ℒₛₑₜ-relation[V] (fun t w ↦
      evalInClass U (w :> fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) r.body) := by
    apply Language.Definable.substitution (evalInClass_definable U hU r.body)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 1
    · definability
  unfold FormulaWitnessRule.Holds
  cases r.positive <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (Language.DefinablePred.comp (Language.DefinableFunction.projection 1)).and hBody.not
  · exact (Language.DefinablePred.comp (Language.DefinableFunction.projection 1)).and hBody

/-- Finite rule indices are independent of the hull: a proper transitive
class need not contain the tags used to name its reflection requirements. -/
def formulaWitnessFamily (rs : List FormulaWitnessRule) (U : V → Prop)
    (i t w : V) : Prop :=
  ∃ j : Fin rs.length, i = ((j : ℕ) : V) ∧ (rs[j]).Holds U t w

theorem formulaWitnessFamily_definable (rs : List FormulaWitnessRule)
    (U : V → Prop) (hU : ℒₛₑₜ-predicate[V] U) :
    ℒₛₑₜ-relation₃[V] (formulaWitnessFamily rs U) := by
  unfold formulaWitnessFamily
  apply Language.Definable.fintype_exs
  intro j
  apply Language.Definable.and
  · definability
  · letI := (rs[j]).holds_definable U hU
    exact Language.DefinableRel.comp (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 2)

theorem formulaWitnessFamily_at_index (rs : List FormulaWitnessRule)
    (U : V → Prop) (j : Fin rs.length) (t w : V) :
    formulaWitnessFamily rs U ((j : ℕ) : V) t w ↔ (rs[j]).Holds U t w := by
  constructor
  · rintro ⟨k, hk, hw⟩
    have hjk : j = k := Fin.ext ((SetSyntaxQuotation.natCode_eq_iff j.val k.val).mp hk)
    simpa only [← hjk] using hw
  · intro hw
    exact ⟨j, rfl, hw⟩

/-- Reflection for a fixed formula, relative to a possibly proper class. -/
def ReflectsFormulaInClass (U : V → Prop) (H : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) : Prop :=
  ∀ e : Fin n → V, (∀ i, e i ∈ H) →
    (evalInSet H e Empty.elim φ ↔ evalInClass U e φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
/-- The finite-formula Tarski--Vaught criterion. No transitivity of the
hull is needed; atomic membership and equality are induced from the ambient
universe. Counterexample closure handles universal quantifiers. -/
theorem reflectsFormulaInClass_of_witness_rules (U : V → Prop) (H : V)
    (hHU : ∀ x ∈ H, U x) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (hRules : ∀ r ∈ formulaWitnessRules φ, ∀ e : Fin r.arity → V,
      (∀ i, e i ∈ H) →
      (∃ w, U w ∧ if r.positive then evalInClass U (w :> e) r.body
        else ¬evalInClass U (w :> e) r.body) →
      ∃ w ∈ H, if r.positive then evalInClass U (w :> e) r.body
        else ¬evalInClass U (w :> e) r.body) :
    ReflectsFormulaInClass U H φ := by
  suffices ∀ e : Fin n → V, (∀ i, e i ∈ H) →
      (evalInClass (fun x ↦ x ∈ H) e φ ↔ evalInClass U e φ) by
    intro e he
    exact (evalInClass_mem_iff_evalInSet H φ e).symm.trans (this e he)
  induction φ with
  | verum => intro _ _; rfl
  | falsum => intro _ _; rfl
  | rel r v => intro _ _; rfl
  | nrel r v => intro _ _; rfl
  | and φ ψ ihφ ihψ =>
    intro e he
    exact and_congr (ihφ (fun r hr ↦ hRules r (List.mem_append_left _ hr)) e he)
      (ihψ (fun r hr ↦ hRules r (List.mem_append_right _ hr)) e he)
  | or φ ψ ihφ ihψ =>
    intro e he
    exact or_congr (ihφ (fun r hr ↦ hRules r (List.mem_append_left _ hr)) e he)
      (ihψ (fun r hr ↦ hRules r (List.mem_append_right _ hr)) e he)
  | @all n φ ih =>
    have ih' := ih (fun r hr ↦ hRules r (List.mem_cons_of_mem _ hr))
    intro e he
    constructor
    · intro h x hx
      by_contra hn
      obtain ⟨w, hw, hNot⟩ := hRules ⟨n, φ, false⟩ (List.mem_cons_self) e he ⟨x, hx, hn⟩
      exact hNot ((ih' (w :> e) (Fin.cases hw he)).mp (h w hw))
    · intro h x hx
      exact (ih' (x :> e) (Fin.cases hx he)).mpr (h x (hHU x hx))
  | @exs n φ ih =>
    have ih' := ih (fun r hr ↦ hRules r (List.mem_cons_of_mem _ hr))
    intro e he
    constructor
    · rintro ⟨x, hx, hφ⟩
      exact ⟨x, hHU x hx, (ih' (x :> e) (Fin.cases hx he)).mp hφ⟩
    · intro h
      obtain ⟨w, hw, hφ⟩ := hRules ⟨n, φ, true⟩ (List.mem_cons_self) e he h
      exact ⟨w, hw, (ih' (w :> e) (Fin.cases hw he)).mpr hφ⟩

end LO.FirstOrder.SetTheory
