module

public import Foundation.FirstOrder.SetTheory.Z

@[expose] public section
namespace LO.FirstOrder

namespace Semiformula

/-- Relativize quantifiers to one extra free variable, `none`. Original
free variables are renamed by `some`; the original syntax is reused. -/
def relativizeToSet {ξ : Type*} : {n : ℕ} →
    Semiformula ℒₛₑₜ ξ n → Semiformula ℒₛₑₜ (Option ξ) n
  | _, ⊤ => ⊤
  | _, ⊥ => ⊥
  | _, .rel r v => .rel r (fun i ↦ Rew.rewriteMap some (v i))
  | _, .nrel r v => .nrel r (fun i ↦ Rew.rewriteMap some (v i))
  | _, φ ⋏ ψ => φ.relativizeToSet ⋏ ψ.relativizeToSet
  | _, φ ⋎ ψ => φ.relativizeToSet ⋎ ψ.relativizeToSet
  | _, ∀⁰ φ => ∀⁰[.rel Language.Mem.mem ![#0, &none]] φ.relativizeToSet
  | _, ∃⁰ φ => ∃⁰[.rel Language.Mem.mem ![#0, &none]] φ.relativizeToSet

end Semiformula

namespace SetTheory
variable {V : Type*} [SetStructure V]

local instance setElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

/-- The distinguished extra free variable names the carrier set. -/
def setRelativizedAssignment {ξ : Type*} (A : V) (ε : ξ → V) : Option ξ → V
  | none => A
  | some x => ε x

/-- Evaluation with all quantifiers restricted to the internal set `A`.
Assignments remain ambient-valued, avoiding proof-dependent arguments in
the fixed-formula definability theorem. -/
def evalInSet {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  Semiformula.Evalm V e (setRelativizedAssignment A ε) φ.relativizeToSet

private theorem setTerm_val_subtype {ξ : Type*} {n : ℕ} {A : V}
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → {x : V // x ∈ A})
    (ε : ξ → {x : V // x ∈ A}) :
    (Semiterm.valm {x : V // x ∈ A} e ε t).val =
      Semiterm.valm V (Subtype.val ∘ e) (Subtype.val ∘ ε) t := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

private theorem eval_setCarrierGuard {ξ : Type*} {n : ℕ}
    (A x : V) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V (x :> e) (setRelativizedAssignment A ε)
      (.rel (Language.Mem.mem : (ℒₛₑₜ).Rel 2) ![#0, &none]) ↔ x ∈ A := Iff.rfl

private theorem setTerm_val_renamed {ξ : Type*} {n : ℕ} {A : V}
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → {x : V // x ∈ A})
    (ε : ξ → {x : V // x ∈ A}) :
    Semiterm.valm V (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
      (Rew.rewriteMap some t) = (Semiterm.valm {x : V // x ∈ A} e ε t).val := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

private theorem setRel_val_subtype {ξ : Type*} {n k : ℕ} {A : V}
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → {x : V // x ∈ A}) (ε : ξ → {x : V // x ∈ A}) :
    (standardStructure {x : V // x ∈ A}).rel r (fun i ↦ Semiterm.valm {x : V // x ∈ A} e ε (v i)) ↔
      (standardStructure V).rel r (fun i ↦ Semiterm.valm V (Subtype.val ∘ e)
        (setRelativizedAssignment A (Subtype.val ∘ ε)) (Rew.rewriteMap some (v i))) := by
  cases r with
  | eq =>
    change Semiterm.valm {x : V // x ∈ A} e ε (v 0) = Semiterm.valm {x : V // x ∈ A} e ε (v 1) ↔
      Semiterm.valm V (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 0)) =
      Semiterm.valm V (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 1))
    rw [setTerm_val_renamed (v 0) e ε, setTerm_val_renamed (v 1) e ε]
    exact Subtype.val_injective.eq_iff.symm
  | mem =>
    change (Semiterm.valm {x : V // x ∈ A} e ε (v 0)).val ∈
      (Semiterm.valm {x : V // x ∈ A} e ε (v 1)).val ↔
      Semiterm.valm V (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 0)) ∈
      Semiterm.valm V (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 1))
    rw [setTerm_val_renamed (v 0) e ε, setTerm_val_renamed (v 1) e ε]

/-- Relativized ambient evaluation agrees with evaluation in the existing
induced-membership subtype. This includes arbitrary external free-variable
types and needs no axioms or nonemptiness of the carrier. -/
theorem evalInSet_iff_subtype {ξ : Type*} {n : ℕ} (A : V)
    (φ : Semiformula ℒₛₑₜ ξ n) (e : Fin n → {x : V // x ∈ A})
    (ε : ξ → {x : V // x ∈ A}) :
    Semiformula.Evalm {x : V // x ∈ A} e ε φ ↔
      evalInSet A (Subtype.val ∘ e) (Subtype.val ∘ ε) φ := by
  unfold evalInSet
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    exact setRel_val_subtype r v e ε
  | nrel r v =>
    exact not_congr (setRel_val_subtype r v e ε)
  | and φ ψ ihφ ihψ =>
    simpa only [Semiformula.relativizeToSet, LogicalConnective.HomClass.map_and] using and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ =>
    simpa only [Semiformula.relativizeToSet, LogicalConnective.HomClass.map_or] using or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    simp only [Semiformula.relativizeToSet, Semiformula.eval_ball, eval_setCarrierGuard]
    constructor
    · intro h x hx
      have hh := (ih (⟨x, hx⟩ :> e)).mp (h ⟨x, hx⟩)
      simpa only [Matrix.comp_vecCons''] using hh
    · intro h x
      apply (ih (x :> e)).mpr
      simpa only [Matrix.comp_vecCons''] using h x.val x.property
  | exs φ ih =>
    simp only [Semiformula.relativizeToSet, Semiformula.eval_bexs, eval_setCarrierGuard]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.property, by simpa only [Matrix.comp_vecCons''] using (ih (x :> e)).mp hx⟩
    · rintro ⟨x, hx, hφ⟩
      exact ⟨⟨x, hx⟩, (ih (⟨x, hx⟩ :> e)).mpr (by simpa only [Matrix.comp_vecCons''] using hφ)⟩

/-- For each fixed external formula and parameter assignment, relativized
evaluation is an ambient first-order definable relation on its tuple of
bound-variable values. This is not a uniform internal truth predicate. -/
theorem evalInSet_definable {ξ : Type*} {n : ℕ} (A : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    Language.Definable ℒₛₑₜ (fun e : Fin n → V ↦ evalInSet A e ε φ) := by
  refine ⟨Rew.rewriteMap (setRelativizedAssignment A ε) ▹ φ.relativizeToSet, ?_⟩
  intro e
  simpa only [evalInSet, Function.id_def] using
    Semiformula.eval_rewriteMap (s := standardStructure V)
      (ε₂ := id) (e := e) (setRelativizedAssignment A ε) φ.relativizeToSet

theorem evalInSet_predicate_definable {ξ : Type*} (A : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) :
    ℒₛₑₜ-predicate[V] (fun z ↦ evalInSet A ![z] ε φ) := by
  apply (evalInSet_definable A ε φ).of_iff
  intro e
  have he : ![e 0] = e := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  change evalInSet A ![e 0] ε φ ↔ evalInSet A e ε φ
  rw [he]

/-- Sentence satisfaction in the set, expressed by relativized evaluation. -/
def setModelsSentence (A : V) (σ : Sentence ℒₛₑₜ) : Prop :=
  evalInSet A ![] Empty.elim σ

/-- External theory satisfaction, with each sentence evaluated in the set. -/
def setModelsTheory (A : V) (T : Theory ℒₛₑₜ) : Prop :=
  ∀ σ ∈ T, setModelsSentence A σ

theorem setModelsSentence_iff_subtype (A : V) [Nonempty {x : V // x ∈ A}]
    (σ : Sentence ℒₛₑₜ) :
    setModelsSentence A σ ↔ {x : V // x ∈ A} ⊧ₘ σ := by
  simpa only [setModelsSentence, models_iff, Matrix.empty_eq, Empty.eq_elim] using
    (evalInSet_iff_subtype A σ ![] Empty.elim).symm

theorem setModelsTheory_iff_subtype (A : V) [Nonempty {x : V // x ∈ A}]
    (T : Theory ℒₛₑₜ) :
    setModelsTheory A T ↔ {x : V // x ∈ A} ⊧ₘ* T := by
  rw [modelsTheory_iff]
  exact ⟨fun h _ hσ ↦ (setModelsSentence_iff_subtype A _).mp (h _ hσ),
    fun h σ hσ ↦ (setModelsSentence_iff_subtype A _).mpr (h hσ)⟩

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Separation supplies the truth-defined subset of an internal set for
one fixed formula. No internal collection of all truth predicates is used. -/
theorem exists_setFormulaTruthSet {ξ : Type*} (A X : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) :
    ∃ Y : V, ∀ z : V, z ∈ Y ↔ z ∈ X ∧ evalInSet A ![z] ε φ := by
  exact separation_exists X (fun z ↦ evalInSet A ![z] ε φ) (evalInSet_predicate_definable A ε φ)

/-- A truth-defined internal subset for a fixed formula and assignment. -/
noncomputable def setFormulaTruthSet {ξ : Type*} (A X : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) : V :=
  sep X (fun z ↦ evalInSet A ![z] ε φ) (evalInSet_predicate_definable A ε φ)

@[simp] theorem mem_setFormulaTruthSet {ξ : Type*} {A X z : V} {ε : ξ → V}
    {φ : Semiformula ℒₛₑₜ ξ 1} :
    z ∈ setFormulaTruthSet A X ε φ ↔ z ∈ X ∧ evalInSet A ![z] ε φ := mem_sep_iff

end SetTheory
end LO.FirstOrder
