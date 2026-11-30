module

public import Foundation.FirstOrder.SetTheory.ConstructibleClass

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Insert the additional parameter naming the separating domain after
the distinguished input, leaving every old parameter in its old order. -/
private def separationBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def separationFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0,#1]) ⋏
    ((Rew.map (separationBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
/-- Bound-variable renaming in a set carrier, through the established
subtype semantics. Only actual finite parameter tuples are used. -/
private theorem evalInSet_boundMap {n m : ℕ} (A : V)
    (φ : Semisentence ℒₛₑₜ n) (b : Fin n → Fin m)
    (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    evalInSet A e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet A (e ∘ b) Empty.elim φ := by
  letI : SetStructure {x : V // x ∈ A} := submodel (fun x : V ↦ x ∈ A)
  let eA : Fin m → {x : V // x ∈ A} := fun i ↦ ⟨e i, he i⟩
  have hLeft : Semiformula.Evalbm {x : V // x ∈ A} eA
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet A e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype A ((Rew.map b (id : Empty → Empty)) ▹ φ) eA Empty.elim
  have hRight : Semiformula.Evalbm {x : V // x ∈ A} (eA ∘ b) φ ↔
      evalInSet A (e ∘ b) Empty.elim φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype A φ (eA ∘ b) Empty.elim
  have hMap : Semiformula.Evalbm {x : V // x ∈ A} eA
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      Semiformula.Evalbm {x : V // x ∈ A} (eA ∘ b) φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      Semiformula.eval_map (s := standardStructure {x : V // x ∈ A})
        b (id : Empty → Empty) eA Empty.elim φ
  exact hLeft.symm.trans (hMap.trans hRight)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem separationFormula_eval {n : ℕ} (A X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ A) (he : ∀ i, e i ∈ A) (z : V) (hz : z ∈ A) :
    evalInSet A (z :> X :> e) Empty.elim (separationFormula φ) ↔
      z ∈ X ∧ evalInSet A (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ separationBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change evalInSet A (z :> X :> e) Empty.elim
      ((.rel Language.Set.Rel.mem ![#0,#1]) ⋏
        ((Rew.map (separationBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  change (evalInSet A (z :> X :> e) Empty.elim
      (.rel Language.Set.Rel.mem ![#0,#1]) ∧
        evalInSet A (z :> X :> e) Empty.elim
          ((Rew.map (separationBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_boundMap A φ (separationBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

/-- Separation in the constructible class for a fixed external formula
with an arbitrary actual finite tuple of constructible parameters.
Reflection is relative to L, and Def admits the resulting subset into
the next constructible stage. No ambient subset closure of L is assumed. -/
theorem exists_constructible_separation {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsConstructible (e i)) {X : V} (hX : IsConstructible X) :
    ∃ Y : V, IsConstructible Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass IsConstructible (z :> e) φ := by
  have hPred : ℒₛₑₜ-predicate[V]
      (fun z ↦ evalInClass IsConstructible (z :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable IsConstructible IsConstructible.definable φ)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e j)
  obtain ⟨Y, hY⟩ := separation_exists X
    (fun z ↦ evalInClass IsConstructible (z :> e) φ) hPred
  obtain ⟨α, hα, hXα, heα⟩ := exists_constructibleHierarchy_stage_for_params X hX e he
  let p : FormulaReflectionRequest := ⟨n + 1, φ⟩
  obtain ⟨δ, hδ, _hαδ, hStage, hReflect⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit [p]
      (constructibleHierarchy α) hα (fun x hx ↦ ⟨α, hα, hx⟩)
  have hXδ : X ∈ constructibleHierarchy δ := hStage X hXα
  have heδ (i : Fin n) : e i ∈ constructibleHierarchy δ := hStage (e i) (heα i)
  have hRef := hReflect p (List.mem_cons_self)
  have hYδ : Y ⊆ constructibleHierarchy δ := by
    intro z hz
    exact (constructibleHierarchy_isTransitive hδ.1).transitive X hXδ z ((hY z).mp hz).1
  have hDef : Y ∈ definablePowerSet (constructibleHierarchy δ) := by
    apply mem_definablePowerSet_of_evalInSet (separationFormula φ) (X :> e)
      (Fin.cases hXδ heδ) hYδ
    intro z hz
    have hφ := hRef (z :> e) (Fin.cases hz heδ)
    exact (hY z).trans ((and_congr Iff.rfl hφ.symm).trans
      (separationFormula_eval (constructibleHierarchy δ) X φ e hXδ heδ z hz).symm)
  refine ⟨Y, ?_, hY⟩
  refine ⟨succ δ, hδ.1.succ, ?_⟩
  rw [constructibleHierarchy_succ hδ.1]
  exact hDef

end LO.FirstOrder.SetTheory
