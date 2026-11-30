module

public import Foundation.FirstOrder.SetTheory.LevyClosure
public import Foundation.FirstOrder.SetTheory.LevyDefinabilityLifting

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace LevyDefinable

/-- Existential projection of a positive Sigma relation defines its domain.
No single-valuedness or totality is required. -/
theorem domain {s k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y) := by
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ] using hR.exs

/-- A single-valued Sigma relation with a Pi domain is also Pi. The Sigma
classification of its domain already follows from `domain`. -/
theorem partialGraph_isPi_of_domain {s k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)))
    (hD : IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y))
    (hUnique : ∀ v y z, R v y → R v z → y = z) :
    IsPiDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)) := by
  have hR' : IsSigmaDefinable (s + 1)
      (fun w : Fin (k + 2) → V ↦ R (fun i ↦ w i.succ.succ) (w 0)) :=
    hR.reindex (Fin.cases 0 (fun i ↦ i.succ.succ))
  have hEq : IsPiDefinable (s + 1)
      (fun w : Fin (k + 2) → V ↦ w 0 = w 1) :=
    LevyDefinable.equal 𝚷 (s + 1) 0 1
  have hImp : IsPiDefinable (s + 1)
      (fun w : Fin (k + 2) → V ↦
        R (fun i ↦ w i.succ.succ) (w 0) → w 0 = w 1) :=
    (hR'.not.or hEq).of_iff (fun _ ↦ imp_iff_not_or.symm)
  have hAll := hImp.all
  have hDomain := hD.reindex (fun i ↦ i.succ)
  apply (hDomain.and hAll).of_iff
  intro w
  change ((∃ z, R (w ·.succ) z) ∧
    ∀ z, R (w ·.succ) z → z = w 0) ↔ R (w ·.succ) (w 0)
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    exact h z hz ▸ hz
  · intro h
    exact ⟨⟨w 0, h⟩, fun z hz ↦ hUnique _ _ _ hz h⟩

/-- A partial Sigma function whose domain is Delta has a Delta graph.
Only the Pi half of the domain hypothesis is needed. -/
theorem partialGraph_isDelta_of_domain {s k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)))
    (hD : IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y))
    (hUnique : ∀ v y z, R v y → R v z → y = z) :
    IsDeltaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)) :=
  ⟨hR, hR.partialGraph_isPi_of_domain hD hUnique⟩

/-- Relational composition preserves positive Sigma complexity, including
for partial graphs. This statement does not require single-valuedness. -/
theorem composeGraph {s : ℕ} {R S : V → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ R (w 1) (w 0)))
    (hS : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ S (w 1) (w 0))) :
    IsSigmaDefinable (s + 1)
      (fun w : Fin 2 → V ↦ ∃ y, R (w 1) y ∧ S y (w 0)) := by
  have hR' : IsSigmaDefinable (s + 1)
      (fun w : Fin 3 → V ↦ R (w 2) (w 0)) := by
    simpa using hR.reindex ![0, 2]
  have hS' : IsSigmaDefinable (s + 1)
      (fun w : Fin 3 → V ↦ S (w 0) (w 1)) := by
    simpa using hS.reindex ![1, 0]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ] using (hR'.and hS').exs

/-- Existential pullback of a Sigma predicate through a Sigma relation
preserves its positive level. For a partial function it includes precisely
the inputs in its domain whose value satisfies the predicate. -/
theorem predicate_preimage {s k : ℕ} {R : (Fin k → V) → V → Prop} {P : V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)))
    (hP : IsSigmaDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y ∧ P y) := by
  have hP' : IsSigmaDefinable (s + 1)
      (fun w : Fin (k + 1) → V ↦ P (w 0)) :=
    hP.reindex (fun _ ↦ 0)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ] using (hR.and hP').exs

/-- A total function with a positive Sigma graph has a Delta graph. Unlike
a partial function, it needs no additional domain-complexity assumption. -/
theorem graph_isDelta {s k : ℕ} {F : (Fin k → V) → V}
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsDeltaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ)) := by
  have hD : IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, y = F v) :=
    (LevyDefinable.verum 𝚷 (s + 1) k).of_iff (fun _ ↦ by simp)
  exact hF.partialGraph_isDelta_of_domain hD (fun _ _ _ hy hz ↦ hy.trans hz.symm)

/-- Composition of total unary functions with positive Sigma graphs has
a graph at the same Sigma level. -/
theorem function_comp {s : ℕ} {F G : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ w 0 = F (w 1)))
    (hG : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ w 0 = G (w 1))) :
    IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ w 0 = F (G (w 1))) :=
  (LevyDefinable.composeGraph (R := fun x y ↦ y = G x)
    (S := fun y z ↦ z = F y) hG hF).of_iff (fun _ ↦ by simp)

/-- Substituting a total Sigma-definable function into a Sigma predicate
preserves its positive level, with any finite input arity. -/
theorem predicate_comp {s k : ℕ} {F : (Fin k → V) → V} {P : V → Prop}
    (hP : IsSigmaDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0)))
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ P (F v)) :=
  (LevyDefinable.predicate_preimage (R := fun v y ↦ y = F v) hF hP).of_iff
    (fun _ ↦ by simp)

/-- The dual substitution theorem uses totality, so no existential
domain condition is introduced in the resulting Pi predicate. -/
theorem pi_predicate_comp {s k : ℕ} {F : (Fin k → V) → V} {P : V → Prop}
    (hP : IsPiDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0)))
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsPiDefinable (s + 1) (fun v : Fin k → V ↦ P (F v)) := by
  have hP' : IsPiDefinable (s + 1)
      (fun w : Fin (k + 1) → V ↦ P (w 0)) :=
    hP.reindex (fun _ ↦ 0)
  have hImp : IsPiDefinable (s + 1)
      (fun w : Fin (k + 1) → V ↦ w 0 = F (w ·.succ) → P (w 0)) :=
    (hF.not.or hP').of_iff (fun _ ↦ imp_iff_not_or.symm)
  exact hImp.all.of_iff (fun _ ↦ by simp)

/-- Delta predicates are closed under substitution of total functions
with positive Sigma graphs. -/
theorem delta_predicate_comp {s k : ℕ} {F : (Fin k → V) → V} {P : V → Prop}
    (hP : IsDeltaDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0)))
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsDeltaDefinable (s + 1) (fun v : Fin k → V ↦ P (F v)) :=
  ⟨hP.1.predicate_comp hF, hP.2.pi_predicate_comp hF⟩


/-- Finite conjunction at one level, used for simultaneous graph substitution. -/
private theorem finite_all {Γ : Polarity} {s k l : ℕ}
    {R : Fin l → (Fin k → V) → Prop}
    (hR : ∀ i, LevyDefinable Γ s (R i)) :
    LevyDefinable Γ s (fun v : Fin k → V ↦ ∀ i, R i v) := by
  induction l with
  | zero =>
    exact (LevyDefinable.verum Γ s k).of_iff (fun _ ↦ by simp)
  | succ l ih =>
    have hTail := ih (R := fun i ↦ R i.succ) (fun i ↦ hR i.succ)
    exact ((hR 0).and hTail).of_iff (fun _ ↦ by simp only [Fin.forall_fin_succ])

/-- A finite tuple of unrestricted witnesses is still a positive Sigma
definition. Each of the finitely many existential projections is normalized
by `exs`, without set-theoretic choice. -/
private theorem sigma_existsVector {s k l : ℕ}
    {P : (Fin k → V) → (Fin l → V) → Prop}
    (hP : IsSigmaDefinable (s + 1)
      (fun w : Fin (k + l) → V ↦
        P (fun i ↦ w (i.castAdd l)) (fun j ↦ w (j.natAdd k)))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ ys, P v ys) := by
  induction l generalizing k with
  | zero => simpa [Matrix.empty_eq] using hP
  | succ l ih =>
    suffices h : IsSigmaDefinable (s + 1)
        (fun v : Fin k → V ↦ ∃ y, ∃ ys : Fin l → V, P v (y :> ys)) by
      apply h.of_iff
      intro v
      constructor
      · rintro ⟨y, ys, h⟩
        exact ⟨y :> ys, h⟩
      · rintro ⟨ys, h⟩
        exact ⟨ys 0, (ys ·.succ), by simpa using h⟩
    apply LevyDefinable.exs
      (P := fun w : Fin (k + 1) → V ↦ ∃ ys : Fin l → V, P (w ·.succ) (w 0 :> ys))
    apply ih (P := fun w ys ↦ P (w ·.succ) (w 0 :> ys))
    let σ : Fin (k + (l + 1)) → Fin (k + 1 + l) :=
      Matrix.vecAppend rfl (fun i ↦ i.succ.castAdd l)
        (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
    apply (hP.reindex σ).of_iff
    intro v
    apply iff_of_eq
    congr
    · funext i
      apply congrArg v
      apply Fin.ext
      simp [σ, Matrix.vecAppend_eq_ite]
    · funext i
      cases i using Fin.cases with
      | zero =>
        simp only [Matrix.cons_val_zero]
        apply congrArg v
        apply Fin.ext
        simp [σ, Matrix.vecAppend_eq_ite]
      | succ i =>
        simp only [Matrix.cons_val_succ]
        apply congrArg v
        apply Fin.ext
        simp [σ, Matrix.vecAppend_eq_ite]

private theorem sigma_substitution {s k l : ℕ}
    {P : (Fin k → V) → Prop} {F : Fin k → (Fin l → V) → V}
    (hP : IsSigmaDefinable (s + 1) P)
    (hF : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F i (w ·.succ))) :
    IsSigmaDefinable (s + 1) (fun v : Fin l → V ↦ P (fun i ↦ F i v)) := by
  have hGraphs : IsSigmaDefinable (s + 1)
      (fun w : Fin (l + k) → V ↦
        ∀ i : Fin k, w (i.natAdd l) = F i (fun j ↦ w (j.castAdd k))) := by
    apply finite_all
    intro i
    exact (hF i).reindex (i.natAdd l :> fun j ↦ j.castAdd k)
  have hBody := hGraphs.and (hP.reindex (Fin.natAdd l))
  have hExists : IsSigmaDefinable (s + 1)
      (fun v : Fin l → V ↦ ∃ ys : Fin k → V,
        (∀ i, ys i = F i v) ∧ P ys) :=
    sigma_existsVector (P := fun v ys ↦ (∀ i, ys i = F i v) ∧ P ys) hBody
  apply hExists.of_iff
  intro v
  constructor
  · rintro ⟨ys, hys, hP⟩
    have hEq : ys = fun i ↦ F i v := funext hys
    exact hEq ▸ hP
  · intro hP
    exact ⟨(fun i ↦ F i v), (fun _ ↦ rfl), hP⟩

/-- Simultaneous substitution of finitely many total Sigma-definable
functions preserves either positive polarity at the same level. -/
theorem substitution {Γ : Polarity} {s k l : ℕ}
    {P : (Fin k → V) → Prop} {F : Fin k → (Fin l → V) → V}
    (hP : LevyDefinable Γ (s + 1) P)
    (hF : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F i (w ·.succ))) :
    LevyDefinable Γ (s + 1) (fun v : Fin l → V ↦ P (fun i ↦ F i v)) := by
  cases Γ with
  | sigma => exact sigma_substitution hP hF
  | pi =>
    exact (sigma_substitution hP.not hF).not.of_iff (fun _ ↦ Classical.not_not)

/-- Simultaneous composition of a finite-arity function and finitely many
total functions with positive Sigma graphs stays at the same level. -/
theorem function_substitution {s k l : ℕ} {F : (Fin k → V) → V}
    {G : Fin k → (Fin l → V) → V}
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ)))
    (hG : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = G i (w ·.succ))) :
    IsSigmaDefinable (s + 1)
      (fun v : Fin (l + 1) → V ↦ v 0 = F (fun i ↦ G i (v ·.succ))) := by
  let H : Fin (k + 1) → (Fin (l + 1) → V) → V :=
    Fin.cases (fun v ↦ v 0) (fun i v ↦ G i (v ·.succ))
  have hH : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = H i (w ·.succ)) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      exact LevyDefinable.equal 𝚺 (s + 1) 0 1
    | succ i =>
      exact (hG i).reindex (Fin.cases 0 (fun j ↦ j.succ.succ))
  simpa only [H, Fin.cases_zero, Fin.cases_succ] using hF.substitution hH

end LevyDefinable

end LO.FirstOrder.SetTheory

