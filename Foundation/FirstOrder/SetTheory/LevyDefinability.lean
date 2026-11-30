module

public import Foundation.FirstOrder.SetTheory.LevyHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

/-- The external Levy hierarchy up to equivalence in a fixed structure V,
with finitely many parameters from V allowed in its defining formula.
The witness is an actual strict alternating normal form. This is not an
internal truth predicate or a classification of arbitrary native codes. -/
def LevyDefinable (Γ : Polarity) (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  ∃ φ : Semiformula ℒₛₑₜ V k,
    IsLevyNormal Γ s φ ∧ ∀ v, P v ↔ Semiformula.Evalm V v id φ

abbrev IsSigmaDefinable (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  LevyDefinable 𝚺 s P

abbrev IsPiDefinable (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  LevyDefinable 𝚷 s P

abbrev IsDeltaDefinable (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  IsSigmaDefinable s P ∧ IsPiDefinable s P

namespace LevyDefinable

theorem of_iff {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (h : ∀ v, P v ↔ Q v) : LevyDefinable Γ s Q := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  exact ⟨φ, hφ, fun v ↦ (h v).symm.trans (hPφ v)⟩

theorem reindex {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (σ : Fin k → Fin l) :
    LevyDefinable Γ s (fun v : Fin l → V ↦ P (fun i ↦ v (σ i))) := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  refine ⟨Rew.map σ id ▹ φ, hφ.rew (Rew.map σ id), ?_⟩
  intro v
  simpa only [Semiformula.eval_map, Function.comp_def, id_eq] using hPφ (fun i ↦ v (σ i))

/-- Substitution of actual set-language terms, including parameter terms,
preserves the class without adding unrestricted quantifiers. -/
theorem term_substitution {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (t : Fin k → Semiterm ℒₛₑₜ V l) :
    LevyDefinable Γ s
      (fun v : Fin l → V ↦ P (fun i ↦ (t i).valm V v id)) := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  refine ⟨φ.subst t, hφ.subst t, ?_⟩
  intro v
  simpa only [Semiformula.eval_substs] using hPφ (fun i ↦ (t i).valm V v id)

theorem not {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) : LevyDefinable Γ.alt s (fun v ↦ ¬ P v) := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  refine ⟨∼ φ, hφ.neg, ?_⟩
  intro v
  simpa using not_congr (hPφ v)

theorem zero_iff {Γ Δ : Polarity} {P : (Fin k → V) → Prop} :
    LevyDefinable Γ 0 P ↔ LevyDefinable Δ 0 P := by
  constructor <;> rintro ⟨φ, hφ, hPφ⟩
  · exact ⟨φ, .bounded Δ (IsLevyNormal.zero_iff.mp hφ), hPφ⟩
  · exact ⟨φ, .bounded Γ (IsLevyNormal.zero_iff.mp hφ), hPφ⟩

/-- A literal bounded formula with any fixed assignment of its free names
defines a level-zero predicate; free names are replaced by V-parameters. -/
theorem of_bounded {Γ : Polarity} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsMembershipBounded φ) (ε : ξ → V) :
    LevyDefinable Γ 0 (fun v ↦ Semiformula.Evalm V v ε φ) := by
  refine ⟨Rew.rewriteMap ε ▹ φ, .bounded Γ (hφ.rew (Rew.rewriteMap ε)), ?_⟩
  intro v
  simp only [Semiformula.eval_rewriteMap, id_eq]

theorem to_definable {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) : Language.Definable ℒₛₑₜ P := by
  obtain ⟨φ, _, hPφ⟩ := hP
  exact ⟨φ, fun v ↦ (hPφ v).symm⟩

theorem «exists» {s : ℕ} {R : (Fin (k + 1) → V) → Prop}
    (hR : IsPiDefinable s R) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ x, R (x :> v)) := by
  obtain ⟨φ, hφ, hRφ⟩ := hR
  refine ⟨∃⁰ φ, hφ.sigma, ?_⟩
  intro v
  simpa only [Semiformula.eval_ex] using exists_congr (fun x ↦ hRφ (x :> v))

theorem «forall» {s : ℕ} {R : (Fin (k + 1) → V) → Prop}
    (hR : IsSigmaDefinable s R) :
    IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∀ x, R (x :> v)) := by
  obtain ⟨φ, hφ, hRφ⟩ := hR
  refine ⟨∀⁰ φ, hφ.pi, ?_⟩
  intro v
  simpa only [Semiformula.eval_all] using forall_congr' (fun x ↦ hRφ (x :> v))

/-- Every positive Sigma definition has one genuine existential witness
over a Pi definition at the previous level. -/
theorem sigma_succ_iff {s : ℕ} {P : (Fin k → V) → Prop} :
    IsSigmaDefinable (s + 1) P ↔
      ∃ R : (Fin (k + 1) → V) → Prop, IsPiDefinable s R ∧
        ∀ v, P v ↔ ∃ x, R (x :> v) := by
  constructor
  · rintro ⟨_, hφ, hPφ⟩
    cases hφ with
    | sigma hφ =>
      refine ⟨fun w ↦ Semiformula.Evalm V w id _, ⟨_, hφ, fun _ ↦ Iff.rfl⟩, ?_⟩
      intro v
      simpa only [Semiformula.eval_ex] using hPφ v
  · rintro ⟨R, hR, hPR⟩
    exact hR.exists.of_iff (fun v ↦ (hPR v).symm)

/-- The dual decomposition for positive Pi definitions. -/
theorem pi_succ_iff {s : ℕ} {P : (Fin k → V) → Prop} :
    IsPiDefinable (s + 1) P ↔
      ∃ R : (Fin (k + 1) → V) → Prop, IsSigmaDefinable s R ∧
        ∀ v, P v ↔ ∀ x, R (x :> v) := by
  constructor
  · rintro ⟨_, hφ, hPφ⟩
    cases hφ with
    | pi hφ =>
      refine ⟨fun w ↦ Semiformula.Evalm V w id _, ⟨_, hφ, fun _ ↦ Iff.rfl⟩, ?_⟩
      intro v
      simpa only [Semiformula.eval_all] using hPφ v
  · rintro ⟨R, hR, hPR⟩
    exact hR.forall.of_iff (fun v ↦ (hPR v).symm)

end LevyDefinable

end LO.FirstOrder.SetTheory
