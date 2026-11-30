module

public import Foundation.FirstOrder.SetTheory.LevyDefinability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V]
namespace LevyDefinable

/-- A dummy quantifier raises a definition into the opposite next level. -/
theorem raise {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) : LevyDefinable Γ.alt (s + 1) P := by
  have h := hP.reindex (Fin.succ : Fin k → Fin (k + 1))
  cases Γ
  · exact h.forall.of_iff (fun v ↦ by simp)
  · exact h.exists.of_iff (fun v ↦ by simp)

/-- Every bounded definition belongs to either class at every level. -/
theorem of_zero {Γ Δ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ 0 P) : LevyDefinable Δ s P := by
  induction s generalizing Δ with
  | zero => exact zero_iff.mp hP
  | succ s ih =>
    have h := (ih (Δ := Δ.alt)).raise
    simpa using h

theorem verum (Γ : Polarity) (s k : ℕ) :
    LevyDefinable Γ s (fun _ : Fin k → V ↦ True) := by
  have h : LevyDefinable Γ 0 (fun _ : Fin k → V ↦ True) :=
    ⟨⊤,.bounded Γ .verum,fun _ ↦ by simp⟩
  exact h.of_zero

theorem falsum (Γ : Polarity) (s k : ℕ) :
    LevyDefinable Γ s (fun _ : Fin k → V ↦ False) := by
  have h : LevyDefinable Γ 0 (fun _ : Fin k → V ↦ False) :=
    ⟨⊥,.bounded Γ .falsum,fun _ ↦ by simp⟩
  exact h.of_zero

theorem equal (Γ : Polarity) (s : ℕ) (i j : Fin k) :
    LevyDefinable Γ s (fun v : Fin k → V ↦ v i = v j) := by
  have h : LevyDefinable Γ 0 (fun v : Fin k → V ↦ v i = v j) :=
    ⟨.rel Language.Set.Rel.eq ![#i,#j],.bounded Γ (.rel _ _),fun _ ↦ by simp [Semiformula.eval_rel,standardStructure]⟩
  exact h.of_zero

theorem mem (Γ : Polarity) (s : ℕ) (i j : Fin k) :
    LevyDefinable Γ s (fun v : Fin k → V ↦ v i ∈ v j) := by
  have h : LevyDefinable Γ 0 (fun v : Fin k → V ↦ v i ∈ v j) :=
    ⟨.rel Language.Set.Rel.mem ![#i,#j],.bounded Γ (.rel _ _),fun _ ↦ by simp [Semiformula.eval_rel,standardStructure]⟩
  exact h.of_zero

end LevyDefinable
end LO.FirstOrder.SetTheory
