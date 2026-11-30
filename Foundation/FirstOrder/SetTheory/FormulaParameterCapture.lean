module

public import Foundation.FirstOrder.Basic.Semantics.Semantics

@[expose] public section
namespace LO.FirstOrder.Semiformula

theorem captureParameters_no_free {L : Language} {n : ℕ}
    (φ : SyntacticSemiformula L n) :
    (Rew.fixitr n φ.fvSup ▹ φ).freeVariables = ∅ := by
  ext x
  suffices ¬(Rew.fixitr n φ.fvSup ▹ φ).FVar? x by simpa using this
  rw [Rew.eq_bind (Rew.fixitr n φ.fvSup)]
  intro h
  rcases fvar?_rew h with (⟨i,hi⟩ | ⟨i,hi,hx⟩)
  · simp at hi
  · have hlt := lt_fvSup_of_fvar? hi
    simp [Rew.fixitr_fvar,hlt] at hx

/-- Replace the finitely many free names of a fixed formula by additional
bound parameters. Existing bound variables remain first in the tuple.
This is external syntax manipulation, not a truth predicate. -/
def captureParameters {L : Language} {n : ℕ} (φ : SyntacticSemiformula L n) :
    Semisentence L (φ.fvSup + n) :=
  Rew.map (Fin.cast (Nat.add_comm n φ.fvSup)) Empty.elim ▹
    (Rew.fixitr n φ.fvSup ▹ φ).toEmpty (captureParameters_no_free φ)

/-- Capturing parameters preserves evaluation in every structure. -/
theorem eval_captureParameters {L : Language} {M : Type*} (s : Structure L M)
    {n : ℕ} (φ : SyntacticSemiformula L n) (e : Fin n → M) (ε : ℕ → M) :
    Evalb s (Matrix.appendr e (fun i : Fin φ.fvSup ↦ ε i.val))
      (captureParameters φ) ↔ Eval s e ε φ := by
  unfold captureParameters
  rw [eval_map]
  simp only [Empty.eq_elim]
  change Evalb s _ _ ↔ _
  rw [← eval_toEmpty (f := ε),eval_rew]
  have hb : (Semiterm.val s
      (Matrix.appendr e (fun i : Fin φ.fvSup ↦ ε i.val) ∘
        Fin.cast (Nat.add_comm n φ.fvSup)) ε ∘
      Rew.fixitr n φ.fvSup ∘ Semiterm.bvar) = e := by
    funext i
    simp [Function.comp_def,Matrix.appendr,Matrix.vecAppend_eq_ite]
  rw [hb]
  apply eval_iff_of_funEqOn φ
  intro i hi
  have hlt := lt_fvSup_of_fvar? hi
  simp [Function.comp_def,Rew.fixitr_fvar,hlt,Matrix.appendr,Matrix.vecAppend_eq_ite]

end LO.FirstOrder.Semiformula
