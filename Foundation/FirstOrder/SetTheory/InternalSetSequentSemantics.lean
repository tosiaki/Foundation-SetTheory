module

public import Foundation.FirstOrder.SetTheory.InternalSetSequents
public import Foundation.FirstOrder.SetTheory.InternalSetNegationSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Evaluation of a syntactic formula under a native omega assignment.
The finite bound context is empty, but free names range over omega. -/
def InternalSetOpenEval (A ε p : V) : Prop :=
  InternalSetEval A (ω : V) ε (∅ : V) p

instance InternalSetOpenEval.definable : ℒₛₑₜ-relation₃[V] InternalSetOpenEval := by
  unfold InternalSetOpenEval InternalSetEval
  exact Language.DefinableRel.comp (P := Membership.mem)
    (Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const ω)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.const ∅)

/-- A sequent is interpreted disjunctively. -/
def InternalSetSequentEval (A ε Γ : V) : Prop :=
  ∃ p ∈ Γ, InternalSetOpenEval A ε p

instance InternalSetSequentEval.definable : ℒₛₑₜ-relation₃[V] InternalSetSequentEval := by
  unfold InternalSetSequentEval
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  · exact Language.DefinableRel₃.comp (P := InternalSetOpenEval)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction.projection 0)

/-- Validity quantifies over native assignments, including nonstandard
indices. No external function space is substituted for the native one. -/
def InternalSetSequentValid (A Γ : V) : Prop :=
  ∀ ε ∈ A ^ (ω : V), InternalSetSequentEval A ε Γ

instance InternalSetSequentValid.definable : ℒₛₑₜ-relation[V] InternalSetSequentValid := by
  unfold InternalSetSequentValid
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · exact Language.DefinableRel₃.comp (P := InternalSetSequentEval)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 2)

def InternalSetOpenModelsTheory (A T : V) : Prop :=
  ∀ p ∈ T, ∀ ε ∈ A ^ (ω : V), InternalSetOpenEval A ε p

instance InternalSetOpenModelsTheory.definable :
    ℒₛₑₜ-relation[V] InternalSetOpenModelsTheory := by
  unfold InternalSetOpenModelsTheory
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · exact Language.DefinableRel₃.comp (P := InternalSetOpenEval)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.projection 1)

@[simp] theorem internalSetOpenEval_neg {A ε p : V}
    (hp : IsInternalSetOpenFormula p) :
    InternalSetOpenEval A ε (internalSetNeg p) ↔ ¬ InternalSetOpenEval A ε p :=
  internalSetEval_neg (IsInternalAssignment.empty A) hp

@[simp] theorem internalSetSequentEval_insert {A ε p Γ : V} :
    InternalSetSequentEval A ε (insert p Γ) ↔
      InternalSetOpenEval A ε p ∨ InternalSetSequentEval A ε Γ := by
  simp [InternalSetSequentEval]

@[simp] theorem internalSetSequentEval_empty (A ε : V) :
    ¬ InternalSetSequentEval A ε (∅ : V) := by
  simp [InternalSetSequentEval]

theorem InternalSetSequentEval.mono {A ε Γ Δ : V}
    (h : InternalSetSequentEval A ε Γ) (hΓΔ : Γ ⊆ Δ) :
    InternalSetSequentEval A ε Δ := by
  obtain ⟨p, hp, ht⟩ := h
  exact ⟨p, hΓΔ _ hp, ht⟩

theorem InternalSetSequentValid.mono {A Γ Δ : V}
    (h : InternalSetSequentValid A Γ) (hΓΔ : Γ ⊆ Δ) :
    InternalSetSequentValid A Δ :=
  fun ε hε ↦ (h ε hε).mono hΓΔ

theorem InternalSetSequentValid.axiom {A T Γ p : V}
    (hT : InternalSetOpenModelsTheory A T) (hpT : p ∈ T) (hpΓ : p ∈ Γ) :
    InternalSetSequentValid A Γ :=
  fun ε hε ↦ ⟨p, hpΓ, hT p hpT ε hε⟩

theorem InternalSetSequentValid.closed {A Γ p : V}
    (hp : IsInternalSetOpenFormula p) (hpΓ : p ∈ Γ)
    (hnΓ : internalSetNeg p ∈ Γ) : InternalSetSequentValid A Γ := by
  classical
  intro ε _hε
  by_cases ht : InternalSetOpenEval A ε p
  · exact ⟨p, hpΓ, ht⟩
  · exact ⟨internalSetNeg p, hnΓ, (internalSetOpenEval_neg hp).mpr ht⟩

theorem InternalSetSequentValid.verum {A Γ : V}
    (hΓ : (internalSetVerum : V) ∈ Γ) : InternalSetSequentValid A Γ :=
  fun _ε _hε ↦ ⟨internalSetVerum, hΓ,
    internalSetEval_verum (IsInternalAssignment.empty A)⟩

theorem InternalSetSequentValid.and_rule {A Γ p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hpqΓ : internalSetAnd p q ∈ Γ)
    (hP : InternalSetSequentValid A (insert p Γ))
    (hQ : InternalSetSequentValid A (insert q Γ)) :
    InternalSetSequentValid A Γ := by
  classical
  intro ε hε
  by_cases hΓ : InternalSetSequentEval A ε Γ
  · exact hΓ
  · have htP := (internalSetSequentEval_insert.mp (hP ε hε)).resolve_right hΓ
    have htQ := (internalSetSequentEval_insert.mp (hQ ε hε)).resolve_right hΓ
    exact ⟨internalSetAnd p q, hpqΓ,
      (internalSetEval_and (IsInternalAssignment.empty A) hp hq).mpr ⟨htP, htQ⟩⟩

theorem InternalSetSequentValid.or_rule {A Γ p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hpqΓ : internalSetOr p q ∈ Γ)
    (hPQ : InternalSetSequentValid A (insert p (insert q Γ))) :
    InternalSetSequentValid A Γ := by
  intro ε hε
  have ht := internalSetSequentEval_insert.mp (hPQ ε hε)
  rcases ht with htP | ht
  · exact ⟨internalSetOr p q, hpqΓ,
      (internalSetEval_or (IsInternalAssignment.empty A) hp hq).mpr (Or.inl htP)⟩
  · rcases internalSetSequentEval_insert.mp ht with htQ | hΓ
    · exact ⟨internalSetOr p q, hpqΓ,
        (internalSetEval_or (IsInternalAssignment.empty A) hp hq).mpr (Or.inr htQ)⟩
    · exact hΓ

theorem InternalSetSequentValid.cut {A Γ p : V}
    (hp : IsInternalSetOpenFormula p)
    (hP : InternalSetSequentValid A (insert p Γ))
    (hN : InternalSetSequentValid A (insert (internalSetNeg p) Γ)) :
    InternalSetSequentValid A Γ := by
  classical
  intro ε hε
  by_cases hΓ : InternalSetSequentEval A ε Γ
  · exact hΓ
  · have ht := (internalSetSequentEval_insert.mp (hP ε hε)).resolve_right hΓ
    have hn := (internalSetSequentEval_insert.mp (hN ε hε)).resolve_right hΓ
    exact ((internalSetOpenEval_neg hp).mp hn ht).elim

/-- A nonempty carrier supplies a constant native omega assignment, so
the empty sequent is not valid. This uses no choice principle. -/
theorem not_internalSetSequentValid_empty {A : V} (hA : IsNonempty A) :
    ¬ InternalSetSequentValid A (∅ : V) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨ε, hε, _⟩ := graph_exists_mem_function_of_definableFunction (ω : V) A
    (fun _ ↦ a) (by definability) (fun _ _ ↦ ha)
  intro h
  exact internalSetSequentEval_empty A ε (h ε hε)

end LO.FirstOrder.SetTheory

