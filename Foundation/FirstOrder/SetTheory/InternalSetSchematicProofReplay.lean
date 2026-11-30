module

public import Foundation.FirstOrder.Basic.Calculus2
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A hygienic syntactic interpretation of a proof language in the native
set calculus. The atomic clauses may be arbitrary native formula codes,
not necessarily quotations; shift, opening and substitution specify
exactly the compatibility with eigenvariables needed to replay a proof. -/
structure NativeSetProofInterpretation (L : Language) (V : Type*) [SetStructure V]
    [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] where
  formula : {n : ℕ} → SyntacticSemiformula L n → V
  term : SyntacticTerm L → V
  open_formula (φ : SyntacticFormula L) : IsInternalSetOpenFormula (formula φ)
  open_term (t : SyntacticTerm L) : IsInternalSetTerm (ω : V) (0 : V) (term t)
  map_neg (φ : SyntacticFormula L) : formula (∼φ) = internalSetNeg (formula φ)
  map_verum : formula (⊤ : SyntacticFormula L) = internalSetVerum
  map_and (φ ψ : SyntacticFormula L) : formula (φ ⋏ ψ) = internalSetAnd (formula φ) (formula ψ)
  map_or (φ ψ : SyntacticFormula L) : formula (φ ⋎ ψ) = internalSetOr (formula φ) (formula ψ)
  map_all (φ : SyntacticSemiformula L 1) : formula (∀⁰ φ) = internalSetAll (formula φ)
  map_exs (φ : SyntacticSemiformula L 1) : formula (∃⁰ φ) = internalSetExs (formula φ)
  map_shift (φ : SyntacticFormula L) : formula (Rewriting.shift φ) = internalSetSyntacticShift (formula φ)
  map_free (φ : SyntacticSemiformula L 1) : formula (Rewriting.free φ) = internalSetSyntacticFree (formula φ)
  map_subst (φ : SyntacticSemiformula L 1) (t : SyntacticTerm L) :
    formula (φ/[t]) = internalSetSyntacticSubst (term t) (formula φ)

namespace NativeSetProofInterpretation
variable {L : Language} (I : NativeSetProofInterpretation L V)

/-- Map each member of an external finite sequent independently.
Distinct source formulas may have identical images. -/
noncomputable def sequent (Γ : Finset (SyntacticFormula L)) : V := quoteInternalFiniteSet I.formula Γ

@[simp] theorem mem_sequent {Γ : Finset (SyntacticFormula L)} {p : V} :
    p ∈ I.sequent Γ ↔ ∃ φ ∈ Γ, p = I.formula φ := mem_quoteInternalFiniteSet

theorem map_mem {Γ : Finset (SyntacticFormula L)} {φ : SyntacticFormula L} (hφ : φ ∈ Γ) :
    I.formula φ ∈ I.sequent Γ := I.mem_sequent.mpr ⟨φ,hφ,rfl⟩

theorem isSequent (Γ : Finset (SyntacticFormula L)) : IsInternalSetSequent (I.sequent Γ) := by
  refine ⟨quoteInternalFiniteSet_isFinite _ _,?_⟩
  rintro p hp
  obtain ⟨φ,_,rfl⟩ := I.mem_sequent.mp hp
  exact I.open_formula φ

variable [L.DecidableEq]

@[simp] theorem sequent_insert (φ : SyntacticFormula L) (Γ : Finset (SyntacticFormula L)) :
    I.sequent (insert φ Γ) = insert (I.formula φ) (I.sequent Γ) := quoteInternalFiniteSet_insert _ _ _

theorem sequent_shift (Γ : Finset (SyntacticFormula L)) :
    I.sequent (Γ.image Rewriting.shift) = internalSetShiftSequent (I.sequent Γ) := by
  ext p
  simp only [mem_sequent,Finset.mem_image,mem_internalSetShiftSequent]
  constructor
  · rintro ⟨_,⟨φ,hφ,rfl⟩,rfl⟩
    exact ⟨I.formula φ,⟨φ,hφ,rfl⟩,I.map_shift φ⟩
  · rintro ⟨_,hp,rfl⟩
    obtain ⟨φ,hφ,rfl⟩ := hp
    exact ⟨Rewriting.shift φ,⟨φ,hφ,rfl⟩,(I.map_shift φ).symm⟩

/-- Replay an external proof as an actual native proof, using arbitrary
native proofs for the translated theory axioms. Induction is over the
given derivation, never over the depth of the inserted predicate. -/
theorem replay {S : Schema L} {T : V} {Γ : Finset (SyntacticFormula L)}
    (hS : ∀ φ ∈ S, InternalSetTaitProvable T ({I.formula φ} : V))
    (d : Derivation2 S Γ) : InternalSetTaitProvable T (I.sequent Γ) := by
  induction d with
  | closed Γ φ hφ hn =>
    exact internalSetTaitProvable_closed (I.isSequent _) (I.map_mem hφ) (I.map_neg φ ▸ I.map_mem hn)
  | @axm Γ φ hAx hφ =>
    exact (hS _ hAx).weaken (I.isSequent _) (fun x hx ↦ (mem_singleton_iff.mp hx) ▸ I.map_mem hφ)
  | @verum Γ ht =>
    exact internalSetTaitProvable_verum (I.isSequent _) (I.map_verum ▸ I.map_mem ht)
  | @and Γ φ ψ ha _ _ hφ hψ =>
    rw [sequent_insert] at hφ hψ
    exact hφ.and_rule hψ (I.isSequent _) (I.map_and φ ψ ▸ I.map_mem ha)
  | @or Γ φ ψ ho _ h =>
    simp only [sequent_insert] at h
    exact h.or_rule (I.isSequent _) (I.map_or φ ψ ▸ I.map_mem ho)
  | @all Γ φ ha _ h =>
    rw [sequent_insert,sequent_shift,I.map_free] at h
    exact h.all_rule (I.isSequent _) (I.map_all φ ▸ I.map_mem ha)
  | @exs Γ φ he t _ h =>
    rw [sequent_insert,I.map_subst] at h
    exact h.exs_rule (I.isSequent _) (I.map_exs φ ▸ I.map_mem he) (I.open_term t)
  | @wk Δ Γ _ hSub h =>
    apply h.weaken (I.isSequent _)
    intro x hx
    obtain ⟨φ,hφ,rfl⟩ := I.mem_sequent.mp hx
    exact I.map_mem (hSub hφ)
  | @shift Γ _ h =>
    rw [sequent_shift]
    exact h.shift
  | @cut Γ φ _ _ hp hn =>
    rw [sequent_insert] at hp hn
    rw [I.map_neg] at hn
    exact hp.cut hn (I.isSequent _) (I.open_formula φ)

theorem replay_singleton {S : Schema L} {T : V} {φ : SyntacticFormula L}
    (hS : ∀ ψ ∈ S, InternalSetTaitProvable T ({I.formula ψ} : V))
    (hφ : S ⊢!₂! φ) : InternalSetTaitProvable T ({I.formula φ} : V) := by
  have he : I.sequent {φ} = ({I.formula φ} : V) := by ext; simp
  exact he ▸ I.replay hS hφ.some

/-- Plug the interpretation into a proof given in the ordinary theory API.
In particular the source language can contain an auxiliary predicate; the
target proof uses only the native language of sets. -/
theorem replay_theorem {S : Theory L} {T : V} {σ : Sentence L}
    (hS : ∀ θ ∈ S, InternalSetTaitProvable T ({I.formula (θ : SyntacticFormula L)} : V))
    (hσ : S ⊢ σ) : InternalSetTaitProvable T ({I.formula (σ : SyntacticFormula L)} : V) := by
  apply I.replay_singleton (S := (S : Schema L)) _ (provable_iff_derivable2.mp (provable_def.mp hσ))
  rintro _ ⟨θ,hθ,rfl⟩
  exact hS θ hθ

end NativeSetProofInterpretation
end LO.FirstOrder.SetTheory
