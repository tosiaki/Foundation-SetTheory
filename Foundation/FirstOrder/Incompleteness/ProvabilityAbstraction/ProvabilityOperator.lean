module

public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Basic

@[expose] public section
namespace LO.FirstOrder.ProvabilityAbstraction
open LO.Entailment

/-- A syntactic provability operator with D1. Unlike `Provability`, this
interface does not require sentence codes to be closed terms of the same
language. In particular its hypotheses can be stated for pure set theory.
The existence of a suitable operator is a separate substantive premise. -/
structure ProvabilityOperator {L : Language} (T₀ T : Theory L) where
  prov : Sentence L → Sentence L
  bew_def {σ : Sentence L} : T ⊢ σ → T₀ ⊢ prov σ

namespace ProvabilityOperator
variable {L : Language} {T₀ T : Theory L}

instance : CoeFun (ProvabilityOperator T₀ T) (fun _ ↦ Sentence L → Sentence L) :=
  ⟨ProvabilityOperator.prov⟩

def con (B : ProvabilityOperator T₀ T) : Sentence L := ∼B ⊥

theorem D1 (B : ProvabilityOperator T₀ T) {σ : Sentence L} (h : T ⊢ σ) : T₀ ⊢ B σ :=
  B.bew_def h

class HBL2 (B : ProvabilityOperator T₀ T) : Prop where
  D2 {σ τ : Sentence L} : T₀ ⊢ B (σ ➝ τ) ➝ B σ ➝ B τ

class HBL3 (B : ProvabilityOperator T₀ T) : Prop where
  D3 {σ : Sentence L} : T₀ ⊢ B σ ➝ B (B σ)

class HBL (B : ProvabilityOperator T₀ T) extends B.HBL2, B.HBL3

export HBL2 (D2)
export HBL3 (D3)

/-- The single fixed point needed for the second incompleteness argument.
No general quotation or diagonalization machinery is presumed. -/
def IsGodelFixedPoint (B : ProvabilityOperator T₀ T) (G : Sentence L) : Prop :=
  T₀ ⊢ G ⭤ ∼B G

def HasGodelFixedPoint (B : ProvabilityOperator T₀ T) : Prop := ∃ G, B.IsGodelFixedPoint G

variable (B : ProvabilityOperator T₀ T)

theorem mono [B.HBL2] {σ τ : Sentence L} (h : T ⊢ σ ➝ τ) : T₀ ⊢ B σ ➝ B τ :=
  D2 ⨀ B.D1 h

theorem mono' [B.HBL2] [T₀ ⪯ T] {σ τ : Sentence L}
    (h : T₀ ⊢ σ ➝ τ) : T₀ ⊢ B σ ➝ B τ := B.mono (WeakerThan.pbl h)

variable [L.DecidableEq] [T₀ ⪯ T]

theorem unprovable_godel [Consistent T] {G : Sentence L} (hG : B.IsGodelFixedPoint G) :
    T ⊬ G := by
  intro h
  have h₁ : T ⊢ B G := WeakerThan.pbl (B.D1 h)
  have h₂ : T ⊢ G ⭤ ∼B G := WeakerThan.pbl hG
  have hBot : T ⊢ ⊥ := by cl_prover [h₁, h₂, h]
  have : ¬ Consistent T := not_consistent_iff_inconsistent.mpr
    (inconsistent_iff_provable_bot.mpr hBot)
  contradiction

omit [T₀ ⪯ T] in
theorem formalized_consistent_of_unprovable [B.HBL2] {σ : Sentence L} :
    T₀ ⊢ ∼B σ ➝ B.con := contra! (mdp! D2 (B.D1 efq!))

theorem formalized_unprovable_godel [B.HBL] {G : Sentence L}
    (hG : B.IsGodelFixedPoint G) : T₀ ⊢ B.con ➝ ∼B G := by
  change T₀ ⊢ G ⭤ ∼B G at hG
  change T₀ ⊢ ∼B ⊥ ➝ ∼B G
  have h₁ : T₀ ⊢ B G ➝ B (B G) := D3
  have h₂ : T₀ ⊢ B G ➝ B (B G ➝ ⊥) := B.mono' (by cl_prover [hG])
  have h₃ : T₀ ⊢ B (B G ➝ ⊥) ➝ B (B G) ➝ B ⊥ := D2
  cl_prover [h₁, h₂, h₃]

theorem godel_iff_con [B.HBL] {G : Sentence L} (hG : B.IsGodelFixedPoint G) :
    T₀ ⊢ G ⭤ B.con := by
  change T₀ ⊢ G ⭤ ∼B G at hG
  have h₁ : T₀ ⊢ ∼B G ➝ B.con := B.formalized_consistent_of_unprovable
  have h₂ : T₀ ⊢ B.con ➝ ∼B G := B.formalized_unprovable_godel hG
  cl_prover [h₁, h₂, hG]

/-- Second incompleteness for a supplied provability operator and a
supplied fixed point. No arithmetic-language assumption occurs. -/
theorem con_unprovable_of_fixedPoint [B.HBL] [Consistent T] {G : Sentence L}
    (hG : B.IsGodelFixedPoint G) : T ⊬ B.con := by
  intro h
  have hEq : T ⊢ G ⭤ B.con := WeakerThan.pbl (B.godel_iff_con hG)
  have hG' : T ⊢ G := by cl_prover [h, hEq]
  exact B.unprovable_godel hG hG'

theorem con_unprovable [B.HBL] [Consistent T] (hFix : B.HasGodelFixedPoint) :
    T ⊬ B.con := by
  obtain ⟨G, hG⟩ := hFix
  exact B.con_unprovable_of_fixedPoint hG

/-- If the stronger consistent theory proves theta, no weaker theory can
prove theta implies the stronger theory's operator-consistency sentence.
Taking theta to be Con(T) gives the relative consistency obstruction,
once its provability and all operator hypotheses have actually been supplied. -/
theorem relative_consistency_obstruction [B.HBL] [Consistent T]
    {R : Theory L} [R ⪯ T] (hFix : B.HasGodelFixedPoint)
    {θ : Sentence L} (hθ : T ⊢ θ) : R ⊬ θ ➝ B.con := by
  intro h
  exact B.con_unprovable hFix ((WeakerThan.pbl h) ⨀ hθ)

end ProvabilityOperator

namespace Provability
variable {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L}

/-- The old quoted-formula interface supplies an operator. Closed-term
quotation is required only for this adapter, not for the new core. -/
def toOperator (B : Provability T₀ T) : ProvabilityOperator T₀ T where
  prov := fun σ ↦ B σ
  bew_def := B.bew_def

instance toOperator_HBL2 (B : Provability T₀ T) [B.HBL2] : B.toOperator.HBL2 where
  D2 := Provability.D2

instance toOperator_HBL3 (B : Provability T₀ T) [B.HBL3] : B.toOperator.HBL3 where
  D3 := Provability.D3

instance toOperator_HBL (B : Provability T₀ T) [B.HBL] : B.toOperator.HBL where

theorem toOperator_hasGodelFixedPoint (B : Provability T₀ T) [Diagonalization T₀] :
    B.toOperator.HasGodelFixedPoint := ⟨gödel B, gödel_spec⟩

@[simp] theorem toOperator_con (B : Provability T₀ T) : B.toOperator.con = B.con := rfl

end Provability
end LO.FirstOrder.ProvabilityAbstraction
