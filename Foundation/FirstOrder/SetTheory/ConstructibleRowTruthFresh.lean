module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruthConnectives
public import Foundation.FirstOrder.SetTheory.InternalSetTaitGuardedQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "S" => internalSetSyntacticShift
local notation "s" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)

/-- A single set-theoretic function graph for the row test. In particular
it can be used in induction on formula codes of nonstandard finite depth. -/
instance constructibleRowTruth.definable : ℒₛₑₜ-function₄[V] constructibleRowTruth := by
  letI : ℒₛₑₜ-function₁[V] constructibleTruthRow := constructibleTruthRow.defined.to_definable
  let f : Fin 3 → (Fin 4 → V) → V := fun i w ↦ (![w 1,w 2,w 3] : Fin 3 → V) i
  have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) :=
    Fin.cases (.projection 1) (fun j ↦ Fin.cases (.projection 2)
      (fun k ↦ Fin.cases (.projection 3) (fun l ↦ Fin.elim0 l) k) j)
  exact Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const 0)
    (quoteInternalAssignment_function_definable _ f (.const (internalSetTerms (ω : V) 0)) hf)
    (.const ∅) (Language.DefinableFunction₁.comp (F := schematicPredicateStep rankTaggedTruth)
      (Language.DefinableFunction₁.comp (F := constructibleTruthRow) (.projection 0)))

noncomputable abbrev rowHFGuard (c Γ : V) : V := internalSetFreshGuard (internalSetHFName c) Γ

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem rowFreshTerm : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

theorem rowHFGuard_sequent {Γ : V} (c : V) (hΓ : IsInternalSetSequent Γ) : IsInternalSetSequent (rowHFGuard c Γ) :=
  hΓ.shift.insert (((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst rowFreshTerm).neg

theorem rowHFGuard_name {Γ : V} (c : V) (hΓ : IsInternalSetSequent Γ) : RowHFNameIn (rowHFGuard c Γ) z c :=
  internalSetTaitProvable_closed (p := internalSetSyntacticSubst z (internalSetHFName c))
    ((rowHFGuard_sequent c hΓ).insert (((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst rowFreshTerm))
    (by simp) (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))

theorem RowHFNameIn.shiftGuard {Γ t c : V} (h : RowHFNameIn Γ t c) (ht : Term t) (d : V) :
    RowHFNameIn (rowHFGuard d Γ) (s t) c := by
  have hΓ := h.sequent.subset (show Γ ⊆ insert (internalSetSyntacticSubst t (internalSetHFName c)) Γ by intro x hx; simp [hx])
  have hh := h.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) ht] at hh
  exact hh.weaken ((rowHFGuard_sequent d hΓ).insert (((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst ht.termFreeShift)) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))

/-- Use two temporary HF names. Neither has to be present in the caller's
context or have a closed naming term. The continuation receives actual
proofs for both names in their common context. -/
theorem InternalSetSignedEquivalenceIn.withTwoHFNames {Γ X Y : V} (c d : V)
    (hX : IsInternalSetOpenFormula X) (hY : IsInternalSetOpenFormula Y) (hΓ : IsInternalSetSequent Γ)
    (k : let Δ := rowHFGuard d (rowHFGuard c Γ)
      RowHFNameIn Δ (s z) c → RowHFNameIn Δ z d → EqIn Δ (S (S X)) (S (S Y))) :
    EqIn Γ X Y := by
  apply eliminateHFName c hX hY hΓ
  apply eliminateHFName d hX.syntacticShift hY.syntacticShift (rowHFGuard_sequent c hΓ)
  exact k ((rowHFGuard_name c hΓ).shiftGuard rowFreshTerm d) (rowHFGuard_name d (rowHFGuard_sequent c hΓ))

namespace SetSatisfactionNode

/-- The binary constructor induction step; the caller supplies only the two
child comparisons, in a context where the proof compiler supplies their names.
No child-name premise survives in the output. -/
theorem rowTruth_binary {Γ a ca ε A v p cp ct cu X Y : V} (disjunction : Bool)
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = (if disjunction then internalSetOr else internalSetAnd) (internalSetHFDecode ct) (internalSetHFDecode cu))
    (hX : IsInternalSetOpenFormula X) (hY : IsInternalSetOpenFormula Y)
    (ih : let Δ := rowHFGuard cu (rowHFGuard ct Γ)
      RowHFNameIn Δ (s (s A)) ca → RowHFNameIn Δ (s z) ct → RowHFNameIn Δ z cu →
      EqIn Δ (constructibleRowTruth a (s (s ε)) (s (s v)) (s z)) (S (S X)) ∧
      EqIn Δ (constructibleRowTruth a (s (s ε)) (s (s v)) z) (S (S Y))) :
    EqIn Γ (constructibleRowTruth a ε v p) ((if disjunction then internalSetOr else internalSetAnd) X Y) := by
  have hΓ := hNA.sequent.subset (show Γ ⊆ insert (internalSetSyntacticSubst A (internalSetHFName ca)) Γ by intro x hx; simp [hx])
  have hna := (hNA.shiftGuard hA ct).shiftGuard hA.termFreeShift cu
  have hnp := (hNP.shiftGuard hp ct).shiftGuard hp.termFreeShift cu
  have hGoal : IsInternalSetOpenFormula ((if disjunction then internalSetOr else internalSetAnd) X Y) := by
    cases disjunction
    · exact isInternalSetFormula_and_iff.mpr ⟨hX,hY⟩
    · exact isInternalSetFormula_or_iff.mpr ⟨hX,hY⟩
  apply InternalSetSignedEquivalenceIn.withTwoHFNames ct cu (constructibleRowTruth_open ha hε hv hp) hGoal hΓ
  · dsimp only
    intro hnt hnu
    obtain ⟨ihl,ihr⟩ := ih hna hnt hnu
    rw [constructibleRowTruth_shift ha hε hv hp,constructibleRowTruth_shift ha hε.termFreeShift hv.termFreeShift hp.termFreeShift]
    cases disjunction
    · have h := rowTruth_and_named ha hca hε.termFreeShift.termFreeShift hA.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift hp.termFreeShift.termFreeShift rowFreshTerm.termFreeShift rowFreshTerm hna hnp hnt hnu hr he
      change EqIn _ _ (S (S (internalSetAnd X Y)))
      have H (x y : V) : S (internalSetAnd x y) = internalSetAnd (S x) (S y) := internalSetSubstAt_and zero_mem_ω
      rw [H,H]
      exact h.trans (ihl.conj ihr)
    · have h := rowTruth_or_named ha hca hε.termFreeShift.termFreeShift hA.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift hp.termFreeShift.termFreeShift rowFreshTerm.termFreeShift rowFreshTerm hna hnp hnt hnu hr he
      change EqIn _ _ (S (S (internalSetOr X Y)))
      have H (x y : V) : S (internalSetOr x y) = internalSetOr (S x) (S y) := internalSetSubstAt_or zero_mem_ω
      rw [H,H]
      exact h.trans (ihl.disj ihr)
end SetSatisfactionNode
end LO.FirstOrder.SetTheory
