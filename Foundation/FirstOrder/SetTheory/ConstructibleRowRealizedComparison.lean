module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowComparisonInduction
public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignmentPrepend

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable abbrev rowFiniteGraphAt (v : V) : V := nativeRuleInstance (quoteNativeTuple ![v]) RealizedAssignment.finiteAssignment

instance rowFiniteGraphAt.definable : ℒₛₑₜ-function₁[V] rowFiniteGraphAt := by
  exact Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const 0)
    (quoteNativeTuple_function_definable (fun i (w : Fin 1 → V) ↦ (![w 0] : Fin 1 → V) i)
      (fun i ↦ Fin.cases (.projection 0) (fun j ↦ Fin.elim0 j) i))
    (.const internalSetFreeIdentityMap) (.const (quoteSetSemisentence RealizedAssignment.finiteAssignment))

/-- Unlike a bound tuple, this free environment may have domain all of ω. -/
def RowFreeReadbacks (D Γ f ε : V) : Prop :=
  f ∈ internalSetTerms (ω : V) 0 ^ D ∧ IsInternalSetTerm (ω : V) 0 ε ∧
  ∀ i ∈ D, i ∈ (ω : V) ∧ InternalSetTaitProvable (internalSetZFAxioms : V)
    (insert (RealizedAssignment.entry i (f ‘ i) ε) Γ)

instance RowFreeReadbacks.definable : ℒₛₑₜ-relation₄[V] RowFreeReadbacks := by
  unfold RowFreeReadbacks
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (P := IsInternalSetTerm) (.const (ω : V)) (.const 0) (.projection 3)
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  apply Language.Definable.and
  · definability
  exact Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
    (Language.DefinableFunction₂.comp (F := insert)
      (Language.DefinableFunction₃.comp (F := RealizedAssignment.entry) (.projection 0)
        (Language.DefinableFunction₂.comp (F := value) (.projection 3) (.projection 0)) (.projection 4)) (.projection 2))

def realizedRowAdmissible (D u : V) : Prop :=
  let t := kpair.π₂ u
  let t' := kpair.π₂ t
  let t'' := kpair.π₂ t'
  let t''' := kpair.π₂ t''
  InternalSetRealizedAssignment (kpair.π₁ u) (kpair.π₁ t) (kpair.π₁ t') (kpair.π₂ t''') ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt (kpair.π₂ t''')) (kpair.π₁ u)) ∧
    RowFreeReadbacks D (kpair.π₁ u) (kpair.π₁ t'') (kpair.π₁ t''')

theorem realizedRowAdmissible_definable (D : V) : ℒₛₑₜ-predicate[V] (realizedRowAdmissible D) := by
  unfold realizedRowAdmissible
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  · definability

theorem realizedRowAdmissible_input (D Γ n b f ε v : V) :
    realizedRowAdmissible D (rowComparisonInput Γ n b f ε v) ↔ InternalSetRealizedAssignment Γ n b v ∧
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt v) Γ) ∧ RowFreeReadbacks D Γ f ε := by
  simp only [realizedRowAdmissible,rowComparisonInput,kpair.π₁_kpair,kpair.π₂_kpair]

private theorem derivation_weaken_one {T Γ Δ p : V} (h : InternalSetTaitProvable T (insert p Γ))
    (hΔ : IsInternalSetSequent Δ) (sub : Γ ⊆ Δ) : InternalSetTaitProvable T (insert p Δ) :=
  h.weaken (hΔ.insert (h.sequent.2 _ (by simp))) (by intro x hx; rcases mem_insert.mp hx with rfl | hx; simp; exact mem_insert.mpr (.inr (sub x hx)))

theorem rowFiniteGraphAt_shift {v : V} (hv : IsInternalSetTerm (ω : V) 0 v) :
    internalSetSyntacticShift (rowFiniteGraphAt v) = rowFiniteGraphAt (internalSetTermFreeShift v) := by
  have H : ∀ i, IsInternalSetTerm (ω : V) 0 ((![v] : Fin 1 → V) i) := by simpa using hv
  have H' : ∀ i, IsInternalSetTerm (ω : V) 0 ((![internalSetTermFreeShift v] : Fin 1 → V) i) := by simpa using hv.termFreeShift
  rw [rowFiniteGraphAt,RealizedAssignment.native_rule_at_eq _ H,RealizedAssignment.shift_at _ H,
    rowFiniteGraphAt,RealizedAssignment.native_rule_at_eq _ H']
  exact congrArg (fun b ↦ nativeRuleAt b RealizedAssignment.finiteAssignment) Matrix.fun_eq_vec_one

theorem realizedRowAdmissible_fresh (D : V) : RowComparisonAdmitsFresh (realizedRowAdmissible D) := by
  intro Γ n b f ε v c h
  obtain ⟨hB,hV,hF⟩ := (realizedRowAdmissible_input ..).mp h
  have hΔ := rowHFGuard_sequent c hB.1
  have hi : internalSetShiftSequent Γ ⊆ rowHFGuard c Γ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  refine (realizedRowAdmissible_input ..).mpr ⟨hB.shift.weaken hΔ hi,?_,internalSetFreeShiftTuple_mem_function hF.1,hF.2.1.termFreeShift,?_⟩
  · have H := hV.shift
    rw [internalSetShiftSequent_insert,rowFiniteGraphAt_shift hB.2.2.2.1] at H
    exact derivation_weaken_one H hΔ hi
  · intro i hit
    obtain ⟨hw,H⟩ := hF.2.2 i hit
    refine ⟨hw,?_⟩
    have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hF.1 _ (value_mem_range hF.1 hit))
    have S := H.shift
    rw [internalSetShiftSequent_insert,RealizedAssignment.shift_entry i ht hF.2.1] at S
    rw [internalSetFreeShiftTuple_value hF.1 hit]
    exact derivation_weaken_one S hΔ hi

end LO.FirstOrder.SetTheory
