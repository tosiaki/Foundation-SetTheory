module

public import Foundation.FirstOrder.SetTheory.ConstructibleTaggedSchemaTuples
public import Foundation.FirstOrder.SetTheory.ConstructibleRowDisquotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "z" => internalSetFvar (0 : V)

/-- Enter an eigenvariable context and retain any additional hypotheses,
without requiring the object-language free environment to be finite. -/
theorem RowFreeReadbacks.shift_weaken {D Γ f ε Δ : V} (h : RowFreeReadbacks D Γ f ε)
    (hΔ : IsInternalSetSequent Δ) (inc : internalSetShiftSequent Γ ⊆ Δ) :
    RowFreeReadbacks D Δ (sm f) (sf ε) := by
  refine ⟨internalSetFreeShiftTuple_mem_function h.1,h.2.1.termFreeShift,?_⟩
  intro i hi
  obtain ⟨hw,hh⟩ := h.2.2 i hi
  have ht := mem_internalSetTerms.mp (range_subset_of_mem_function h.1 _ (value_mem_range h.1 hi))
  have hs := hh.shift
  rw [internalSetShiftSequent_insert,RealizedAssignment.shift_entry i ht h.2.1] at hs
  rw [internalSetFreeShiftTuple_value h.1 hi]
  exact ⟨hw,hs.weaken (hΔ.insert (hs.sequent.2 _ (by simp))) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (inc _ hu)))⟩

namespace RankTaggedSchema

/-- Pointwise schema disquotation for a finite tuple selected from an
arbitrary list of open terms. The tuple witness is created and eliminated
locally and is not required to have a naming term. -/
theorem pointwise {m n : ℕ} {D Γ f a q c : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (m : V) q) (ε p : Fin n) (x : Fin m → Fin n)
    (b : Fin n → V) (hb : ∀ i, Term (b i)) (free : RowFreeReadbacks D Γ f (b ε))
    (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ (b p) c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple b) (schema ε p x))
      (internalSetSubst (ω : V) 0 (quoteNativeTuple (fun j ↦ b (x j))) f (internalSetRelativize G q)) := by
  let w (j : Fin m) := b (x j)
  have hw (j : Fin m) := hb (x j)
  let w' (j : Fin m) := sf (w j)
  have hw' (j : Fin m) : Term (w' j) := (hw j).termFreeShift
  have hz : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hΓ := name.sequent.subset (show Γ ⊆ insert (internalSetSyntacticSubst (b p) (internalSetHFName c)) Γ by intro u hu; simp [hu])
  have hW := quoteNativeTuple_mem_function w (fun i ↦ mem_internalSetTerms.mpr (hw i))
  have rel := hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula)
  apply eliminate_tuple ha ε p x b hb hΓ (rel.subst zero_mem_ω hW free.1)
  let g := nativeRuleInstance (quoteNativeTuple (z :> w')) (quoteNativeTuple.dfn m)
  let Δ := insert (internalSetNeg g) (internalSetShiftSequent Γ)
  have hgr : IsInternalSetOpenFormula g :=
    (isInternalSetFormula_quoteSetSemisentence (ω : V) (quoteNativeTuple.dfn m)).subst zero_mem_ω
      (quoteNativeTuple_mem_function (z :> w') (Fin.cases (mem_internalSetTerms.mpr hz) (fun j ↦ mem_internalSetTerms.mpr (hw' j))))
      internalSetFreeIdentityMap_mem_function
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hgr.neg
  have hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ) :=
    internalSetTaitProvable_closed (p := g) (hΔ.insert hgr) (by simp) (by simp [Δ])
  obtain ⟨bound,finite⟩ := InternalSetRealizedAssignment.of_tupleGraph w' hw' hz hg
  have inc : internalSetShiftSequent Γ ⊆ Δ := fun _ hu ↦ mem_insert.mpr (.inr hu)
  have hn := name.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) (hb p)] at hn
  have name' : RowHFNameIn Δ (sf (b p)) c := hn.weaken (hΔ.insert (hn.sequent.2 _ (by simp))) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (inc _ hu)))
  have H := hq.constructibleRowDisquotationAt ha hr bound finite (free.shift_weaken hΔ inc) (hb p).termFreeShift hc name'
  have shiftTuple : sm (quoteNativeTuple w) = quoteNativeTuple w' := by
    rw [quoteNativeTuple_eq_quoteInternalAssignment w (fun j ↦ mem_internalSetTerms.mpr (hw j)),
      quoteNativeTuple_eq_quoteInternalAssignment w' (fun j ↦ mem_internalSetTerms.mpr (hw' j))]
    exact internalSetFreeShiftTuple_quoteAssignment w hw
  dsimp only
  rw [internalSetSyntacticShift_subst_on rel hW free.1,shiftTuple]
  exact H

/-- The unary predicate used in the Separation replay. Both proofs use
the original free map and substitute exactly x for the sole bound term. -/
theorem unary {D Γ f a q c ε x p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (1 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hx : Term x) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple ![ε,x,p]) rankTaggedSchemaUnary)
      (internalSetSubst (ω : V) 0 (quoteNativeTuple ![x]) f (internalSetRelativize G q)) := by
  let b : Fin 3 → V := ![ε,x,p]
  have hb : ∀ i, Term (b i) := by simpa [b,Fin.forall_fin_succ] using And.intro free.2.1 (And.intro hx hp)
  have h := pointwise ha hr hq 0 2 (![1] : Fin 1 → Fin 3) b hb free hc name
  have hw : (fun j ↦ b ((![1] : Fin 1 → Fin 3) j)) = ![x] := Matrix.fun_eq_vec_one
  rwa [unary_shape,hw] at h

/-- The binary predicate used in the Replacement replay. Slot zero is
x and slot one is y in the native bound tuple. -/
theorem binary {D Γ f a q c ε x y p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (2 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hx : Term x) (hy : Term y) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple ![ε,x,y,p]) rankTaggedSchemaBinary)
      (internalSetSubst (ω : V) 0 (quoteNativeTuple ![x,y]) f (internalSetRelativize G q)) := by
  let b : Fin 4 → V := ![ε,x,y,p]
  have hb : ∀ i, Term (b i) := by simpa [b,Fin.forall_fin_succ] using And.intro free.2.1 ⟨hx,hy,hp⟩
  have h := pointwise ha hr hq 0 3 (![1,2] : Fin 2 → Fin 4) b hb free hc name
  have hw : (fun j ↦ b ((![1,2] : Fin 2 → Fin 4) j)) = ![x,y] := Matrix.fun_eq_vec_two
  rwa [binary_shape,hw] at h

end RankTaggedSchema
end LO.FirstOrder.SetTheory
