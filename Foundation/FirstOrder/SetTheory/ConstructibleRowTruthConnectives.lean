module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruth

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A positive naming derivation, in exactly the given native side sequent. -/
abbrev RowHFNameIn (Γ t c : V) :=
  InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst t (internalSetHFName c)) Γ)

namespace SetSatisfactionNode
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)

local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)

private theorem truthProj {n : ℕ} {a : V} (ha : a ∈ (ω : V)) (b : Fin n → V)
    (hb : ∀ i, Term (b i)) (i j k : Fin n) :
    (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple b)
      (rankTaggedTruth.subst ![#i,#j,#k]) = constructibleRowTruth a (b i) (b j) (b k) := by
  let idx : Fin 3 → Fin n := ![i,j,k]
  have h : (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ n)) = ![#i,#j,#k] := Matrix.fun_eq_vec_three
  have H := ruleInstance_rowTruth ha b hb i j k
  change (nativeSetPredicateExpansion _).ruleInstance _ (Rew.subst (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ n)) ▹ _) = _ at H
  rw [h] at H
  exact H

theorem namedReduction (k : SetSatisfactionNode) {Γ a ca : V} (ha : a ∈ (ω : V))
    (hca : internalSetHFDecode ca = a) (b : Fin 7 → V) (hb : ∀ i, Term (b i))
    (hA : RowHFNameIn Γ (b 1) ca) (c : Fin k.constructorArity → V)
    (hr : rank (internalSetHFDecode (c k.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, RowHFNameIn Γ (b (k.rankTaggedCtorSlots i)) (c i)) :
    EqIn Γ (constructibleRowTruth a (b 0) (b 2) (b 3))
      ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple b) k.rankTaggedReduct) := by
  have h := k.constructibleTruthRow_signed ha hca (quoteNativeTuple_mem_function b (fun i ↦ mem_internalSetTerms.mpr (hb i)))
    (show RowHFNameIn Γ ((quoteNativeTuple b) ‘ ((1 : Fin 7).val : V)) ca by rw [quoteNativeTuple_value]; exact hA)
    c hr he (by intro i; rw [quoteNativeTuple_value]; exact hNames i)
  have H : (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple b)
      rankTaggedSource = _ := truthProj ha b hb 0 2 3
  exact (congrArg (fun X ↦ EqIn Γ X _) H).mp h

/-- The native and clause with its actual coding equation. -/
theorem rowTruth_and_named {Γ a ca ε A v p cp t ct u cu : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p) (ht : Term t) (hu : Term u)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp) (hNT : RowHFNameIn Γ t ct) (hNU : RowHFNameIn Γ u cu)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = internalSetAnd (internalSetHFDecode ct) (internalSetHFDecode cu)) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetAnd (constructibleRowTruth a ε v t) (constructibleRowTruth a ε v u)) := by
  let b : Fin 7 → V := ![ε,A,v,p,p,t,u]
  have hb : ∀ i, Term (b i) := by simp only [b,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]; exact ⟨hε,hA,hv,hp,hp,ht,hu⟩
  let c : Fin 3 → V := ![cp,ct,cu]
  have h := namedReduction .and ha hca b hb hNA c hr
    (by simpa [constructorMatrix,c] using he) (by
      exact Fin.cases hNP (fun i ↦ Fin.cases hNT (fun j ↦ Fin.cases hNU (fun k ↦ Fin.elim0 k) j) i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) and.rankTaggedReduct =
      internalSetAnd (constructibleRowTruth a (b 0) (b 2) (b 5)) (constructibleRowTruth a (b 0) (b 2) (b 6)) := by
    rw [← truthProj ha b hb 0 2 5,← truthProj ha b hb 0 2 6]
    exact internalSetSubstAt_and zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

/-- The native or clause with its actual coding equation. -/
theorem rowTruth_or_named {Γ a ca ε A v p cp t ct u cu : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p) (ht : Term t) (hu : Term u)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp) (hNT : RowHFNameIn Γ t ct) (hNU : RowHFNameIn Γ u cu)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = internalSetOr (internalSetHFDecode ct) (internalSetHFDecode cu)) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetOr (constructibleRowTruth a ε v t) (constructibleRowTruth a ε v u)) := by
  let b : Fin 7 → V := ![ε,A,v,p,p,t,u]
  have hb : ∀ i, Term (b i) := by simp only [b,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]; exact ⟨hε,hA,hv,hp,hp,ht,hu⟩
  let c : Fin 3 → V := ![cp,ct,cu]
  have h := namedReduction .or ha hca b hb hNA c hr
    (by simpa [constructorMatrix,c] using he) (by
      exact Fin.cases hNP (fun i ↦ Fin.cases hNT (fun j ↦ Fin.cases hNU (fun k ↦ Fin.elim0 k) j) i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) or.rankTaggedReduct =
      internalSetOr (constructibleRowTruth a (b 0) (b 2) (b 5)) (constructibleRowTruth a (b 0) (b 2) (b 6)) := by
    rw [← truthProj ha b hb 0 2 5,← truthProj ha b hb 0 2 6]
    exact internalSetSubstAt_or zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

/-- The native verum clause with its actual coding equation. -/
theorem rowTruth_verum_named {Γ a ca ε A v p cp : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p) 
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp) 
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = internalSetVerum ) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetVerum) := by
  let b : Fin 7 → V := ![ε,A,v,p,p,p,p]
  have hb : ∀ i, Term (b i) := by simp only [b,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]; exact ⟨hε,hA,hv,hp,hp,hp,hp⟩
  let c : Fin 1 → V := ![cp]
  have h := namedReduction .verum ha hca b hb hNA c hr
    (by simpa [constructorMatrix,c] using he) (by
      exact Fin.cases hNP (fun i ↦ Fin.elim0 i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) verum.rankTaggedReduct = internalSetVerum := internalSetSubstAt_verum zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

/-- The native falsum clause with its actual coding equation. -/
theorem rowTruth_falsum_named {Γ a ca ε A v p cp : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p) 
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp) 
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = internalSetFalsum ) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetFalsum) := by
  let b : Fin 7 → V := ![ε,A,v,p,p,p,p]
  have hb : ∀ i, Term (b i) := by simp only [b,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]; exact ⟨hε,hA,hv,hp,hp,hp,hp⟩
  let c : Fin 1 → V := ![cp]
  have h := namedReduction .falsum ha hca b hb hNA c hr
    (by simpa [constructorMatrix,c] using he) (by
      exact Fin.cases hNP (fun i ↦ Fin.elim0 i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) falsum.rankTaggedReduct = internalSetFalsum := internalSetSubstAt_falsum zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
