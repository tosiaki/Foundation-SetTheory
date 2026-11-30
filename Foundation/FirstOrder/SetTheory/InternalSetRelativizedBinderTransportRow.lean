module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruthRelativized

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tuple_ext_values {D A b f : V} (hb : b ∈ A ^ D) (hf : f ∈ A ^ D)
    (h : ∀ i ∈ D, b ‘ i = f ‘ i) : b = f := by
  letI := IsFunction.of_mem hf
  apply function_ext hb hf
  intro i hi t _ hit
  exact (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hf).symm ▸ hi)).mp
    ((h i hi).symm.trans (value_eq_of_kpair_mem hb hit))

theorem internalSetOpenedFreeMap_eq_freeShiftTuple {D f : V}
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) : internalSetOpenedFreeMap f = internalSetFreeShiftTuple f := by
  apply tuple_ext_values (internalSetOpenedFreeMap_mem_function hf) (internalSetFreeShiftTuple_mem_function hf)
  intro x hx; rw [internalSetOpenedFreeMap_value hf hx,internalSetFreeShiftTuple_value hf hx]

/-- After opening both w and the assignment q, index zero of the object
assignment refers to w (now free name one), never to the newer q. -/
theorem internalSetFreeShiftTuple_openedBoundMap {n d : V} (hn : n ∈ (ω : V))
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetFreeShiftTuple (internalSetOpenedBoundMap d) =
      internalSetBoundCons n (internalSetTermFreeShift (internalSetFvar 0))
        (internalSetFreeShiftTuple (internalSetFreeShiftTuple d)) := by
  have hz : IsInternalSetTerm (ω : V) 0 (internalSetFvar 0) := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hs := internalSetOpenedBoundMap_mem_function hn hd
  have ht := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hd)
  apply tuple_ext_values (internalSetFreeShiftTuple_mem_function hs) (internalSetBoundCons_mem_function hn ht hz.termFreeShift)
  intro x hx
  rw [internalSetFreeShiftTuple_value hs hx]
  rcases internalAssignmentIndex_cases hn hx with rfl | ⟨j,hj,rfl⟩
  · rw [internalSetOpenedBoundMap_zero hn hd,internalSetBoundCons_zero hn ht hz.termFreeShift]
  · rw [internalSetOpenedBoundMap_succ hn hd hj,internalSetBoundCons_succ hn ht hz.termFreeShift hj,
      internalSetFreeShiftTuple_value (internalSetFreeShiftTuple_mem_function hd) hj,internalSetFreeShiftTuple_value hd hj]

namespace RankTaggedBinder
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "s" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "z" => internalSetFvar (0 : V)

def nodeTuple (ε A v t u : V) : Fin 7 → V := ![ε,A,v,t,t,t,u]

private def Kind.names (k : Kind) (cp cu : V) : Fin k.node.constructorArity → V :=
  match k with | .all => ![cp,cu] | .exs => ![cp,cu]

/-- With the child name available, the actual row call reduces in the
same context. Both target substitution maps are those of the intended
recursive call, not maps merely known to agree in object semantics. -/
theorem row_named (k : Kind) {Γ a ca ε A v t cp u cu D n p d f : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (ht : Term t) (hu : Term u)
    (hna : RowHFNameIn Γ A ca) (hnt : RowHFNameIn Γ t cp) (hnu : RowHFNameIn Γ u cu)
    (hr : rank (internalSetHFDecode cp) ∈ a) (hp : IsInternalSetFormula D (succ n) p)
    (hParent : internalSetHFDecode cp = k.quant p) (hChild : internalSetHFDecode cu = p)
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (ih : EqIn (innerContext Γ (nodeTuple ε A v t u)) (constructibleRowTruth a (s (s ε)) z (s (s u)))
      (internalSetSubst (ω : V) 0 (internalSetBoundCons n (s z) (sm (sm d))) (sm (sm f)) (internalSetRelativize G p))) :
    EqIn Γ (constructibleRowTruth a ε v t) (internalSetSubst (ω : V) 0 d f (internalSetRelativize G (k.quant p))) := by
  let b := nodeTuple ε A v t u
  have hb : ∀ i, Term (b i) := by
    simp only [b,nodeTuple,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
    exact ⟨hε,hA,hv,ht,ht,ht,hu⟩
  have cRank : rank (internalSetHFDecode (k.names cp cu k.node.rankTaggedParentField)) ∈ a := by cases k <;> exact hr
  have cShape : V ⊧/(fun i ↦ internalSetHFDecode (k.names cp cu i)) k.node.constructorMatrix := by
    cases k <;> simpa [Kind.node,SetSatisfactionNode.constructorMatrix,Kind.names,hChild,Kind.quant] using hParent
  have cNames (i) : RowHFNameIn Γ (b (k.node.rankTaggedCtorSlots i)) (k.names cp cu i) := by
    cases k <;> exact Fin.cases hnt (fun j ↦ Fin.cases hnu (fun l ↦ Fin.elim0 l) j) i
  have hrule := k.node.namedReduction ha hca b hb hna (k.names cp cu) cRank cShape cNames
  have hΓ := hna.sequent.subset (show Γ ⊆ insert (internalSetSyntacticSubst A (internalSetHFName ca)) Γ by intro x hx; simp [hx])
  apply hrule.trans (reduct_transport k (constructibleTruthRow_typed ha) b hb hΓ hp hd hf ?_)
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSyntacticShift_subst_on (hp.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula))
    (internalSetOpenedBoundMap_mem_function hn hd) (internalSetOpenedFreeMap_mem_function hf),
    internalSetFreeShiftTuple_openedBoundMap hn hd,internalSetOpenedFreeMap_eq_freeShiftTuple hf]
  exact ih

/-- One extra code-name eigenvariable is discharged outside the two actual
binders. Only an HF presentation of the child is needed, not an ambient
term naming it. The callback receives both naming proofs already shifted
into the context one step before the quantified body. -/
theorem row_fresh (k : Kind) {Γ a ca ε A v t cp cu D n p d f : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (ht : Term t)
    (hna : RowHFNameIn Γ A ca) (hnt : RowHFNameIn Γ t cp)
    (hr : rank (internalSetHFDecode cp) ∈ a) (hp : IsInternalSetFormula D (succ n) p)
    (hParent : internalSetHFDecode cp = k.quant p) (hChild : internalSetHFDecode cu = p)
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (ih : let E := rowHFGuard cu Γ
      let b := nodeTuple (s ε) (s A) (s v) (s t) z
      RowHFNameIn E (s A) ca → RowHFNameIn E z cu →
      EqIn (innerContext E b) (constructibleRowTruth a (s (s (s ε))) z (s (s z)))
        (internalSetSubst (ω : V) 0 (internalSetBoundCons n (s z) (sm (sm (sm d)))) (sm (sm (sm f))) (internalSetRelativize G p))) :
    EqIn Γ (constructibleRowTruth a ε v t) (internalSetSubst (ω : V) 0 d f (internalSetRelativize G (k.quant p))) := by
  have hΓ := hna.sequent.subset (show Γ ⊆ insert (internalSetSyntacticSubst A (internalSetHFName ca)) Γ by intro x hx; simp [hx])
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hP : IsInternalSetFormula D n (k.quant p) := by
    cases k with
    | all => exact isInternalSetFormula_all_iff.mpr ⟨hn,hp⟩
    | exs => exact isInternalSetFormula_exs_iff.mpr ⟨hn,hp⟩
  have hG := isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula
  apply InternalSetSignedEquivalenceIn.eliminateHFName cu (constructibleRowTruth_open ha hε hv ht)
    ((hP.relativize hG).subst zero_mem_ω hd hf) hΓ
  rw [constructibleRowTruth_shift ha hε hv ht,internalSetSyntacticShift_subst_on (hP.relativize hG) hd hf]
  have hna' := hna.shiftGuard hA cu
  have hnt' := hnt.shiftGuard ht cu
  have hnu' := rowHFGuard_name cu hΓ
  exact row_named k ha hca hε.termFreeShift hA.termFreeShift hv.termFreeShift ht.termFreeShift
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) hna' hnt' hnu' hr hp hParent hChild
    (internalSetFreeShiftTuple_mem_function hd) (internalSetFreeShiftTuple_mem_function hf) (ih hna' hnu')

end RankTaggedBinder
end LO.FirstOrder.SetTheory
