module

public import Foundation.FirstOrder.SetTheory.InternalSetConcreteProvabilityCompatibility
public import Foundation.FirstOrder.SetTheory.InternalSetHFExistentialWitnesses
public import Foundation.FirstOrder.SetTheory.InternalSetNamedPredicateTransport
public import Foundation.FirstOrder.SetTheory.InternalSetHFCodeNameRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace InternalSetConcreteTheory

/-- All four concrete native theories contain the actual native ZF axiom
set, without assuming their extra axioms in the ambient model. -/
theorem zfAxioms_subset_axioms (s : InternalSetConcreteTheory) :
    (internalSetZFAxioms : V) ⊆ s.axioms := by
  cases s with
  | zf => exact subset_refl _
  | zfc => exact internalSetZFAxioms_subset_internalSetZFCAxioms
  | zfi => exact internalSetZFAxioms_subset_internalSetZFIAxioms
  | zfci => exact subset_trans (internalSetZFAxioms_subset_internalSetZFCAxioms (V := V)) (internalSetZFCAxioms_subset_internalSetZFCIAxioms (V := V))

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_reverse_three (φ : Semisentence ℒₛₑₜ 3) (p d W : V) :
    V ⊧/![W,d,p] (φ.subst ![#2,#1,#0]) ↔ V ⊧/![p,d,W] φ := by
  have hValues : (fun i : Fin 3 ↦
      ((![#2,#1,#0] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) i).valm V ![W,d,p] Empty.elim) =
      ![p,d,W] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
  simp only [Semiformula.eval_substs,hValues]

private theorem certificate_consequences (s : InternalSetConcreteTheory)
    {C cd cW p d W : V}
    (hP : internalSetHFDecode (C ‘ (0 : V)) = p)
    (hD : internalSetHFDecode cd = d)
    (hW : internalSetHFDecode cW = W)
    (hAccept : V ⊧/![p,d,W] s.sentenceProvabilityWitness) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (1 : V)
      (internalSetHFNameAssignment (1 : V) C)
      (SetSyntaxQuotation.quoteSetSemisentence s.sentenceProvabilityCertificateGraph) := by
  let φ : Semisentence ℒₛₑₜ 3 := s.sentenceProvabilityWitness.subst ![#2,#1,#0]
  let D : V := internalSetRawAssignmentPrepend (1 : V) cd C
  let E : V := internalSetRawAssignmentPrepend (2 : V) cW D
  have hφ : IsMembershipBounded φ := s.sentenceProvabilityWitness_membershipBounded.subst _
  have hOld : (fun i : Fin 1 ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) = ![p] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [Fin.val_zero,cast_zero_def,Matrix.cons_val_zero] using hP
  have hEval : V ⊧/(fun i : Fin 3 ↦ internalSetHFDecode (E ‘ ((i : ℕ) : V))) φ := by
    change V ⊧/(fun i : Fin 3 ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend ((2 : ℕ) : V) cW D) ‘ ((i : ℕ) : V))) φ
    rw [internalSetHFDecode_rawPrepend_values (n := 2) D cW]
    change V ⊧/(internalSetHFDecode cW :>
      fun i : Fin 2 ↦ internalSetHFDecode
        ((internalSetRawAssignmentPrepend ((1 : ℕ) : V) cd C) ‘ ((i : ℕ) : V))) φ
    rw [internalSetHFDecode_rawPrepend_values (n := 1) C cd,hOld,hD,hW]
    exact (eval_reverse_three s.sentenceProvabilityWitness p d W).mpr hAccept
  have hInner := internalSetZFNamedConsequences_exs_hf_of_membershipBounded
    (n := 2) hφ D cW hEval
  have hp : IsInternalSetFormula (∅ : V) (succ (1 : V))
      (SetSyntaxQuotation.quoteSetSemisentence (Semiformula.exs φ)) :=
    isInternalSetFormula_quoteSetSemisentence (∅ : V) (Semiformula.exs φ)
  have hOuter := internalSetZFNamedConsequences_exs_hf (d := cd) hp hInner
  exact hOuter

/-- An actual concrete native proof supplies HF checking witnesses.
The bounded matrix is compiled, its two unrestricted existential
witnesses are introduced by actual HF-name existence proofs, and the
result is transported to the original code name of the proved formula.
The native proof and its formula need not be externally standard. -/
theorem internalSetZFProvable_certificate_of_provable (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    InternalSetZFProvable (internalSetNamedApply s.sentenceProvabilityCertificateGraph p) := by
  have hp : IsInternalSetOpenFormula p := isInternalSetSequent_singleton_iff.mp h.sequent
  have hTree : IsInternalSetCodeTree p := hp.codeTree
  obtain ⟨cp,_hcp,hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    hTree.mem_cumulativeHierarchy_omega
  obtain ⟨d,hd,W,hW,hAccept⟩ := s.exists_hf_sentenceProvabilityWitness h
  obtain ⟨cd,_hcd,hD⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hd
  obtain ⟨cW,_hcW,hCW⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hW
  let C : V := quoteInternalAssignment ({cp} : V) ![cp]
  have hC : C ‘ (0 : V) = cp := by
    simpa only [C,Fin.val_zero,cast_zero_def,Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![cp] (by simp : ∀ i : Fin 1, (![cp] i) ∈ ({cp} : V)) (0 : Fin 1)
  have hNamed := certificate_consequences s
    (C := C) (cd := cd) (cW := cW) (p := p) (d := d) (W := W)
    (by rw [hC]; exact hDecode) hD hCW hAccept
  have hHF := internalSetZFProvable_hfNamedApply_of_namedConsequences hNamed
  rw [hC] at hHF
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetHFNamedApply s.sentenceProvabilityCertificateGraph cp) ∅) := by
    simpa only [insert_empty_eq] using hHF
  have hOut := internalSetTaitProvable_namedApply_of_hfNamedApply s.sentenceProvabilityCertificateGraph
    (internalSetZFNameImp_hfName_codeName hTree hDecode) hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [insert_empty_eq] using hOut

/-- Positive introspection into the original literal concrete predicate.
Only a fixed external compatibility proof is quoted, never an arbitrary
native derivation; the ambient base ZF is already sufficient. -/
theorem internalSetZFProvable_positiveIntrospection (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    InternalSetZFProvable (internalSetNamedApply s.originalProvabilityPredicate p) :=
  internalSetZFProvable_namedApply_of_imp s.internalSetZFProvable_sentenceProvabilityCompatibility p
    (s.internalSetZFProvable_certificate_of_provable h)

/-- The stronger base-ZF proof is also an actual proof in the native
target theory. This uses only inclusion of axiom codes. -/
theorem internalSetTaitProvable_positiveIntrospection (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    InternalSetTaitProvable (s.axioms : V)
      ({internalSetNamedApply s.originalProvabilityPredicate p} : V) :=
  (s.internalSetZFProvable_positiveIntrospection h).mono s.zfAxioms_subset_axioms

end InternalSetConcreteTheory

theorem InternalSetZFProvable.positiveIntrospection {p : V} (h : InternalSetZFProvable p) :
    InternalSetZFProvable (internalSetNamedApply InternalSetZFProvable.dfn p) :=
  InternalSetConcreteTheory.zf.internalSetTaitProvable_positiveIntrospection h

theorem InternalSetZFCProvable.positiveIntrospection {p : V} (h : InternalSetZFCProvable p) :
    InternalSetZFCProvable (internalSetNamedApply InternalSetZFCProvable.dfn p) :=
  InternalSetConcreteTheory.zfc.internalSetTaitProvable_positiveIntrospection h

theorem InternalSetZFIProvable.positiveIntrospection {p : V} (h : InternalSetZFIProvable p) :
    InternalSetZFIProvable (internalSetNamedApply InternalSetZFIProvable.dfn p) :=
  InternalSetConcreteTheory.zfi.internalSetTaitProvable_positiveIntrospection h

theorem InternalSetZFCIProvable.positiveIntrospection {p : V} (h : InternalSetZFCIProvable p) :
    InternalSetZFCIProvable (internalSetNamedApply InternalSetZFCIProvable.dfn p) :=
  InternalSetConcreteTheory.zfci.internalSetTaitProvable_positiveIntrospection h

end LO.FirstOrder.SetTheory
