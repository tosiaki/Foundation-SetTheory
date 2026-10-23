module

public import Foundation.FirstOrder.SetTheory.InternalSetHFNameConstructorRefinement
public import Foundation.FirstOrder.SetTheory.InternalSetHFEncoding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Definable native omega induction, not an external enumeration of
natural-number leaves, supplies the positive HF-to-code-name bridge. -/
theorem internalSetZFNameImp_hfName_codeName_of_nat {n c : V}
    (hn : n ∈ (ω : V)) (hc : internalSetHFDecode c = n) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetCodeName n) := by
  have hAll : ∀ n ∈ (ω : V), ∀ c, internalSetHFDecode c = n →
      InternalSetNameImp (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetCodeName n) := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ c, internalSetHFDecode c = n →
        InternalSetNameImp (internalSetZFAxioms : V)
          (internalSetHFName c) (internalSetCodeName n)) (by definability)
    · intro c hc
      change internalSetHFDecode c = ∅ at hc
      change InternalSetNameImp (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetCodeName (∅ : V))
      rw [internalSetCodeName_empty]
      exact internalSetZFNameImp_hfName_empty hc
    · intro i hi ih c hc
      obtain ⟨d,_hd,hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
        (mem_cumulativeHierarchy_omega_of_mem_omega hi)
      rw [internalSetCodeName_succ hi]
      exact internalSetZFNameImp_hfName_succName (internalSetCodeName_formula i)
        (by rw [hDecode]; exact hc) (ih d hDecode)
  exact hAll n hn c hc

/-- A guarded, actual native proof refinement for every certified native
code tree and every raw HF presentation of that tree. Only the native
definable proof relation is used in rank induction. Neither tree nor
presentation is decoded as an external finite syntax expression. -/
theorem internalSetZFNameImp_hfName_codeName {p c : V}
    (hp : IsInternalSetCodeTree p) (hc : internalSetHFDecode c = p) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetCodeName p) := by
  have hAll : ∀ c, internalSetHFDecode c = p →
      InternalSetNameImp (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetCodeName p) := by
    apply hp.induction
      (fun p ↦ ∀ c, internalSetHFDecode c = p →
        InternalSetNameImp (internalSetZFAxioms : V)
          (internalSetHFName c) (internalSetCodeName p)) (by definability)
    · intro n hn c hc
      exact internalSetZFNameImp_hfName_codeName_of_nat hn hc
    · intro x y hx hy ihx ihy c hc
      obtain ⟨d,_hd,hD⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
        hx.mem_cumulativeHierarchy_omega
      obtain ⟨e,_he,hE⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
        hy.mem_cumulativeHierarchy_omega
      rw [internalSetCodeName_kpair]
      exact internalSetZFNameImp_hfName_pairName (internalSetCodeName_formula x)
        (internalSetCodeName_formula y) (by rw [hD,hE]; exact hc)
        (ihx d hD) (ihy e hE)
  exact hAll c hc

theorem internalSetTaitNameImp_hfName_codeName {T p c : V}
    (hT : (internalSetZFAxioms : V) ⊆ T)
    (hp : IsInternalSetCodeTree p) (hc : internalSetHFDecode c = p) :
    InternalSetNameImp T (internalSetHFName c) (internalSetCodeName p) :=
  (internalSetZFNameImp_hfName_codeName hp hc).mono hT

/-- Truth of a fixed external membership-bounded unary predicate at a
certified native code tree yields an actual NamedApply proof using the
original CodeName, not an HF-name replacement or semantic surrogate. -/
theorem internalSetZFProvable_namedApply_membershipBounded {p : V}
    (hp : IsInternalSetCodeTree p) {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hEval : V ⊧/![p] φ) :
    InternalSetZFProvable (internalSetNamedApply φ p) := by
  obtain ⟨c,_hc,hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    hp.mem_cumulativeHierarchy_omega
  have hHF := internalSetZFProvable_hfNamedApply_membershipBounded hφ c
    (by simpa only [hDecode] using hEval)
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetHFNamedApply φ c) ∅) := by
    simpa only [insert_empty_eq] using hHF
  have hOut := internalSetTaitProvable_namedApply_of_hfNamedApply φ
    (internalSetZFNameImp_hfName_codeName hp hDecode) hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [insert_empty_eq] using hOut

/-- In particular, the input may be arbitrary native formula syntax,
including internally nonstandard syntax; only its existing grammar
certificate is used to obtain the CodeTree guard. -/
theorem IsInternalSetFormula.namedApply_of_membershipBounded {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hEval : V ⊧/![p] φ) :
    InternalSetZFProvable (internalSetNamedApply φ p) :=
  internalSetZFProvable_namedApply_membershipBounded hp.codeTree hφ hEval

end LO.FirstOrder.SetTheory
