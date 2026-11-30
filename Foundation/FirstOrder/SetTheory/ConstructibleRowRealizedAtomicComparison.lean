module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowRealizedAtoms
public import Foundation.FirstOrder.SetTheory.ConstructibleRowRealizedComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory.ConstructibleRowComparison
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Both atom cases of the internal grammar induction, with only the
globally realized environment as input. In particular no syntax names
for the relation, terms, or variable indices escape the base case. -/
theorem realized_atoms {G D a ca : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (negative : Bool) (n r t u : V) (_hn : n ∈ (ω : V)) (hr : r ∈ (2 : V))
    (ht : IsInternalSetTerm D n t) (hu : IsInternalSetTerm D n u) :
    ConstructibleRowComparison (realizedRowAdmissible D) G D a ca n
      ((if negative then internalSetNRel else internalSetRel) r t u) := by
  intro Γ b f ε v A p c hb hf hε hv hA hp hAdm hNA hc hNP hRank
  obtain ⟨hB,_,hF⟩ := (realizedRowAdmissible_input D Γ n b f ε v).mp hAdm
  rw [← hc] at hRank ⊢
  exact RankTaggedAtom.rowTruth_atom_relativized negative ha hca hε hA hv hp hNA hNP hRank hr hc
    (fun i hi ↦ (hF.2.2 i hi).1) ht hu hb hf hB.2.2.2.2 (fun i hi ↦ (hF.2.2 i hi).2)

end LO.FirstOrder.SetTheory.ConstructibleRowComparison
