module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportRealized
public import Foundation.FirstOrder.SetTheory.ConstructibleRowRealizedComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedBinder
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula

/-- The concrete quantified constructor of the native grammar induction.
All three fresh variables (a child name and two witnesses) are internal
to this proof. The sole inductive premise is comparison for the child
itself at the increased arity, with exactly the same admissibility. -/
theorem realizedComparison_quantified {D a ca : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (existential : Bool) (n p : V) (_hn : n ∈ (ω : V)) (hp : IsInternalSetFormula D (succ n) p)
    (ih : ConstructibleRowComparison (realizedRowAdmissible D) G D a ca (succ n) p) :
    ConstructibleRowComparison (realizedRowAdmissible D) G D a ca n
      ((if existential then internalSetExs else internalSetAll) p) := by
  let k : Kind := if existential then .exs else .all
  have eq : (if existential then internalSetExs else internalSetAll) p = k.quant p := by cases existential <;> rfl
  rw [eq]
  intro Γ d f ε v A t cp _hd hf hε hv hA ht admissible hna hParent hnt hr
  obtain ⟨hB,hV,hF⟩ := (realizedRowAdmissible_input ..).mp admissible
  apply row_fresh_realized k ha hca hε hA hv ht hna hnt (hParent.symm ▸ hr) hp hParent hB hV hf hF.2.2
  intro Δ B F ε' v' A' t' c' hb' hv' hf' hε' hA' ht' read hna' hc hnt' hr'
  exact ih Δ B F ε' v' A' t' c' hb'.2.2.1 hf' hε' hb'.2.2.2.1 hA' ht'
    ((realizedRowAdmissible_input ..).mpr ⟨hb',hv',hf',hε',read⟩) hna' hc hnt' hr'

end LO.FirstOrder.SetTheory.RankTaggedBinder
