module

public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleGraphs
public import Foundation.FirstOrder.SetTheory.SetCodeNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A uniform parameter-free formula for the graph of the native tuple
constructor of any external arity k. The output is the first variable. -/
def quoteNativeTuple.dfn (k : ℕ) : Semisentence ℒₛₑₜ (k+1) :=
  ∀⁰ ((“#0 ∈ #1” : Semisentence ℒₛₑₜ (k+2)) ⭤
    Matrix.disj (fun i : Fin k ↦ ∃⁰ (((SetCodeExpr.nat i.val).name.subst ![#0]) ⋏
      kpair.dfn.subst ![#1,#0,Semiterm.bvar i.succ.succ.succ])))

instance quoteNativeTuple.defined {M : Type*} [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭] (k : ℕ) :
    Defined (fun e : Fin (k+1) → M ↦ e 0 = quoteNativeTuple (e ·.succ)) (quoteNativeTuple.dfn k) := by
  refine ⟨fun e ↦ ?_⟩
  rw [mem_ext_iff]
  simp [quoteNativeTuple.dfn,Matrix.disj_hom_prop,mem_quoteNativeTuple]

end LO.FirstOrder.SetTheory
