module

public import Foundation.FirstOrder.SetTheory.BoundedSetConstructions
public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A row in an arbitrary raw relation is recognized using a witness
bounded by that relation, rather than an unbounded ordered-pair call. -/
def boundedPairMemGraph (R x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (boundedKPairGraph #0 (Rew.bShift x) (Rew.bShift y))

theorem boundedPairMemGraph_membershipBounded (R x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPairMemGraph R x y) :=
  .bex R (boundedKPairGraph_membershipBounded _ _ _)

/-- A bounded graph check with explicit domain and value bounds. All
rows must be genuine pairs, every domain value has a row, and rows are
single-valued. The supplied bounds may be empty. -/
def boundedFunctionGraph (f A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall f
    (membershipBex (Rew.bShift A)
      (membershipBex (Rew.bShift (Rew.bShift B)) (boundedKPairGraph #2 #1 #0))) ⋏
  (membershipBall A
    (membershipBex (Rew.bShift B)
      (boundedPairMemGraph (Rew.bShift (Rew.bShift f)) #1 #0)) ⋏
  membershipBall A
    (membershipBall (Rew.bShift B)
      (membershipBall (Rew.bShift (Rew.bShift B))
        ((boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 #1 ⋏
          boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 #0) ➝
          Semiformula.rel Language.Eq.eq ![#1,#0]))))

theorem boundedFunctionGraph_membershipBounded (f A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedFunctionGraph f A B) :=
  .and (.ball f (.bex _ (.bex _ (boundedKPairGraph_membershipBounded _ _ _))))
    (.and (.ball A (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)))
      (.ball A (.ball _ (.ball _
        ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _)).imp
          (.rel Language.Eq.eq ![#1,#0]))))))

def boundedFunction : Semisentence ℒₛₑₜ 3 := boundedFunctionGraph #0 #1 #2

theorem boundedFunction_membershipBounded : IsMembershipBounded boundedFunction :=
  boundedFunctionGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedPairMemGraph_iff (e : Fin n → V) (ε : ξ → V)
    (R x y : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Evalm V e ε (boundedPairMemGraph R x y) ↔
      ⟨x.valm V e ε,y.valm V e ε⟩ₖ ∈ R.valm V e ε := by
  simp [boundedPairMemGraph, eval_boundedKPairGraph_iff]

theorem eval_boundedFunctionGraph_iff_rows (e : Fin n → V) (ε : ξ → V)
    (f A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Evalm V e ε (boundedFunctionGraph f A B) ↔
      (∀ p ∈ f.valm V e ε, ∃ x ∈ A.valm V e ε, ∃ y ∈ B.valm V e ε, p = ⟨x,y⟩ₖ) ∧
      (∀ x ∈ A.valm V e ε, ∃ y ∈ B.valm V e ε, ⟨x,y⟩ₖ ∈ f.valm V e ε) ∧
      (∀ x ∈ A.valm V e ε, ∀ y ∈ B.valm V e ε, ∀ z ∈ B.valm V e ε,
        ⟨x,y⟩ₖ ∈ f.valm V e ε → ⟨x,z⟩ₖ ∈ f.valm V e ε → y = z) := by
  simp [boundedFunctionGraph, eval_boundedKPairGraph_iff]

@[simp] theorem eval_boundedFunctionGraph_iff (e : Fin n → V) (ε : ξ → V)
    (f A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Evalm V e ε (boundedFunctionGraph f A B) ↔
      f.valm V e ε ∈ B.valm V e ε ^ A.valm V e ε := by
  rw [eval_boundedFunctionGraph_iff_rows]
  constructor
  · rintro ⟨hRows,hTotal,hUnique⟩
    have hProd : f.valm V e ε ⊆ A.valm V e ε ×ˢ B.valm V e ε := by
      intro p hp
      simpa only [mem_prod_iff] using hRows p hp
    apply mem_function.intro hProd
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hTotal x hx
    refine ⟨y,hxy,?_⟩
    intro z hxz
    have hz : z ∈ B.valm V e ε := by
      have hzProd := hProd _ hxz
      have hBoth : x ∈ A.valm V e ε ∧ z ∈ B.valm V e ε := by simpa using hzProd
      exact hBoth.2
    exact hUnique x hx z hz y hy hxz hxy
  · intro hf
    refine ⟨?_,exists_of_mem_function hf,?_⟩
    · intro p hp
      simpa only [mem_prod_iff] using subset_prod_of_mem_function hf p hp
    · intro x hx y _hy z _hz hxy hxz
      exact (exists_unique_of_mem_function hf x hx).unique hxy hxz

@[simp] theorem eval_boundedFunction_iff (e : Fin 3 → V) :
    V ⊧/e boundedFunction ↔ e 0 ∈ e 2 ^ e 1 := by
  simp [boundedFunction]

/-- The new bounded graph defines membership in a supplied function
space. It does not make the old unbounded IsFunction formula bounded. -/
instance boundedFunction.defined :
    ℒₛₑₜ-relation₃[V] (fun f A B ↦ f ∈ B ^ A) via boundedFunction :=
  ⟨eval_boundedFunction_iff⟩

end LO.FirstOrder.SetTheory
