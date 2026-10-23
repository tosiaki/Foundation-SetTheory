module

public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Domain membership in an arbitrary raw relation. The opposite component
is bounded through a member of an actual pair row, not an external carrier. -/
def boundedDomainMemGraph (x R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #2 (Rew.bShift (Rew.bShift (Rew.bShift x))) #0)))

/-- Range membership in an arbitrary raw relation, with the same intrinsic
pair-component bounds as the domain checker. -/
def boundedRangeMemGraph (y R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #2 #0 (Rew.bShift (Rew.bShift (Rew.bShift y))))))

theorem boundedDomainMemGraph_membershipBounded (x R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDomainMemGraph x R) :=
  .bex R (.bex #0 (.bex #0 (boundedKPairGraph_membershipBounded _ _ _)))

theorem boundedRangeMemGraph_membershipBounded (y R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRangeMemGraph y R) :=
  .bex R (.bex #0 (.bex #0 (boundedKPairGraph_membershipBounded _ _ _)))

/-- Two bounded inclusions characterize the complete native domain.
All possible domain members lie in the second union of R. Junk rows
are filtered by the actual domain-membership checker. -/
def boundedDomainGraph (D R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall D (boundedDomainMemGraph #0 (Rew.bShift R)) ⋏
    membershipBall R (membershipBall #0 (membershipBall #0
      (boundedDomainMemGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift R))) ➝
        Semiformula.rel Language.Set.Rel.mem
          ![#0,Rew.bShift (Rew.bShift (Rew.bShift D))])))

/-- The complete native range is checked without functionhood or
well-formedness of the supplied raw relation. -/
def boundedRangeGraph (D R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall D (boundedRangeMemGraph #0 (Rew.bShift R)) ⋏
    membershipBall R (membershipBall #0 (membershipBall #0
      (boundedRangeMemGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift R))) ➝
        Semiformula.rel Language.Set.Rel.mem
          ![#0,Rew.bShift (Rew.bShift (Rew.bShift D))])))

/-- Every output row must be an actual pair from A×B, and every such pair
must occur. Empty factors require the output to be empty. -/
def boundedProdGraph (P A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall P
    (membershipBex (Rew.bShift A)
      (membershipBex (Rew.bShift (Rew.bShift B)) (boundedKPairGraph #2 #1 #0))) ⋏
    membershipBall A (membershipBall (Rew.bShift B)
      (boundedPairMemGraph (Rew.bShift (Rew.bShift P)) #1 #0))

theorem boundedDomainGraph_membershipBounded (D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDomainGraph D R) :=
  .and (.ball D (boundedDomainMemGraph_membershipBounded _ _))
    (.ball R (.ball #0 (.ball #0
      ((boundedDomainMemGraph_membershipBounded _ _).imp (.rel _ _)))))

theorem boundedRangeGraph_membershipBounded (D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRangeGraph D R) :=
  .and (.ball D (boundedRangeMemGraph_membershipBounded _ _))
    (.ball R (.ball #0 (.ball #0
      ((boundedRangeMemGraph_membershipBounded _ _).imp (.rel _ _)))))

theorem boundedProdGraph_membershipBounded (P A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedProdGraph P A B) :=
  .and (.ball P (.bex _ (.bex _ (boundedKPairGraph_membershipBounded _ _ _))))
    (.ball A (.ball _ (boundedPairMemGraph_membershipBounded _ _ _)))

def boundedDomain : Semisentence ℒₛₑₜ 2 := boundedDomainGraph #0 #1
def boundedRange : Semisentence ℒₛₑₜ 2 := boundedRangeGraph #0 #1
def boundedProd : Semisentence ℒₛₑₜ 3 := boundedProdGraph #0 #1 #2

theorem boundedDomain_membershipBounded : IsMembershipBounded boundedDomain :=
  boundedDomainGraph_membershipBounded _ _
theorem boundedRange_membershipBounded : IsMembershipBounded boundedRange :=
  boundedRangeGraph_membershipBounded _ _
theorem boundedProd_membershipBounded : IsMembershipBounded boundedProd :=
  boundedProdGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedDomainMemGraph_iff (x R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDomainMemGraph x R) ↔
      x.valm V e ε ∈ domain (R.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedDomainMemGraph x R) ↔
      ∃ p ∈ R.valm V e ε, ∃ v ∈ p, ∃ y ∈ v,
        p = ⟨x.valm V e ε,y⟩ₖ := by
    simp [boundedDomainMemGraph,eval_boundedKPairGraph_iff]
  rw [hEval,mem_domain_iff]
  constructor
  · rintro ⟨p,hp,_v,_hv,y,_hy,he⟩
    exact ⟨y,he ▸ hp⟩
  · rintro ⟨y,hxy⟩
    refine ⟨⟨x.valm V e ε,y⟩ₖ,hxy,doubleton (x.valm V e ε) y,?_,y,by simp,rfl⟩
    simp [kpair,← pair_eq_doubleton]

theorem eval_boundedRangeMemGraph_iff (y R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedRangeMemGraph y R) ↔
      y.valm V e ε ∈ range (R.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedRangeMemGraph y R) ↔
      ∃ p ∈ R.valm V e ε, ∃ v ∈ p, ∃ x ∈ v,
        p = ⟨x,y.valm V e ε⟩ₖ := by
    simp [boundedRangeMemGraph,eval_boundedKPairGraph_iff]
  rw [hEval,mem_range_iff]
  constructor
  · rintro ⟨p,hp,_v,_hv,x,_hx,he⟩
    exact ⟨x,he ▸ hp⟩
  · rintro ⟨x,hxy⟩
    refine ⟨⟨x,y.valm V e ε⟩ₖ,hxy,doubleton x (y.valm V e ε),?_,x,by simp,rfl⟩
    simp [kpair,← pair_eq_doubleton]

theorem eval_boundedDomainGraph_iff (D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDomainGraph D R) ↔
      D.valm V e ε = domain (R.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedDomainGraph D R) ↔
      (∀ x ∈ D.valm V e ε, x ∈ domain (R.valm V e ε)) ∧
      (∀ p ∈ R.valm V e ε, ∀ v ∈ p, ∀ x ∈ v,
        x ∈ domain (R.valm V e ε) → x ∈ D.valm V e ε) := by
    simp [boundedDomainGraph,eval_boundedDomainMemGraph_iff]
    exact fun _ ↦ Iff.rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · exact h₁ x
    · intro hx
      obtain ⟨y,hxy⟩ := mem_domain_iff.mp hx
      obtain ⟨v,hv,hxv⟩ := mem_sUnion_iff.mp (mem_sUnion_sUnion_of_kpair_mem_left hxy)
      obtain ⟨p,hp,hvp⟩ := mem_sUnion_iff.mp hv
      exact h₂ p hp v hvp x hxv hx
  · intro he
    rw [he]
    exact ⟨fun _ hx ↦ hx,fun _ _ _ _ _ _ hx ↦ hx⟩

theorem eval_boundedRangeGraph_iff (D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedRangeGraph D R) ↔
      D.valm V e ε = range (R.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedRangeGraph D R) ↔
      (∀ y ∈ D.valm V e ε, y ∈ range (R.valm V e ε)) ∧
      (∀ p ∈ R.valm V e ε, ∀ v ∈ p, ∀ y ∈ v,
        y ∈ range (R.valm V e ε) → y ∈ D.valm V e ε) := by
    simp [boundedRangeGraph,eval_boundedRangeMemGraph_iff]
    exact fun _ ↦ Iff.rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro y
    constructor
    · exact h₁ y
    · intro hy
      obtain ⟨x,hxy⟩ := mem_range_iff.mp hy
      obtain ⟨v,hv,hyv⟩ := mem_sUnion_iff.mp (mem_sUnion_sUnion_of_kpair_mem_right hxy)
      obtain ⟨p,hp,hvp⟩ := mem_sUnion_iff.mp hv
      exact h₂ p hp v hvp y hyv hy
  · intro he
    rw [he]
    exact ⟨fun _ hy ↦ hy,fun _ _ _ _ _ _ hy ↦ hy⟩

theorem eval_boundedProdGraph_iff (P A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedProdGraph P A B) ↔
      P.valm V e ε = A.valm V e ε ×ˢ B.valm V e ε := by
  have hEval : Semiformula.Evalm V e ε (boundedProdGraph P A B) ↔
      (∀ p ∈ P.valm V e ε, ∃ x ∈ A.valm V e ε, ∃ y ∈ B.valm V e ε, p = ⟨x,y⟩ₖ) ∧
      (∀ x ∈ A.valm V e ε, ∀ y ∈ B.valm V e ε, ⟨x,y⟩ₖ ∈ P.valm V e ε) := by
    simp [boundedProdGraph,eval_boundedKPairGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro p
    rw [mem_prod_iff]
    constructor
    · exact h₁ p
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact h₂ x hx y hy
  · intro he
    rw [he]
    exact ⟨fun p hp ↦ mem_prod_iff.mp hp,fun _ hx _ hy ↦ kpair_mem_iff.mpr ⟨hx,hy⟩⟩

theorem eval_boundedDomain_iff (e : Fin 2 → V) :
    V ⊧/e boundedDomain ↔ e 0 = domain (e 1) :=
  eval_boundedDomainGraph_iff #0 #1 e Empty.elim

theorem eval_boundedRange_iff (e : Fin 2 → V) :
    V ⊧/e boundedRange ↔ e 0 = range (e 1) :=
  eval_boundedRangeGraph_iff #0 #1 e Empty.elim

theorem eval_boundedProd_iff (e : Fin 3 → V) :
    V ⊧/e boundedProd ↔ e 0 = e 1 ×ˢ e 2 :=
  eval_boundedProdGraph_iff #0 #1 #2 e Empty.elim

instance boundedDomain.defined : ℒₛₑₜ-function₁[V] domain via boundedDomain :=
  ⟨eval_boundedDomain_iff⟩
instance boundedRange.defined : ℒₛₑₜ-function₁[V] range via boundedRange :=
  ⟨eval_boundedRange_iff⟩
instance boundedProd.defined : ℒₛₑₜ-function₂[V] prod via boundedProd :=
  ⟨eval_boundedProd_iff⟩

end LO.FirstOrder.SetTheory

