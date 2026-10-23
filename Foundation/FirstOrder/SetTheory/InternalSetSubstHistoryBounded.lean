module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstStepBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstReadClosureBounded
public import Foundation.FirstOrder.SetTheory.IndexedFunctionGraphBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSparse

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal bounded verification of all rows of a sparse history.
Arguments h,s,A,B,C. C bounds actual row sets and inner domains, while B
bounds results. Its HF certification is supplied separately. -/
def boundedInternalSetSubstHistory : Semisentence ℒₛₑₜ 5 :=
  IsTransitive.dfn.subst ![#4] ⋏
    isSubsetOf.subst ![#2,#4] ⋏ isSubsetOf.subst ![#3,#4] ⋏
    Semiformula.rel Language.Set.Rel.mem ![#1,#4] ⋏
    boundedIndexedFunctionGraph #0 #2 #3 #4 ⋏
    membershipBall #2 (membershipBall #5 (membershipBall #6
      ((boundedPairMemGraph #3 #2 #1 ⋏ boundedDomainGraph #0 #1) ➝
        membershipBall #0
          (boundedNaturalGraph #0 ⋏
            boundedInternalSetSubstReadClosed.subst ![#4,#3,#0,#8] ⋏
            membershipBall #7
              (boundedPairMemGraph #3 #1 #0 ➝
                boundedInternalSetSubstStepWitness.subst ![#0,#6,#4,#5,#1,#9])))))

theorem boundedInternalSetSubstHistory_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstHistory :=
  .and (isTransitive_membershipBounded.subst _)
    (.and (isSubsetOf_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (.rel _ _)
          (.and (boundedIndexedFunctionGraph_membershipBounded _ _ _ _)
            (.ball #2 (.ball #5 (.ball #6
              ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
                (boundedDomainGraph_membershipBounded _ _)).imp
                (.ball #0 (.and (boundedNaturalGraph_membershipBounded _)
                  (.and (boundedInternalSetSubstReadClosed_membershipBounded.subst _)
                    (.ball #7 ((boundedPairMemGraph_membershipBounded _ _ _).imp
                      (boundedInternalSetSubstStepWitness_membershipBounded.subst _))))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetSubstHistory_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstHistory ↔
      IsTransitive (e 4) ∧ e 2 ⊆ e 4 ∧ e 3 ⊆ e 4 ∧ e 1 ∈ e 4 ∧
        (V ⊧/![e 0,e 2,e 3,e 4] boundedIndexedFunction) ∧
        ∀ p ∈ e 2, ∀ r ∈ e 4, ∀ D ∈ e 4, ⟨p,r⟩ₖ ∈ e 0 → D = domain r →
          ∀ k ∈ D, k ∈ (ω : V) ∧
            (V ⊧/![e 0,p,k,e 4] boundedInternalSetSubstReadClosed) ∧
            ∀ y ∈ e 3, ⟨k,y⟩ₖ ∈ r →
              V ⊧/![y,e 1,p,e 0,k,e 4] boundedInternalSetSubstStepWitness := by
  have hTrans : V ⊧/![e 4] IsTransitive.dfn ↔ IsTransitive (e 4) := by simp
  have hA : V ⊧/![e 2,e 4] isSubsetOf ↔ e 2 ⊆ e 4 := by simp
  have hB : V ⊧/![e 3,e 4] isSubsetOf ↔ e 3 ⊆ e 4 := by simp
  simp [boundedInternalSetSubstHistory,eval_boundedIndexedFunctionGraph_iff,
    eval_boundedIndexedFunction_iff,eval_boundedNaturalGraph_iff,
    eval_boundedDomainGraph_iff,hTrans,hA,hB,subset_def,Matrix.constant_eq_singleton,-Defined.eval_iff]
  repeat' intro
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

/-- The literal history matrix has the exact sparse semantics on certified
HF support. Neither the seed nor the complete history is assumed HF here;
the matrix's seed membership itself supplies its HF bound. -/
theorem boundedInternalSetSubstHistory_sound {h s A B C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hAccept : V ⊧/![h,s,A,B,C] boundedInternalSetSubstHistory) :
    IsInternalSetSubstSparseGraph s h := by
  obtain ⟨hTrans,hAC,_hBC,_hsC,hIndexed,hRows⟩ :=
    (eval_boundedInternalSetSubstHistory_iff _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  have hNodeHF : ∀ p ∈ A, p ∈ cumulativeHierarchy (ω : V) :=
    fun p hp ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hC p (hAC p hp)
  have hAt (p : V) (hp : p ∈ A) (k : V) (hk : k ∈ domain (h ‘ p)) :
      k ∈ (ω : V) ∧
        (∀ q l, internalSetSubstRead q l p k →
          q ∈ domain h ∧ l ∈ domain (h ‘ q)) ∧
        ⟨k,internalSetSubstStepAt s p h k⟩ₖ ∈ h ‘ p := by
    obtain ⟨r,hr,D,hD,y,hy,hpr,hDom,hky,hValue⟩ := boundedIndexedFunction_pair hIndexed hp hk
    have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
    have hkD : k ∈ D := by simpa only [hDom,← hrEq] using hk
    obtain ⟨hkNat,hRead,hSteps⟩ := hRows p hp r hr D hD hpr hDom k hkD
    have hkC : k ∈ C := hTrans.transitive D hD k hkD
    have hStep := (boundedInternalSetSubstStepWitness_sound (hSteps y hy hky)).2
    exact ⟨hkNat,boundedInternalSetSubstReadClosed_sound hOuter hkC hRead,
      hrEq.symm ▸ (hStep ▸ hky)⟩
  refine ⟨⟨IsFunction.of_mem hOuter,?_⟩,?_,?_⟩
  · intro p hp
    have hpA : p ∈ A := hDomain ▸ hp
    refine ⟨IsFunction.of_mem (boundedIndexedFunction_row hIndexed hpA).2.2,?_⟩
    intro k hk
    exact (hAt p hpA k hk).2
  · intro p hp
    exact hNodeHF p (hDomain ▸ hp)
  · intro p hp k hk
    exact (hAt p (hDomain ▸ hp) k hk).1

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Semantic sparse certificates are accepted when the actual local
step and read supports fit into the common container. No external
standardness, graph totality beyond the rows, or family choice is used. -/
theorem boundedInternalSetSubstHistory_complete {h s A B C : V}
    (hh : IsInternalSetSubstSparseGraph s h)
    (hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction)
    (hTrans : IsTransitive C) (hAC : A ⊆ C) (hBC : B ⊆ C) (hsC : s ∈ C)
    (hLocal : ∀ p ∈ A, ∀ k ∈ domain (h ‘ p),
      (V ⊧/![p,k,C] boundedInternalSetSubstReadSupport) ∧
        V ⊧/![(h ‘ p) ‘ k,s,p,h,k,C] boundedInternalSetSubstStepWitness) :
    V ⊧/![h,s,A,B,C] boundedInternalSetSubstHistory := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  apply (eval_boundedInternalSetSubstHistory_iff _).mpr
  refine ⟨hTrans,hAC,hBC,hsC,hIndexed,?_⟩
  intro p hp r _hr D _hD hpr hD k hk
  have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  have hkRow : k ∈ domain (h ‘ p) := by simpa only [hrEq,← hD] using hk
  have hpDom : p ∈ domain h := hDomain.symm ▸ hp
  have hRow := (hh.1.2 p hpDom).2 k hkRow
  obtain ⟨hSupport,hStep⟩ := hLocal p hp k hkRow
  refine ⟨hh.2.2 p hpDom k hkRow,
    boundedInternalSetSubstReadClosed_complete hOuter hSupport hRow.1,?_⟩
  intro y _hy hky
  have hRowFun := (boundedIndexedFunction_row hIndexed hp).2.2
  have hValue : (h ‘ p) ‘ k = y :=
    value_eq_of_kpair_mem hRowFun (hrEq.symm ▸ hky)
  exact hValue ▸ hStep

end LO.FirstOrder.SetTheory

