module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed native bound-context with an explicit native finite free
bound. Arguments K,p,W. Only the three actual parsing auxiliaries are
bounded in W; K itself remains an explicit input. -/
def boundedInternalSetNaturalFreeFormulaWithBoundWitness (n : ℕ) :
    Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #0 ⋏ membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedNumeralGraph n #2 ⋏ boundedInternalSetFormulaWitness.subst ![#3,#2,#4,#1,#0])))

theorem boundedInternalSetNaturalFreeFormulaWithBoundWitness_membershipBounded (n : ℕ) :
    IsMembershipBounded (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.bex #2 (.bex #3 (.bex #4 (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetFormulaWitness_membershipBounded.subst _)))))

/-- A supplied support contains one finite native free bound as well as
the parser witnesses. Arguments p,W; the free-name set omega is never a
literal input or a supposed HF certificate. -/
def boundedInternalSetNaturalFreeFormulaWitness (n : ℕ) : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 ((boundedInternalSetNaturalFreeFormulaWithBoundWitness n).subst ![#0,#1,#2])

theorem boundedInternalSetNaturalFreeFormulaWitness_membershipBounded (n : ℕ) :
    IsMembershipBounded (boundedInternalSetNaturalFreeFormulaWitness n) :=
  .bex #1 ((boundedInternalSetNaturalFreeFormulaWithBoundWitness_membershipBounded n).subst _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff (n : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) ↔
      e 0 ∈ (ω : V) ∧ ∃ N ∈ e 2, ∃ P ∈ e 2, ∃ U ∈ e 2,
        N = (n : V) ∧ V ⊧/![e 0,N,e 1,P,U] boundedInternalSetFormulaWitness := by
  simp [-Defined.eval_iff,boundedInternalSetNaturalFreeFormulaWithBoundWitness,
    eval_boundedNaturalGraph_iff,eval_boundedNumeralGraph_iff,
    -eval_boundedInternalSetFormulaWitness_iff,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetNaturalFreeFormulaWitness_iff (n : ℕ) (e : Fin 2 → V) :
    V ⊧/e (boundedInternalSetNaturalFreeFormulaWitness n) ↔
      ∃ K ∈ e 1, V ⊧/![K,e 0,e 1] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) := by
  simp [-Defined.eval_iff,boundedInternalSetNaturalFreeFormulaWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support (n : ℕ)
    {K p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![K,p,W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n)) :
    V ⊧/![K,p,D] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) := by
  obtain ⟨hK,N,hN,P,hP,U,hU,hEq,hParse⟩ :=
    (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K,p,W]).mp h
  exact (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K,p,D]).mpr
    ⟨hK,N,hWD _ hN,P,hWD _ hP,U,hWD _ hU,hEq,hParse⟩

theorem boundedInternalSetNaturalFreeFormulaWitness_mono_support (n : ℕ)
    {p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![p,W] (boundedInternalSetNaturalFreeFormulaWitness n)) :
    V ⊧/![p,D] (boundedInternalSetNaturalFreeFormulaWitness n) := by
  obtain ⟨K,hK,hParse⟩ := (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p,W]).mp h
  exact (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p,D]).mpr
    ⟨K,hWD _ hK,boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n hWD hParse⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetNaturalFreeFormulaWithBoundWitness_sound (n : ℕ) {K p W : V}
    (h : V ⊧/![K,p,W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n)) :
    K ∈ (ω : V) ∧ IsInternalSetFormula K (n : V) p := by
  obtain ⟨hK,N,_hN,P,_hP,U,_hU,hEq,hParse⟩ :=
    (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K,p,W]).mp h
  exact ⟨hK,hEq ▸ boundedInternalSetFormulaWitness_sound hParse⟩

theorem boundedInternalSetNaturalFreeFormulaWitness_sound (n : ℕ) {p W : V}
    (h : V ⊧/![p,W] (boundedInternalSetNaturalFreeFormulaWitness n)) :
    IsInternalSetFormula (ω : V) (n : V) p := by
  obtain ⟨K,_hK,hParse⟩ := (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p,W]).mp h
  obtain ⟨hK,hp⟩ := boundedInternalSetNaturalFreeFormulaWithBoundWitness_sound n hParse
  exact hp.mono_free (IsOrdinal.ω.transitive K hK)

theorem exists_hf_boundedInternalSetNaturalFreeFormulaWithBoundWitness (n : ℕ) {K p : V}
    (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![K,p,W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) := by
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK)
  obtain ⟨P,hP,U,hU,hParse⟩ := hp.exists_hf_bounded_certificate hpHF
  let values : Fin 3 → V := ![(n : V),P,U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω n),hP,hU,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 3) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨W,hW,(eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K,p,W]).mpr
    ⟨hK,(n : V),hMem 0,P,hMem 1,U,hMem 2,rfl,hParse⟩⟩

theorem exists_hf_boundedInternalSetNaturalFreeFormulaWitness (n : ℕ) {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p,W] (boundedInternalSetNaturalFreeFormulaWitness n) := by
  obtain ⟨K,hK,hpK⟩ := hp.exists_finite_free_bound
  obtain ⟨C,hC,hParse⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWithBoundWitness n hK hpK
  let W : V := insert K C
  have hW : W ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega hK) hC
  refine ⟨W,hW,(eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p,W]).mpr
    ⟨K,mem_insert.mpr (.inl rfl),?_⟩⟩
  exact boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n
    (fun x hx ↦ mem_insert.mpr (.inr hx)) hParse

end LO.FirstOrder.SetTheory
