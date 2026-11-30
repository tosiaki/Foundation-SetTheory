module

public import Foundation.FirstOrder.SetTheory.FiniteIterationCertificates
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
public import Foundation.FirstOrder.SetTheory.InternalEvaluationQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

section LocalSemantics
variable {V : Type*} [SetStructure V]

/-- The existing finite checker is locally absolute once its seven
displayed parameters are named. The induced carrier need not satisfy ZF. -/
theorem evalInSet_boundedFiniteIterationWitness {M : V}
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (e : Fin 7 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedFiniteIterationWitness φ) ↔
      Semiformula.Evalm V e Empty.elim (boundedFiniteIterationWitness φ) :=
  (boundedFiniteIterationWitness_membershipBounded hφ).evalInSet_iff hM
    e Empty.elim he (fun i ↦ nomatch i)

/-- Local acceptance means that the finite trace, its successor domain
and its finite support can actually be chosen inside the carrier. No
omega set or collection of all finite traces is a witness. -/
theorem evalInSet_finiteIterationCertificateGraph_iff {M : V}
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (finiteIterationCertificateGraph φ) ↔
      ∃ h ∈ M, ∃ K ∈ M, ∃ U ∈ M,
        Semiformula.Evalm V ![e 0,e 1,e 2,e 3,h,K,U] Empty.elim
          (boundedFiniteIterationWitness φ) := by
  simp only [finiteIterationCertificateGraph,evalInSet_exs_iff]
  apply exists_congr
  intro h
  apply and_congr_right
  intro hh
  apply exists_congr
  intro K
  apply and_congr_right
  intro hK
  apply exists_congr
  intro U
  apply and_congr_right
  intro hU
  have hEnv : ∀ i, (U :> K :> h :> e) i ∈ M :=
    Fin.cases hU (Fin.cases hK (Fin.cases hh he))
  rw [((boundedFiniteIterationWitness_membershipBounded hφ).rew
    (Rew.subst ![#3,#4,#5,#6,#2,#1,#0])).evalInSet_iff hM
      (U :> K :> h :> e) Empty.elim hEnv (fun i ↦ nomatch i)]
  rw [Semiformula.eval_substs]
  apply iff_of_eq
  apply congrArg (fun w ↦ Semiformula.Evalm V w Empty.elim (boundedFiniteIterationWitness φ))
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j))))))) i

/-- Literal bounded certificate syntax is upward sound without any
closure or witness-existence premise on the local carrier. -/
theorem evalInSet_finiteIterationCertificateGraph_upward {M : V}
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (h : evalInSet M e Empty.elim (finiteIterationCertificateGraph φ)) :
    Semiformula.Evalm V e Empty.elim (finiteIterationCertificateGraph φ) := by
  obtain ⟨f,_hf,K,_hK,U,_hU,hAccept⟩ :=
    (evalInSet_finiteIterationCertificateGraph_iff hM hφ e he).mp h
  exact (eval_finiteIterationCertificateGraph_iff φ e).mpr ⟨f,K,U,hAccept⟩

end LocalSemantics

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native induction identifies a locally accepted finite trace with any
actual definable reference sequence having the specified equations.
Only the soundness direction of the step certificates is used. -/
theorem evalInSet_finiteIterationCertificateGraph_sound {M : V}
    (hM : IsTransitive M) {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (F : V → V → V) (Y : V)
    (hStep : ∀ y Y x c : V, Semiformula.Evalm V ![y,Y,x,c] Empty.elim φ → y = F Y x)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {a y k : V}
    (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F Y (G i))
    (he : ∀ i, (![y,Y,a,k] : Fin 4 → V) i ∈ M)
    (h : evalInSet M ![y,Y,a,k] Empty.elim (finiteIterationCertificateGraph φ)) :
    k ∈ (ω : V) ∧ y = G k := by
  have hGlobal := evalInSet_finiteIterationCertificateGraph_upward
    (fun A hA b hb ↦ hM.transitive A hA b hb) hφ ![y,Y,a,k] he h
  obtain ⟨f,K,U,hAccept⟩ := (eval_finiteIterationCertificateGraph_iff φ _).mp hGlobal
  exact boundedFiniteIterationWitness_sound φ F Y hStep G hG hZero hSucc hAccept

/-- A step-closed carrier contains every individually indexed native
finite iterate. This does not collect the entire omega history. -/
theorem finiteIteration_values_mem_of_stepClosed {M : V}
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (F : V → V) {a : V}
    (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F (G i))
    (ha : a ∈ M) (hClosed : ∀ x ∈ M, F x ∈ M) :
    ∀ i ∈ (ω : V), G i ∈ M := by
  letI := hG
  apply naturalNumber_induction (P := fun i ↦ G i ∈ M) (by definability)
  · exact hZero.symm ▸ ha
  · intro i hi ih
    rw [hSucc i hi]
    exact hClosed (G i) ih

private theorem localFiniteReference_relation_definable
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) :
    ℒₛₑₜ-relation[V] (fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c) := by
  letI := hG
  exact Language.DefinableRel₄.comp (P := FiniteIterationStepAccepted φ)
    (Language.DefinableFunction₁.comp (F := G)
      (Language.DefinableFunction₁.comp (F := succ) (Language.DefinableFunction.projection 0)))
    (Language.DefinableFunction.const Y)
    (Language.DefinableFunction₁.comp (F := G) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1)

variable [V ⊧ₘ* 𝗭𝗙]

/-- Native finite choice and finite-subset closure put all three finite
certificate witnesses in M. Values and row certificates may be infinite;
only their indexing domains are internally finite. No local ZF or AC is
assumed, and even transitivity of M is unnecessary for this construction. -/
theorem exists_finiteIterationWitness_in_closedSet {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hEmpty : (∅ : V) ∈ M)
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    {k : V} (hk : k ∈ (ω : V))
    (hValues : ∀ i ∈ succ k, G i ∈ M)
    (hCert : ∀ i ∈ k, ∃ c ∈ M, Semiformula.Evalm V ![G (succ i),Y,G i,c] Empty.elim φ) :
    ∃ h ∈ M, ∃ K ∈ M, ∃ U ∈ M,
      Semiformula.Evalm V ![G k,Y,G (0 : V),k,h,K,U] Empty.elim
        (boundedFiniteIterationWitness φ) := by
  let P : V → V → Prop := fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c
  have hP : ℒₛₑₜ-relation[V] P := localFiniteReference_relation_definable φ Y G hG
  obtain ⟨f,hf,hfP⟩ := exists_function_on_finite_of_definableRelation
    (IsFinite.of_mem_ω hk) hP hCert
  have hfM : f ∈ M := hM.assignment_mem hEmpty ⟨hk,hf⟩ (subset_refl M)
  have hRangeF : range f ∈ M := by
    simpa only [domain_inverse] using hM.domain (hM.inverse hfM)
  let h := classFunctionRestriction G hG (succ k)
  have hh : h ∈ range h ^ succ k := by
    simpa only [h,domain_classFunctionRestriction] using
      (classFunctionRestriction.isFunction G hG (succ k)).mem_function
  have hRangeSub : range h ⊆ M := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_range_iff.mp hz
    have hp : i ∈ succ k ∧ z = G i := by
      change ⟨i,z⟩ₖ ∈ classFunctionRestriction G hG (succ k) at hi
      exact kpair_mem_classFunctionRestriction.mp hi
    exact hp.2.symm ▸ hValues i hp.1
  have hhM : h ∈ M := hM.assignment_mem hEmpty
    ⟨ω_succ_closed hk,mem_function_of_mem_function_of_subset hh hRangeSub⟩ (subset_refl M)
  have hRangeH : range h ∈ M := by
    simpa only [domain_inverse] using hM.domain (hM.inverse hhM)
  refine ⟨h,hhM,succ k,hM.naturals_subset hEmpty _ (ω_succ_closed hk),
    range h ∪ range f,hM.binaryUnion hRangeH hRangeF,?_⟩
  apply boundedFiniteIterationWitness_of_certificate_bound φ Y G hG hk
  intro i hi
  exact ⟨f ‘ i,value_mem_range hf hi,hfP i hi⟩

/-- Actual local correctness for the fixed existing finite-iteration
formula. Step-value closure and per-step certificate closure are explicit
and separate. They must be proved for a concrete operation; membership
boundedness of its graph alone supplies neither premise. -/
theorem evalInSet_finiteIterationCertificateGraph_of_stepClosed {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (F : V → V → V) (Y : V)
    (hStep : ∀ y Y x c : V, Semiformula.Evalm V ![y,Y,x,c] Empty.elim φ → y = F Y x)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {a y k : V}
    (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F Y (G i))
    (he : ∀ i, (![y,Y,a,k] : Fin 4 → V) i ∈ M)
    (hStepClosed : ∀ x ∈ M, F Y x ∈ M)
    (hCertificates : ∀ x ∈ M, ∃ c ∈ M,
      Semiformula.Evalm V ![F Y x,Y,x,c] Empty.elim φ) :
    evalInSet M ![y,Y,a,k] Empty.elim (finiteIterationCertificateGraph φ) ↔
      k ∈ (ω : V) ∧ y = G k := by
  constructor
  · exact evalInSet_finiteIterationCertificateGraph_sound hTrans hφ F Y hStep G hG
      hZero hSucc he
  · rintro ⟨hk,rfl⟩
    have hValues := finiteIteration_values_mem_of_stepClosed G hG (F Y) hZero hSucc
      (he 2) hStepClosed
    have hCert (i : V) (hi : i ∈ k) :
        ∃ c ∈ M, Semiformula.Evalm V ![G (succ i),Y,G i,c] Empty.elim φ := by
      have hiω := IsOrdinal.ω.transitive _ hk i hi
      rw [hSucc i hiω]
      exact hCertificates (G i) (hValues i hiω)
    obtain ⟨h,hh,K,hK,U,hU,hAccept⟩ := exists_finiteIterationWitness_in_closedSet
      hM hEmpty φ Y G hG hk
      (fun i hi ↦ hValues i (IsOrdinal.ω.transitive _ (ω_succ_closed hk) i hi)) hCert
    apply (evalInSet_finiteIterationCertificateGraph_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) hφ _ he).mpr
    exact ⟨h,hh,K,hK,U,hU,by simpa only [hZero] using hAccept⟩

end LO.FirstOrder.SetTheory
