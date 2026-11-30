module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyReindexing
public import Foundation.FirstOrder.SetTheory.InternalSetBinaryBodyCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBodyInstantiationCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal production after a fixed finite selection of the input map.
Arguments are y,X,n,t,p,W. The actual selected map and both inner supports
are kept unchanged under enlargement of the outer support. -/
def boundedInternalSetBodyReindexWitness {r : ℕ} (σ : Fin r → ℕ)
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#2,#6,#1] ⋏
      φ.subst ![#3,#4,#5,#2,#7,#0])))

theorem boundedInternalSetBodyReindexWitness_membershipBounded {r : ℕ}
    (σ : Fin r → ℕ) {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetBodyReindexWitness σ φ) :=
  .bex #5 (.bex #6 (.bex #7
    (.and ((boundedInternalSetArgumentSelectionMapWitness_membershipBounded σ).subst _)
      (hφ.subst _))))

/-- The fixed native numeral, actual total lookup, and actual body
instantiation support certify projection. Raw soundness has no input guard. -/
def boundedInternalSetProjectionBodyWitness (i : ℕ) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedNumeralGraph i #2 ⋏ boundedValueGraph #1 #6 #2 ⋏
      boundedInternalSetBodyInstantiationWitness.subst ![#3,#4,#5,#1,#7,#0])))

theorem boundedInternalSetProjectionBodyWitness_membershipBounded (i : ℕ) :
    IsMembershipBounded (boundedInternalSetProjectionBodyWitness i) :=
  .bex #5 (.bex #6 (.bex #7
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)))))

local notation "φKPairBody" =>
  boundedInternalSetBinaryBodyWitness
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
    (boundedInternalSetRepeatFirstBodyWitness
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)

/-- Actual left-nested triple-body production: two named KPair calls,
one fixed coordinate selection, and the primitive third projection. -/
def boundedInternalGodelTripleBodyWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetBinaryBodyWitness φKPairBody
    (boundedInternalSetBodyReindexWitness (![0,1] : Fin 2 → ℕ) φKPairBody)
    (boundedInternalSetProjectionBodyWitness 2)

theorem boundedInternalGodelTripleBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelTripleBodyWitness := by
  have hD := boundedInternalSetDeterministicBodyWitness_membershipBounded
    boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  have hP := boundedInternalSetBinaryBodyWitness_membershipBounded hD
    (boundedInternalSetRepeatFirstBodyWitness_membershipBounded hD) hD
  exact boundedInternalSetBinaryBodyWitness_membershipBounded hP
    (boundedInternalSetBodyReindexWitness_membershipBounded _ hP)
    (boundedInternalSetProjectionBodyWitness_membershipBounded 2)

variable {V : Type*} [SetStructure V]

@[simp] private theorem finite_body_val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] private theorem finite_body_val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetBodyReindexWitness_iff {r : ℕ}
    (σ : Fin r → ℕ) (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetBodyReindexWitness σ φ) ↔
      ∃ s ∈ e 5, ∃ WS ∈ e 5, ∃ WB ∈ e 5,
        (V ⊧/![s,e 3,WS] (boundedInternalSetArgumentSelectionMapWitness σ)) ∧
          V ⊧/![e 0,e 1,e 2,s,e 4,WB] φ := by
  have hMap (ρ : Fin 9 → V) :
      V ⊧/ρ ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#2,#6,#1]) ↔
        V ⊧/![ρ 2,ρ 6,ρ 1] (boundedInternalSetArgumentSelectionMapWitness σ) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#2,#6,#1] i :
        Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) = ![ρ 2,ρ 6,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hBody (ρ : Fin 9 → V) :
      V ⊧/ρ (φ.subst ![#3,#4,#5,#2,#7,#0]) ↔
        V ⊧/![ρ 3,ρ 4,ρ 5,ρ 2,ρ 7,ρ 0] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#3,#4,#5,#2,#7,#0] i :
        Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) = ![ρ 3,ρ 4,ρ 5,ρ 2,ρ 7,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetBodyReindexWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,hMap,hBody]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetProjectionBodyWitness_iff (i : ℕ) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetProjectionBodyWitness i) ↔
      ∃ j ∈ e 5, ∃ u ∈ e 5, ∃ WI ∈ e 5,
        j = (i : V) ∧ u = (e 3) ‘ j ∧
          V ⊧/![e 0,e 1,e 2,u,e 4,WI] boundedInternalSetBodyInstantiationWitness := by
  have hBody (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#3,#4,#5,#1,#7,#0]) ↔
        V ⊧/![ρ 3,ρ 4,ρ 5,ρ 1,ρ 7,ρ 0] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#3,#4,#5,#1,#7,#0] i :
        Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) = ![ρ 3,ρ 4,ρ 5,ρ 1,ρ 7,ρ 0] := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetProjectionBodyWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,hBody,
    eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff]

attribute [local irreducible] boundedInternalSetBodyReindexWitness boundedInternalSetProjectionBodyWitness

variable [V ⊧ₘ* 𝗭𝗙]
variable {r : ℕ} {k : V} {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetBodyReindexWitness_sound (σ : Fin r → ℕ)
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetBodyReindexWitness σ φ)) :
    y = internalSetBodyReindex σ B X n t p := by
  obtain ⟨s,_hs,WS,_hWS,WB,_hWB,hMap,hBody⟩ :=
    (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mp h
  have hs := boundedInternalSetArgumentSelectionMapWitness_sound σ hMap
  simpa only [internalSetBodyReindex,hs] using hP.sound hBody

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetBodyReindexWitness_mono_support (σ : Fin r → ℕ)
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetBodyReindexWitness σ φ)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetBodyReindexWitness σ φ) := by
  obtain ⟨s,hs,WS,hWS,WB,hWB,hRest⟩ :=
    (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mp h
  exact (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mpr
    ⟨s,hWD _ hs,WS,hWD _ hWS,WB,hWD _ hWB,hRest⟩

theorem boundedInternalSetProjectionBodyWitness_sound (i : ℕ) {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetProjectionBodyWitness i)) :
    y = internalSetProjectionBody i X n t p := by
  obtain ⟨j,_hj,u,_hu,WI,_hWI,rfl,rfl,hInst⟩ :=
    (eval_boundedInternalSetProjectionBodyWitness_iff i _).mp h
  exact (boundedInternalSetBodyInstantiationWitness_sound hInst).2.2.2

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetProjectionBodyWitness_mono_support (i : ℕ)
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetProjectionBodyWitness i)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetProjectionBodyWitness i) := by
  obtain ⟨j,hj,u,hu,WI,hWI,hRest⟩ :=
    (eval_boundedInternalSetProjectionBodyWitness_iff i _).mp h
  exact (eval_boundedInternalSetProjectionBodyWitness_iff i _).mpr
    ⟨j,hWD _ hj,u,hWD _ hu,WI,hWD _ hWI,hRest⟩

private theorem finite_body_certificate_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

private theorem finite_body_reindex_pack (σ : Fin r → ℕ) {y X n t p : V}
    (hMapHF : internalSetArgumentSelectionMap σ t ∈ cumulativeHierarchy (ω : V))
    (hBody : ∃ WB ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,X,n,internalSetArgumentSelectionMap σ t,p,WB] φ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,X,n,t,p,W] (boundedInternalSetBodyReindexWitness σ φ) := by
  obtain ⟨WB,hWB,hAccept⟩ := hBody
  obtain ⟨WS,hWS,hMap⟩ := exists_hf_boundedInternalSetArgumentSelectionMapWitness σ t
  let values : Fin 3 → V := ![internalSetArgumentSelectionMap σ t,WS,WB]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hMapHF,hWS,hWB,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := finite_body_certificate_hf values hValues
  have hMem (i : Fin 3) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨W,hW,(eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mpr
    ⟨internalSetArgumentSelectionMap σ t,hMem 0,WS,hMem 1,WB,hMem 2,hMap,hAccept⟩⟩

/-- Only the finite selected map must be HF. Its typing at fixed finite
output arity proves this from whole-XHF, without HF of the original map. -/
theorem internalSetBodyReindex_complete (σ : Fin r → ℕ)
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ)
    (hσ : ∀ i, (σ i : V) ∈ k) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetBodyReindex σ B X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetBodyReindex σ B X n t p,X,n,t,p,W]
          (boundedInternalSetBodyReindexWitness σ φ) := by
  have hMap := internalSetArgumentSelectionMap_mem_function σ ht hσ
  have hMapHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω r) hMap
  obtain ⟨hyHF,WB,hWB,hAccept⟩ := hP.complete hX hMap hMapHF hp
  exact ⟨hyHF,finite_body_reindex_pack σ hMapHF ⟨WB,hWB,hAccept⟩⟩

theorem internalSetBodyReindex_production (σ : Fin r → ℕ)
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ)
    (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetBoundedSourceProduction k (internalSetBodyReindex σ B)
      (boundedInternalSetBodyReindexWitness σ φ) := by
  refine ⟨boundedInternalSetBodyReindexWitness_membershipBounded σ hP.bounded,
    boundedInternalSetBodyReindexWitness_sound σ hP,
    boundedInternalSetBodyReindexWitness_mono_support σ,?_⟩
  intro X n t p hX ht _htHF hp
  exact internalSetBodyReindex_complete σ hP hσ hX ht hp

/-- This preserves an independently supplied full-source syntax contract.
It does not promote a bounded-source producer or assert element-enumerator
semantics for the supplied syntax function. -/
theorem internalSetBodyReindex_full_production (σ : Fin r → ℕ)
    (hP : IsInternalSetEnumeratorProduction (r : V) B φ)
    (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetEnumeratorProduction k (internalSetBodyReindex σ B)
      (boundedInternalSetBodyReindexWitness σ φ) := by
  refine ⟨boundedInternalSetBodyReindexWitness_membershipBounded σ hP.bounded,
    boundedInternalSetBodyReindexWitness_sound σ (.of_enumerator hP),
    boundedInternalSetBodyReindexWitness_mono_support σ,?_⟩
  intro X n t p hX ht hp
  have hMap := internalSetArgumentSelectionMap_mem_function σ ht hσ
  have hMapHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω r) hMap
  obtain ⟨hyHF,WB,hWB,hAccept⟩ := hP.complete hX hMap hp
  exact ⟨hyHF,finite_body_reindex_pack σ hMapHF ⟨WB,hWB,hAccept⟩⟩

/-- Projection syntax production works for full native source grammar.
The selected term is HF from typing and whole-XHF; the original map may
have arbitrary native arity and need not itself be HF. -/
theorem internalSetProjectionBody_complete (i : ℕ) (hi : (i : V) ∈ k)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    internalSetProjectionBody i X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetProjectionBody i X n t p,X,n,t,p,W]
          (boundedInternalSetProjectionBodyWitness i) := by
  have hu : IsInternalSetTerm X n (t ‘ (i : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have huHF := hu.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hiHF : (i : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω i)
  obtain ⟨WI,hWI,hInst⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX hu hp
  let values : Fin 3 → V := ![(i : V),t ‘ (i : V),WI]
  have hValues : ∀ j, values j ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hiHF,huHF,hWI,fun j ↦ Fin.elim0 j⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := finite_body_certificate_hf values hValues
  have hMem (j : Fin 3) : values j ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨j,Finset.mem_univ j,rfl⟩
  refine ⟨internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX hu hp,
    W,hW,(eval_boundedInternalSetProjectionBodyWitness_iff i _).mpr ?_⟩
  exact ⟨(i : V),hMem 0,t ‘ (i : V),hMem 1,WI,hMem 2,rfl,rfl,hInst⟩

/-- Full-source syntax production only: the contract name does not
provide an element-enumerator semantic specification. -/
theorem internalSetProjectionBody_full_production (i : ℕ) (hi : (i : V) ∈ k) :
    IsInternalSetEnumeratorProduction k (internalSetProjectionBody i)
      (boundedInternalSetProjectionBodyWitness i) := by
  refine ⟨boundedInternalSetProjectionBodyWitness_membershipBounded i,
    boundedInternalSetProjectionBodyWitness_sound i,
    boundedInternalSetProjectionBodyWitness_mono_support i,?_⟩
  intro X n t p hX ht hp
  exact internalSetProjectionBody_complete i hi hX ht hp

theorem internalSetProjectionBody_production (i : ℕ) (hi : (i : V) ∈ k) :
    IsInternalSetBoundedSourceProduction k (internalSetProjectionBody i)
      (boundedInternalSetProjectionBodyWitness i) :=
  .of_enumerator (internalSetProjectionBody_full_production i hi)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem finite_body_indices {r j : ℕ} (σ : Fin r → ℕ)
    (hσ : ∀ i, σ i < j) : ∀ i, (σ i : V) ∈ (j : V) :=
  fun i ↦ (SetSyntaxQuotation.natCode_mem_iff (σ i) j).mpr (hσ i)

/-- The triple is still a bounded-source producer. Its primitive
projection has a stronger syntax contract, not a stronger triple contract. -/
theorem internalGodelTripleBody_production :
    IsInternalSetBoundedSourceProduction (3 : V) internalGodelTripleBody
      boundedInternalGodelTripleBodyWitness := by
  have h01 : ∀ i : Fin 2, ((![0,1] : Fin 2 → ℕ) i : V) ∈ (3 : V) := by
    exact finite_body_indices _ (by decide)
  have h2 : ((2 : ℕ) : V) ∈ (3 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 2 3).mpr (by decide)
  exact internalSetBinaryBodyComposition_production
    internalGodelKPairBody_deterministic (internalSetProjectionBody_deterministic 2 h2)
    internalGodelKPairBody_production
    (internalSetBodyReindex_production (![0,1] : Fin 2 → ℕ) internalGodelKPairBody_production h01)
    (internalSetProjectionBody_production 2 h2)

theorem internalGodelTripleBody_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (3 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTripleBody X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTripleBody X n t p,X,n,t,p,W] boundedInternalGodelTripleBodyWitness :=
  internalGodelTripleBody_production.complete_of_native_arity (ofNat_mem_ω 3) hX ht hp

theorem internalGodelTripleBody_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (3 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelTripleBody X n t p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,W] boundedInternalGodelTripleBodyWitness :=
  internalGodelTripleBody_production.eq_iff_hf_certificate hX ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 3) ht) hp y

/-- Component-map permutation, not an extra swap of ProductRows' bound
prefix. ProductRows already presents its supplied body with [x,y]. -/
theorem internalGodelSwappedPairBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelSwappedPairBody
      (boundedInternalSetBodyReindexWitness (![1,0] : Fin 2 → ℕ) φKPairBody) :=
  internalSetBodyReindex_production (![1,0] : Fin 2 → ℕ) internalGodelKPairBody_production
    (finite_body_indices _ (by decide))

/-- The input-map route erases only coordinate2; it is not applied again
to a TripleRows prefix whose temporary bound coordinate was already erased. -/
theorem internalGodelTripleErasedIntermediateBody_production :
    IsInternalSetBoundedSourceProduction (4 : V) internalGodelTripleErasedIntermediateBody
      (boundedInternalSetBodyReindexWitness (![0,1,3] : Fin 3 → ℕ) boundedInternalGodelTripleBodyWitness) :=
  internalSetBodyReindex_production (![0,1,3] : Fin 3 → ℕ) internalGodelTripleBody_production
    (finite_body_indices _ (by decide))

theorem internalGodelTripleCycleBody_production :
    IsInternalSetBoundedSourceProduction (3 : V) internalGodelTripleCycleBody
      (boundedInternalSetBodyReindexWitness (![2,0,1] : Fin 3 → ℕ) boundedInternalGodelTripleBodyWitness) :=
  internalSetBodyReindex_production (![2,0,1] : Fin 3 → ℕ) internalGodelTripleBody_production
    (finite_body_indices _ (by decide))

theorem internalGodelTripleSwapBody_production :
    IsInternalSetBoundedSourceProduction (3 : V) internalGodelTripleSwapBody
      (boundedInternalSetBodyReindexWitness (![0,2,1] : Fin 3 → ℕ) boundedInternalGodelTripleBodyWitness) :=
  internalSetBodyReindex_production (![0,2,1] : Fin 3 → ℕ) internalGodelTripleBody_production
    (finite_body_indices _ (by decide))

end LO.FirstOrder.SetTheory
