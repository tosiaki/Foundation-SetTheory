module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedHistoryBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstHistoryBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem guarded_history_eval_definable {n l : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (a : (Fin l → V) → Fin n → V)
    (ha : ∀ i, Language.DefinableFunction ℒₛₑₜ (fun v ↦ a v i)) :
    Language.Definable ℒₛₑₜ (fun v : Fin l → V ↦ V ⊧/(a v) φ) := by
  have hφ : Defined (fun e : Fin n → V ↦ V ⊧/e φ) φ := ⟨fun _ ↦ Iff.rfl⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- The indexing product also contains unused pairs. They impose no
certificate obligation. The seed is a parameter, not an HF support requirement. -/
private def GuardedHistoryLocalAccepted (φ : Semisentence ℒₛₑₜ 6) (h q A i C : V) : Prop :=
  (kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))) →
    (V ⊧/![kpair.π₁ i,kpair.π₂ i,C] boundedInternalSetGuardedReadSupport) ∧
      V ⊧/![(h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i),q,kpair.π₁ i,h,kpair.π₂ i,C]
        (boundedInternalSetGuardedEliminationStepWitness φ)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem guardedHistoryLocalAccepted_definable (φ : Semisentence ℒₛₑₜ 6) (h q A : V) :
    ℒₛₑₜ-relation[V] (GuardedHistoryLocalAccepted φ h q A) := by
  have hRead : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![kpair.π₁ (v 0),kpair.π₂ (v 0),v 1] boundedInternalSetGuardedReadSupport) :=
    guarded_history_eval_definable boundedInternalSetGuardedReadSupport
      (fun v ↦ ![kpair.π₁ (v 0),kpair.π₂ (v 0),v 1]) (by
        simp only [Fin.forall_fin_succ]
        exact ⟨by definability,by definability,by definability,fun i ↦ Fin.elim0 i⟩)
  have hStep : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),q,kpair.π₁ (v 0),h,kpair.π₂ (v 0),v 1]
        (boundedInternalSetGuardedEliminationStepWitness φ)) :=
    guarded_history_eval_definable (boundedInternalSetGuardedEliminationStepWitness φ)
      (fun v ↦ ![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),
        q,kpair.π₁ (v 0),h,kpair.π₂ (v 0),v 1]) (by
          simp only [Fin.forall_fin_succ]
          exact ⟨by definability,by definability,by definability,by definability,
            by definability,by definability,fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.imp (by definability) (Language.Definable.and hRead hStep)

private theorem guardedHistoryLocalAccepted_mono {k : V} {E : V → V → V → V → V}
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    {h q A i C D : V} (hCD : C ⊆ D)
    (hAccept : GuardedHistoryLocalAccepted φ h q A i C) :
    GuardedHistoryLocalAccepted φ h q A i D := by
  intro hActual
  obtain ⟨hRead,hStep⟩ := hAccept hActual
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support hP hCD hStep⟩

/-- Pointwise HF certificates at actual stored rows amalgamate into one
HF support by native finite definable choice. No external enumeration of
native syntax or full omega-indexed table is used. Source, map, read and
binder-body guards are needed by the caller producing the pointwise
certificates; this theorem does not infer them from HF of the output. -/
theorem exists_hf_internalSetGuardedHistoryLocalSupport
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
        (V ⊧/![p,d,C] boundedInternalSetGuardedReadSupport) ∧
          V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let A := domain h
  -- This existing index-bound operation is generic in the nested history.
  let D := A ×ˢ internalSetSubstHistoryIndexBound h
  have hD : D ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF)
      (internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega hHF)
  have hTotal : ∀ i ∈ D, ∃ C ∈ cumulativeHierarchy (ω : V),
      GuardedHistoryLocalAccepted φ h q A i C := by
    intro i _hi
    classical
    by_cases hActual : kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))
    · have hp : kpair.π₁ i ∈ cumulativeHierarchy (ω : V) := hh.2.1 _ hActual.1
      have hd : kpair.π₂ i ∈ (ω : V) := hh.2.2 _ hActual.1 _ hActual.2
      obtain ⟨R,hR,hRead⟩ := exists_hf_boundedInternalSetGuardedReadSupport hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hd)
      obtain ⟨S,hS,hStep⟩ := hLocal _ hActual.1 _ hActual.2
      refine ⟨R ∪ S,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hR hS,?_⟩
      intro _hActual
      exact ⟨boundedInternalSetGuardedReadSupport_mono
        (fun x hx ↦ mem_union_iff.mpr (.inl hx)) hRead,
        boundedInternalSetGuardedEliminationStepWitness_mono_support hP
          (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hStep⟩
    · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,fun hi ↦ (hActual hi).elim⟩
  obtain ⟨C,hC,hAll⟩ := exists_hf_common_support (GuardedHistoryLocalAccepted φ h q A)
    (guardedHistoryLocalAccepted_definable φ h q A) (isFinite_of_mem_cumulativeHierarchy_omega hD)
    (fun _ _ _ _ hCD hAccept ↦ guardedHistoryLocalAccepted_mono hP hCD hAccept) hTotal
  refine ⟨C,hC,?_⟩
  intro p hp d hd
  have hPair : ⟨p,d⟩ₖ ∈ D :=
    kpair_mem_iff.mpr ⟨hp,mem_internalSetSubstHistoryIndexBound hh.1.1 hp hd⟩
  have hAccepted := hAll ⟨p,d⟩ₖ hPair
  have hGuard : kpair.π₁ ⟨p,d⟩ₖ ∈ A ∧
      kpair.π₂ ⟨p,d⟩ₖ ∈ domain (h ‘ (kpair.π₁ ⟨p,d⟩ₖ)) := by
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using And.intro hp hd
  simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hAccepted hGuard

/-- A supplied HF sparse graph with actual HF one-step certificates has
a literal whole-history certificate. The support bounds rows, domains,
read intermediates and all step witnesses, without requiring seed membership. -/
theorem exists_hf_boundedInternalSetGuardedHistory
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨L,hL,hLocal⟩ := exists_hf_internalSetGuardedHistoryLocalSupport hP hh hHF hLocal
  let A := domain h
  let B := indexedFunctionValuesBound h
  let C₀ := indexedFunctionRowsBound h
  have hA : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF
  have hB : B ∈ cumulativeHierarchy (ω : V) := indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF
  have hC₀ : C₀ ∈ cumulativeHierarchy (ω : V) := indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF
  let S := ((A ∪ B) ∪ C₀) ∪ L
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hC₀) hL
  obtain ⟨C,hC,hTrans,hSC⟩ := exists_hf_transitive_support hS
  have hSC' : S ⊆ C := hTrans.transitive S hSC
  have hAC : A ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hBC : B ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hC₀C : C₀ ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hLC : L ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hIndexed₀ : V ⊧/![h,A,B,C₀] boundedIndexedFunction :=
    boundedIndexedFunction_canonical hh.1.1 (fun p hp ↦ (hh.1.2 p hp).1)
  have hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hC₀C hIndexed₀
  refine ⟨A,hA,B,hB,C,hC,?_⟩
  apply boundedInternalSetGuardedHistory_complete hh.1 hIndexed hTrans hAC hBC
  intro p hp d hd
  obtain ⟨hRead,hStep⟩ := hLocal p hp d hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hLC hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support hP hLC hStep⟩

end LO.FirstOrder.SetTheory

