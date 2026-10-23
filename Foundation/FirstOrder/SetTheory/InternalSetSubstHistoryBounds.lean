module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstHistoryBounded
public import Foundation.FirstOrder.SetTheory.NativeFiniteCertificateBounds
public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A set-sized bound for every actual inner index of a nested history.
The union of rows need not itself be functional. -/
noncomputable def internalSetSubstHistoryIndexBound (h : V) : V := domain (⋃ˢ range h)

instance internalSetSubstHistoryIndexBound.definable :
    ℒₛₑₜ-function₁[V] (internalSetSubstHistoryIndexBound : V → V) := by
  unfold internalSetSubstHistoryIndexBound
  definability

theorem mem_internalSetSubstHistoryIndexBound {h p k : V} (hh : IsFunction h)
    (hp : p ∈ domain h) (hk : k ∈ domain (h ‘ p)) :
    k ∈ internalSetSubstHistoryIndexBound h := by
  obtain ⟨y,hky⟩ := mem_domain_iff.mp hk
  exact mem_domain_iff.mpr
    ⟨y,mem_sUnion_iff.mpr ⟨h ‘ p,value_mem_range hh.mem_function hp,hky⟩⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem fixed_eval_comp_definable {n l : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (a : (Fin l → V) → Fin n → V)
    (ha : ∀ i, Language.DefinableFunction ℒₛₑₜ (fun v ↦ a v i)) :
    Language.Definable ℒₛₑₜ (fun v : Fin l → V ↦ V ⊧/(a v) φ) := by
  have hφ : Defined (fun e : Fin n → V ↦ V ⊧/e φ) φ := ⟨fun _ ↦ Iff.rfl⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- This fixed-formula family is vacuous at unused pairs of the finite
indexing product; it does not ask for local certificates at absent rows. -/
private def HistoryLocalAccepted (h s A i C : V) : Prop :=
  (kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))) →
    (V ⊧/![kpair.π₁ i,kpair.π₂ i,C] boundedInternalSetSubstReadSupport) ∧
      V ⊧/![(h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i),s,kpair.π₁ i,h,kpair.π₂ i,C]
        boundedInternalSetSubstStepWitness

private theorem historyLocalAccepted_definable (h s A : V) :
    ℒₛₑₜ-relation[V] (HistoryLocalAccepted h s A) := by
  have hRead : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![kpair.π₁ (v 0),kpair.π₂ (v 0),v 1] boundedInternalSetSubstReadSupport) :=
    fixed_eval_comp_definable boundedInternalSetSubstReadSupport
      (fun v ↦ ![kpair.π₁ (v 0),kpair.π₂ (v 0),v 1]) (by
        simp only [Fin.forall_fin_succ]
        exact ⟨by definability,by definability,by definability,fun i ↦ Fin.elim0 i⟩)
  have hStep : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),s,kpair.π₁ (v 0),h,kpair.π₂ (v 0),v 1]
        boundedInternalSetSubstStepWitness) :=
    fixed_eval_comp_definable boundedInternalSetSubstStepWitness
      (fun v ↦ ![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),
        s,kpair.π₁ (v 0),h,kpair.π₂ (v 0),v 1]) (by
          simp only [Fin.forall_fin_succ]
          exact ⟨by definability,by definability,by definability,by definability,
            by definability,by definability,fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.imp (by definability) (Language.Definable.and hRead hStep)

private theorem historyLocalAccepted_mono {h s A i C E : V} (hCE : C ⊆ E)
    (hAccept : HistoryLocalAccepted h s A i C) : HistoryLocalAccepted h s A i E := by
  intro hActual
  obtain ⟨hRead,hStep⟩ := hAccept hActual
  exact ⟨boundedInternalSetSubstReadSupport_mono hCE hRead,
    boundedInternalSetSubstStepWitness_mono_support hCE hStep⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega {h : V}
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstHistoryIndexBound h ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.domain_mem_cumulativeHierarchy
    (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy (IsOrdinal.ω.range_mem_cumulativeHierarchy hh))

/-- All actual rows of an HF sparse history have one common HF bound for
their local read and step certificates. Native finite choice is applied
to a definable family indexed by a finite product, not by external lists
or by a complete omega depth table. -/
theorem exists_hf_internalSetSubstHistoryLocalSupport {s h : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hh : IsInternalSetSubstSparseGraph s h)
    (hHF : h ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p),
        (V ⊧/![p,k,C] boundedInternalSetSubstReadSupport) ∧
          V ⊧/![(h ‘ p) ‘ k,s,p,h,k,C] boundedInternalSetSubstStepWitness := by
  let A := domain h
  let D := A ×ˢ internalSetSubstHistoryIndexBound h
  have hD : D ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF)
      (internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega hHF)
  have hTotal : ∀ i ∈ D, ∃ C ∈ cumulativeHierarchy (ω : V),
      HistoryLocalAccepted h s A i C := by
    intro i _hi
    classical
    by_cases hActual : kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))
    · have hp : kpair.π₁ i ∈ cumulativeHierarchy (ω : V) := hh.2.1 _ hActual.1
      have hk : kpair.π₂ i ∈ (ω : V) := hh.2.2 _ hActual.1 _ hActual.2
      obtain ⟨C,hC,hRead⟩ := exists_hf_boundedInternalSetSubstReadSupport hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hk)
      obtain ⟨E,hE,hStep⟩ := exists_hf_boundedInternalSetSubstStepWitness hs hp hHF hk
      have hValue : (h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i) =
          internalSetSubstStepAt s (kpair.π₁ i) h (kpair.π₂ i) :=
        value_eq_of_kpair_mem (hh.1.2 _ hActual.1).1.mem_function
          ((hh.1.2 _ hActual.1).2 _ hActual.2).2
      refine ⟨C ∪ E,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hE,?_⟩
      intro _hActual
      refine ⟨boundedInternalSetSubstReadSupport_mono (fun x hx ↦ mem_union_iff.mpr (.inl hx)) hRead,?_⟩
      rw [hValue]
      exact boundedInternalSetSubstStepWitness_mono_support
        (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hStep
    · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,fun hi ↦ (hActual hi).elim⟩
  obtain ⟨C,hC,hAll⟩ := exists_hf_common_support (HistoryLocalAccepted h s A)
    (historyLocalAccepted_definable h s A) (isFinite_of_mem_cumulativeHierarchy_omega hD)
    (fun _ _ _ _ hCE hAccept ↦ historyLocalAccepted_mono hCE hAccept) hTotal
  refine ⟨C,hC,?_⟩
  intro p hp k hk
  have hPair : ⟨p,k⟩ₖ ∈ D :=
    kpair_mem_iff.mpr ⟨hp,mem_internalSetSubstHistoryIndexBound hh.1.1 hp hk⟩
  have hAccepted := hAll ⟨p,k⟩ₖ hPair
  have hGuard : kpair.π₁ ⟨p,k⟩ₖ ∈ A ∧
      kpair.π₂ ⟨p,k⟩ₖ ∈ domain (h ‘ (kpair.π₁ ⟨p,k⟩ₖ)) := by
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using And.intro hp hk
  simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hAccepted hGuard

/-- An already supplied HF sparse semantic history has a literal bounded
history verifier with HF common supports. This is set existence and
semantic acceptance only, not a native proof-production theorem. -/
theorem exists_hf_boundedInternalSetSubstHistory {s h : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hh : IsInternalSetSubstSparseGraph s h)
    (hHF : h ∈ cumulativeHierarchy (ω : V)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![h,s,A,B,C] boundedInternalSetSubstHistory := by
  obtain ⟨L,hL,hLocal⟩ := exists_hf_internalSetSubstHistoryLocalSupport hs hh hHF
  let A := domain h
  let B := indexedFunctionValuesBound h
  let C₀ := indexedFunctionRowsBound h
  have hA : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF
  have hB : B ∈ cumulativeHierarchy (ω : V) := indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF
  have hC₀ : C₀ ∈ cumulativeHierarchy (ω : V) := indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF
  let S := (A ∪ B) ∪ C₀ ∪ insert s L
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hC₀)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hs hL)
  obtain ⟨C,hC,hTrans,hSC⟩ := exists_hf_transitive_support hS
  have hSC' : S ⊆ C := hTrans.transitive S hSC
  have hAC : A ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hBC : B ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hC₀C : C₀ ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hLC : L ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hsC : s ∈ C := hSC' s (by simp [S])
  have hIndexed₀ : V ⊧/![h,A,B,C₀] boundedIndexedFunction :=
    boundedIndexedFunction_canonical hh.1.1 (fun p hp ↦ (hh.1.2 p hp).1)
  have hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hC₀C hIndexed₀
  refine ⟨A,hA,B,hB,C,hC,?_⟩
  apply boundedInternalSetSubstHistory_complete hh hIndexed hTrans hAC hBC hsC
  intro p hp k hk
  obtain ⟨hRead,hStep⟩ := hLocal p hp k hk
  exact ⟨boundedInternalSetSubstReadSupport_mono hLC hRead,
    boundedInternalSetSubstStepWitness_mono_support hLC hStep⟩

end LO.FirstOrder.SetTheory
