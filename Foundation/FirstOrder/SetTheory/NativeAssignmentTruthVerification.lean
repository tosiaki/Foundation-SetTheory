module

public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthFamilies
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthCertificates
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthCertificateCorrectness
public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
public import Foundation.FirstOrder.SetTheory.LevyUniformClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual range of a supported finite truth-family graph has a
six-successor bound. This names the slice-value bound separately from
the graph itself and needs no operation closure of a later carrier. -/
theorem nativeAssignmentTruthFamily_range_mem_constructibleHierarchy_advance_six
    {α C U : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hCert : IsSupportedInternalSetFormulaCertificate (∅ : V) C U) :
    range (nativeAssignmentTruthFamily (constructibleHierarchy α) C) ∈
      constructibleHierarchy (constructibleStageAdvance α 6) := by
  have hFinite : IsFinite (range (nativeAssignmentTruthFamily (constructibleHierarchy α) C)) :=
    (nativeAssignmentTruthFamily.isFunction _ _).range_isFinite
      (by simpa only [domain_nativeAssignmentTruthFamily] using
        isFinite_of_mem_cumulativeHierarchy_omega hC)
  apply hFinite.mem_constructibleHierarchy_succ_of_subset
    (constructibleStageAdvance_isOrdinal hα 5)
  intro S hS
  obtain ⟨c,hRow⟩ := mem_range_iff.mp hS
  have hKey := (kpair_mem_nativeAssignmentTruthFamily.mp hRow).1
  obtain ⟨n,_hn,p,_hp,rfl,_hclause⟩ := hCert c hKey
  have hEq : S = nativeAssignmentTruthSlice (constructibleHierarchy α) n p := by
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using
      (kpair_mem_nativeAssignmentTruthFamily.mp hRow).2
  rw [hEq]
  exact nativeAssignmentTruthSlice_mem_constructibleHierarchy_advance_five hα hω
    (hCert.forget.formula hKey)

/-- The bounded root matrix names H,W,T,U,C,Z before the original
parameters A,n,p,v. Its root slice is bounded by W rather than being
another unrestricted witness. -/
def boundedNativeAssignmentTruthRoot : Semisentence ℒₛₑₜ 10 :=
  boundedNativeAssignmentTruthFamilyCertificate.subst ![#6,#4,#3,#2,#1,#0,#5] ⋏
    membershipBex #1
      (boundedNativeAssignmentTruthLookup.subst ![#1,#5,#8,#9,#0] ⋏
        .rel Language.Set.Rel.mem ![#10,#0])

theorem boundedNativeAssignmentTruthRoot_membershipBounded :
    IsMembershipBounded boundedNativeAssignmentTruthRoot :=
  .and (boundedNativeAssignmentTruthFamilyCertificate_membershipBounded.subst _)
    (.bex #1 (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) (.rel _ _)))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedNativeAssignmentTruthRoot_iff (e : Fin 10 → V) :
    V ⊧/e boundedNativeAssignmentTruthRoot ↔
      IsNativeAssignmentTruthFamilyCertificate
        (e 6) (e 4) (e 3) (e 2) (e 1) (e 0) (e 5) ∧
      ∃ S ∈ e 1, NativeAssignmentTruthLookup (e 0) (e 4) (e 7) (e 8) S ∧ e 9 ∈ S := by
  have hCert : V ⊧/e
      (boundedNativeAssignmentTruthFamilyCertificate.subst ![#6,#4,#3,#2,#1,#0,#5]) ↔
      IsNativeAssignmentTruthFamilyCertificate
        (e 6) (e 4) (e 3) (e 2) (e 1) (e 0) (e 5) := by
    rw [Semiformula.eval_substs]
    exact eval_boundedNativeAssignmentTruthFamilyCertificate_iff _
  have hLookup (S : V) : V ⊧/(S :> e)
      (boundedNativeAssignmentTruthLookup.subst ![#1,#5,#8,#9,#0]) ↔
      NativeAssignmentTruthLookup (e 0) (e 4) (e 7) (e 8) S := by
    rw [Semiformula.eval_substs]
    exact eval_boundedNativeAssignmentTruthLookup_iff _
  simp only [boundedNativeAssignmentTruthRoot,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,hCert,eval_membershipBex,hLookup,
    Semiformula.eval_rel₂,Semiterm.val_bvar]
  rfl

/-- A fixed existential certificate formula for truth at any native
finite context. The six leading witnesses are Z,C,U,T,W,H, in that order.
No whole satisfaction relation occurs among the checking predicates. -/
def nativeAssignmentTruthVerificationFormula : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ boundedNativeAssignmentTruthRoot

theorem nativeAssignmentTruthVerificationFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 nativeAssignmentTruthVerificationFormula :=
  (IsLevyFormula.of_bounded 𝚷 boundedNativeAssignmentTruthRoot_membershipBounded).sigma.exs.exs.exs.exs.exs

/-- Unrestricted ambient witnesses certify precisely the unchanged
native truth relation at a valid assignment. A purported pool need not
be the full carrier: exact certificate soundness handles arbitrary pools. -/
theorem eval_nativeAssignmentTruthVerificationFormula_iff (e : Fin 4 → V) :
    V ⊧/e nativeAssignmentTruthVerificationFormula ↔
      IsInternalAssignment (e 0) (e 1) (e 3) ∧
        InternalSetEval (e 0) ∅ ∅ (e 3) (e 2) := by
  simp only [nativeAssignmentTruthVerificationFormula,Semiformula.eval_ex]
  constructor
  · rintro ⟨Z,C,U,T,W,H,hBody⟩
    obtain ⟨hCert,S,_hSW,hLookup,hvS⟩ :=
      (eval_boundedNativeAssignmentTruthRoot_iff _).mp hBody
    have hEq := hCert.correct hLookup.1 hLookup.2
    have hSlice := (mem_inter_iff.mp (hEq ▸ hvS)).1
    exact mem_nativeAssignmentTruthSlice.mp hSlice
  · rintro ⟨hv,hTruth⟩
    have hp : IsInternalSetFormula (∅ : V) (e 1) (e 2) := by
      simpa only [hv.domain_eq] using hTruth.formula
    obtain ⟨C,_hC,U,_hU,hWitness⟩ :=
      hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    obtain ⟨hParsing,hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWitness
    let H := nativeAssignmentTruthFamily (e 0) C
    let S := nativeAssignmentTruthSlice (e 0) (e 1) (e 2)
    have hRow : (⟨(⟨e 1,e 2⟩ₖ : V),S⟩ₖ : V) ∈ H :=
      kpair_mem_nativeAssignmentTruthFamily.mpr ⟨hKey,by simp [S]⟩
    refine ⟨∅,C,U,internalFiniteAssignments (e 0),range H,H,?_⟩
    apply (eval_boundedNativeAssignmentTruthRoot_iff _).mpr
    exact ⟨nativeAssignmentTruthFamily_satisfies_certificate hParsing,
      S,mem_range_of_kpair_mem hRow,⟨hKey,hRow⟩,
      mem_nativeAssignmentTruthSlice.mpr ⟨hv,hTruth⟩⟩

/-- Structural upward soundness in any transitive set. Only the literal
bounded root matrix is transferred; the carrier is not assumed to model
ZF, and no general Sigma-one absoluteness theorem is invoked. -/
theorem evalInSet_nativeAssignmentTruthVerificationFormula_sound {M : V}
    (hTrans : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim nativeAssignmentTruthVerificationFormula →
      IsInternalAssignment (e 0) (e 1) (e 3) ∧
        InternalSetEval (e 0) ∅ ∅ (e 3) (e 2) := by
  intro h
  simp only [nativeAssignmentTruthVerificationFormula,evalInSet_exs_iff] at h
  obtain ⟨Z,hZM,C,hCM,U,hUM,T,hTM,W,hWM,H,hHM,hBody⟩ := h
  have hEnv : ∀ i, (H :> W :> T :> U :> C :> Z :> e) i ∈ M :=
    Fin.cases hHM (Fin.cases hWM (Fin.cases hTM (Fin.cases hUM
      (Fin.cases hCM (Fin.cases hZM he)))))
  have hActual := (boundedNativeAssignmentTruthRoot_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_nativeAssignmentTruthVerificationFormula_iff e).mp
  simp only [nativeAssignmentTruthVerificationFormula,Semiformula.eval_ex]
  exact ⟨Z,C,U,T,W,H,hActual⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem local_verification_of_certificate {M A n p v C U T W H Z S : V}
    (hTrans : IsTransitive M)
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U T W H Z)
    (hLookup : NativeAssignmentTruthLookup H C n p S) (hSW : S ∈ W) (hvS : v ∈ S)
    (hA : A ∈ M) (hn : n ∈ M) (hp : p ∈ M) (hv : v ∈ M)
    (hZ : Z ∈ M) (hC : C ∈ M) (hU : U ∈ M)
    (hT : T ∈ M) (hW : W ∈ M) (hH : H ∈ M) :
    evalInSet M ![A,n,p,v] Empty.elim nativeAssignmentTruthVerificationFormula := by
  simp only [nativeAssignmentTruthVerificationFormula,evalInSet_exs_iff]
  refine ⟨Z,hZ,C,hC,U,hU,T,hT,W,hW,H,hH,?_⟩
  have hEnv : ∀ i, (H :> W :> T :> U :> C :> Z :> ![A,n,p,v]) i ∈ M :=
    Fin.cases hH (Fin.cases hW (Fin.cases hT (Fin.cases hU (Fin.cases hC
      (Fin.cases hZ (Fin.cases hA (Fin.cases hn (Fin.cases hp
        (Fin.cases hv (fun i ↦ Fin.elim0 i))))))))))
  apply (boundedNativeAssignmentTruthRoot_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mpr
  exact (eval_boundedNativeAssignmentTruthRoot_iff _).mpr ⟨hCert,S,hSW,hLookup,hvS⟩

/-- The actual eight-stage witness bound gives exact local truth in
any transitive carrier containing that stage as a subset. This is a
concrete witness-availability statement, not model-relative absoluteness. -/
theorem evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
    {α M n p v : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hTrans : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hnM : n ∈ M) (hpM : p ∈ M) (hvM : v ∈ M) :
    evalInSet M ![constructibleHierarchy α,n,p,v]
      Empty.elim nativeAssignmentTruthVerificationFormula ↔
      IsInternalAssignment (constructibleHierarchy α) n v ∧
        InternalSetEval (constructibleHierarchy α) ∅ ∅ v p := by
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hA := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hHF := subset_trans
    (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (hUp (show 0 ≤ 8 by decide))
  constructor
  · exact evalInSet_nativeAssignmentTruthVerificationFormula_sound hTrans _
      (Fin.cases hA (Fin.cases hnM (Fin.cases hpM
        (Fin.cases hvM (fun i ↦ Fin.elim0 i)))))
  · rintro ⟨hv,hTruth⟩
    have hp : IsInternalSetFormula (∅ : V) n p := by
      simpa only [hv.domain_eq] using hTruth.formula
    obtain ⟨C,hCHF,U,hUHF,hWitness,hHM⟩ :=
      hp.exists_nativeAssignmentTruthFamily_mem_advance_eight hα hω
    obtain ⟨hParsing,hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWitness
    let H := nativeAssignmentTruthFamily (constructibleHierarchy α) C
    let S := nativeAssignmentTruthSlice (constructibleHierarchy α) n p
    have hRow : (⟨(⟨n,p⟩ₖ : V),S⟩ₖ : V) ∈ H :=
      kpair_mem_nativeAssignmentTruthFamily.mpr ⟨hKey,by simp [S]⟩
    exact local_verification_of_certificate hTrans
      (nativeAssignmentTruthFamily_satisfies_certificate hParsing)
      ⟨hKey,hRow⟩ (mem_range_of_kpair_mem hRow)
      (mem_nativeAssignmentTruthSlice.mpr ⟨hv,hTruth⟩) hA hnM hpM hvM
      (hHF _ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
      (hHF _ hCHF) (hHF _ hUHF)
      (hUp (show 4 ≤ 8 by decide) _
        (internalFiniteAssignments_constructibleHierarchy_mem_advance_four hα hω))
      (hUp (show 6 ≤ 8 by decide) _
        (nativeAssignmentTruthFamily_range_mem_constructibleHierarchy_advance_six hα hω hCHF hParsing))
      (hBound _ hHM)

/-- Every later nonzero limit stage contains the actual bounded
witnesses for native truth over the earlier L_alpha. -/
theorem evalInSet_nativeAssignmentTruthVerificationFormula_constructibleHierarchy_limit
    {α δ n p v : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hnM : n ∈ constructibleHierarchy δ) (hpM : p ∈ constructibleHierarchy δ)
    (hvM : v ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![constructibleHierarchy α,n,p,v]
      Empty.elim nativeAssignmentTruthVerificationFormula ↔
      IsInternalAssignment (constructibleHierarchy α) n v ∧
        InternalSetEval (constructibleHierarchy α) ∅ ∅ v p :=
  evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
    (hδ.1.of_mem hαδ) hω (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 8))
    hnM hpM hvM

/-- The whole closed-native satisfaction relation on actual assignment
graphs. All finite contexts are implicit in the graph domain; this is
not a single fixed-context slice or the old nested-tuple carrier. -/
noncomputable def nativeClosedAssignmentSatisfaction (A : V) : V :=
  sep (cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A)
    (fun z ↦ InternalSetEval A ∅ ∅ (kpair.π₂ z) (kpair.π₁ z))
    (Language.DefinableRel₅.comp (P := InternalSetEval)
      (Language.DefinableFunction.const A)
      (Language.DefinableFunction.const (∅ : V))
      (Language.DefinableFunction.const (∅ : V))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0)))

theorem mem_nativeClosedAssignmentSatisfaction_iff {A z : V} :
    z ∈ nativeClosedAssignmentSatisfaction A ↔
      ∃ p v : V, z = ⟨p,v⟩ₖ ∧ InternalSetEval A ∅ ∅ v p := by
  rw [nativeClosedAssignmentSatisfaction,mem_sep_iff]
  constructor
  · rintro ⟨hz,hTruth⟩
    obtain ⟨p,_hp,v,_hv,rfl⟩ := mem_prod_iff.mp hz
    exact ⟨p,v,rfl,by simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hTruth⟩
  · rintro ⟨p,v,rfl,hTruth⟩
    exact ⟨kpair_mem_iff.mpr
      ⟨hTruth.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        hTruth.assignment.mem_internalFiniteAssignments⟩,
      by simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hTruth⟩

/-- Exact native pair membership needs no separate HF or assignment
guard: unchanged native truth already implies both conditions. -/
theorem kpair_mem_nativeClosedAssignmentSatisfaction_iff {A p v : V} :
    (⟨p,v⟩ₖ : V) ∈ nativeClosedAssignmentSatisfaction A ↔
      InternalSetEval A ∅ ∅ v p := by
  rw [mem_nativeClosedAssignmentSatisfaction_iff]
  constructor
  · rintro ⟨q,w,h,hTruth⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp h
    exact hTruth
  · exact fun h ↦ ⟨p,v,rfl,h⟩

/-- One fixed membership formula for the whole graph-based satisfaction
relation. Arguments are z,A; the witnesses are p,v,n, in that order. -/
def nativeClosedAssignmentSatisfactionFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ (boundedKPairGraph #3 #2 #1 ⋏
    nativeAssignmentTruthVerificationFormula.subst ![#4,#0,#2,#1])

theorem nativeClosedAssignmentSatisfactionFormula_sigmaOne :
    IsLevyFormula.{0,v} 𝚺 1 nativeClosedAssignmentSatisfactionFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded #3 #2 #1)).of_zero.and
    (nativeAssignmentTruthVerificationFormula_sigmaOne.rew (Rew.subst ![#4,#0,#2,#1]))).exs.exs.exs

theorem eval_nativeClosedAssignmentSatisfactionFormula_iff (e : Fin 2 → V) :
    V ⊧/e nativeClosedAssignmentSatisfactionFormula ↔
      e 0 ∈ nativeClosedAssignmentSatisfaction (e 1) := by
  simp only [nativeClosedAssignmentSatisfactionFormula,Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedKPairGraph_iff,Semiterm.val_bvar,Semiformula.eval_substs,
    eval_nativeAssignmentTruthVerificationFormula_iff]
  rw [mem_nativeClosedAssignmentSatisfaction_iff]
  constructor
  · rintro ⟨p,v,n,hPair,_hv,hTruth⟩
    exact ⟨p,v,hPair,hTruth⟩
  · rintro ⟨p,v,hPair,hTruth⟩
    exact ⟨p,v,domain v,hPair,hTruth.assignment,hTruth⟩

instance nativeClosedAssignmentSatisfaction.membership_defined :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ nativeClosedAssignmentSatisfaction A)
      via nativeClosedAssignmentSatisfactionFormula :=
  ⟨eval_nativeClosedAssignmentSatisfactionFormula_iff⟩

instance nativeClosedAssignmentSatisfaction.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ nativeClosedAssignmentSatisfaction A) :=
  nativeClosedAssignmentSatisfaction.membership_defined.to_definable

instance nativeClosedAssignmentSatisfaction.definable :
    ℒₛₑₜ-function₁[V] (nativeClosedAssignmentSatisfaction (V := V)) := by
  have hEq : (fun S A : V ↦ S = nativeClosedAssignmentSatisfaction A) =
      (fun S A : V ↦ ∀ z, z ∈ S ↔ z ∈ nativeClosedAssignmentSatisfaction A) := by
    funext S A
    exact propext mem_ext_iff
  show ℒₛₑₜ-relation[V] (fun S A ↦ S = nativeClosedAssignmentSatisfaction A)
  rw [hEq]
  apply Language.Definable.all
  apply Language.Definable.biconditional
  · definability
  · exact Language.DefinableRel.comp
      (P := fun z A : V ↦ z ∈ nativeClosedAssignmentSatisfaction A)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2)

/-- Exact local membership in the whole satisfaction relation uses
actual fixed-stage witnesses. The transitive carrier need not model ZF. -/
theorem evalInSet_nativeClosedAssignmentSatisfactionFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hTrans : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hz : z ∈ M) :
    evalInSet M ![z,constructibleHierarchy α] Empty.elim nativeClosedAssignmentSatisfactionFormula ↔
      z ∈ nativeClosedAssignmentSatisfaction (constructibleHierarchy α) := by
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hA := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hHF := subset_trans
    (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (hUp (show 0 ≤ 8 by decide))
  have hLeaf (p v n : V) (hpM : p ∈ M) (hvM : v ∈ M) (hnM : n ∈ M) :
      evalInSet M (n :> v :> p :> ![z,constructibleHierarchy α]) Empty.elim
        (boundedKPairGraph #3 #2 #1 ⋏
          nativeAssignmentTruthVerificationFormula.subst ![#4,#0,#2,#1]) ↔
        z = ⟨p,v⟩ₖ ∧ IsInternalAssignment (constructibleHierarchy α) n v ∧
          InternalSetEval (constructibleHierarchy α) ∅ ∅ v p := by
    have hEnv : ∀ i, (n :> v :> p :> ![z,constructibleHierarchy α]) i ∈ M :=
      Fin.cases hnM (Fin.cases hvM (Fin.cases hpM
        (Fin.cases hz (Fin.cases hA (fun i ↦ Fin.elim0 i)))))
    have hPair :
        evalInSet M (n :> v :> p :> ![z,constructibleHierarchy α]) Empty.elim
          (boundedKPairGraph #3 #2 #1) ↔ z = ⟨p,v⟩ₖ :=
      ((boundedKPairGraph_membershipBounded
        (#3 : Semiterm ℒₛₑₜ Empty 5) #2 #1).evalInSet_iff
          (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv
          (fun i ↦ nomatch i)).trans (eval_boundedKPairGraph_iff _ _ _ _ _)
    let σ : Fin 4 → Semiterm ℒₛₑₜ Empty 5 := ![#4,#0,#2,#1]
    have hEnvEq : (fun i ↦ (σ i).valm V
        (n :> v :> p :> ![z,constructibleHierarchy α]) Empty.elim) =
        ![constructibleHierarchy α,n,p,v] := by
      funext i
      fin_cases i <;> rfl
    have hSubst :
        evalInSet M (n :> v :> p :> ![z,constructibleHierarchy α]) Empty.elim
          (nativeAssignmentTruthVerificationFormula.subst σ) ↔
        evalInSet M ![constructibleHierarchy α,n,p,v] Empty.elim
          nativeAssignmentTruthVerificationFormula := by
      have h := evalInSet_closed_subst M nativeAssignmentTruthVerificationFormula σ _ hEnv
      rw [hEnvEq] at h
      exact h
    have hRoot := hSubst.trans
      (evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
        hα hω hTrans hBound hnM hpM hvM)
    exact (evalInSet_and_iff _ _ _ _ _).trans (and_congr hPair hRoot)
  simp only [nativeClosedAssignmentSatisfactionFormula,evalInSet_exs_iff]
  rw [mem_nativeClosedAssignmentSatisfaction_iff]
  constructor
  · rintro ⟨p,hpM,v,hvM,n,hnM,h⟩
    obtain ⟨hPair,_hv,hTruth⟩ := (hLeaf p v n hpM hvM hnM).mp h
    exact ⟨p,v,hPair,hTruth⟩
  · rintro ⟨p,v,hPair,hTruth⟩
    have hv := hTruth.assignment
    have hpM := hHF p
      (hTruth.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    have hvM := hUp (show 3 ≤ 8 by decide) v
      (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
    have hnM := hUp (show 0 ≤ 8 by decide) _ (hω _ hv.1)
    exact ⟨p,hpM,v,hvM,domain v,hnM,(hLeaf p v (domain v) hpM hvM hnM).mpr
      ⟨hPair,hv,hTruth⟩⟩

/-- The whole closed-native, all-context satisfaction relation over
L_alpha is an actual member of L_(alpha+9). The fixed bound follows
from structural local correctness and explicit row support, not merely
from Sigma-one definability or a rank estimate. -/
theorem nativeClosedAssignmentSatisfaction_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    nativeClosedAssignmentSatisfaction (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change nativeClosedAssignmentSatisfaction (constructibleHierarchy α) ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet nativeClosedAssignmentSatisfactionFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · intro z hz
    obtain ⟨p,v,rfl,hTruth⟩ := mem_nativeClosedAssignmentSatisfaction_iff.mp hz
    have hp : p ∈ constructibleHierarchy α :=
      cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω p
        (hTruth.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    have hv := hTruth.assignment.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
    have hPair : (⟨p,v⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
      simpa only [constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two
          (constructibleStageAdvance_isOrdinal hα 3)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ hp) hv
    exact constructibleHierarchy_advance_mono hα (show 5 ≤ 8 by decide) _ hPair
  · intro z hz
    exact (evalInSet_nativeClosedAssignmentSatisfactionFormula_of_advance_eight_subset hα hω
      (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
      (subset_refl _) hz).symm

end LO.FirstOrder.SetTheory
