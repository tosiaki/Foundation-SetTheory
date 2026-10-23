module

public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice
public import Foundation.FirstOrder.SetTheory.Collection

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A bounded finite-iteration checker. The supplied step matrix has
arguments next,parameter,current,local-certificate. The global bound U
contains both trace values and each local certificate, not a full
omega-indexed history. Arguments: y,Y,a,k,h,K,U. -/
def boundedFiniteIterationWitness (φ : Semisentence ℒₛₑₜ 4) : Semisentence ℒₛₑₜ 7 :=
  boundedNaturalGraph #3 ⋏ (boundedInsertGraph #5 #3 #3 ⋏
    (boundedFunctionGraph #4 #5 #6 ⋏
      (membershipBex #5 (boundedNumeralGraph 0 #0 ⋏ boundedValueGraph #3 #5 #0) ⋏
        (boundedValueGraph #0 #4 #3 ⋏
          membershipBall #3 (membershipBex #6 (boundedInsertGraph #0 #1 #1 ⋏
            membershipBex #8 (boundedValueGraph #0 #7 #2 ⋏
              membershipBex #9 (boundedValueGraph #0 #8 #2 ⋏
                membershipBex #10 (φ.subst ![#1,#6,#2,#0])))))))))

theorem boundedFiniteIterationWitness_membershipBounded {φ : Semisentence ℒₛₑₜ 4}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedFiniteIterationWitness φ) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.and (.bex #5 (.and (boundedNumeralGraph_membershipBounded _ _)
            (boundedValueGraph_membershipBounded _ _ _)))
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.ball #3 (.bex #6 (.and (boundedInsertGraph_membershipBounded _ _ _)
              (.bex #8 (.and (boundedValueGraph_membershipBounded _ _ _)
                (.bex #9 (.and (boundedValueGraph_membershipBounded _ _ _)
                  (.bex #10 (hφ.subst _)))))))))))))

/-- The leading three existential quantifiers are not membership bounds. -/
def finiteIterationCertificateGraph (φ : Semisentence ℒₛₑₜ 4) : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ ∃⁰ (boundedFiniteIterationWitness φ).subst ![#3,#4,#5,#6,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Fixed-formula acceptance is a native definable relation, even in a
nonstandard model. It is not external truth for arbitrary native codes. -/
def FiniteIterationStepAccepted (φ : Semisentence ℒₛₑₜ 4) (y Y x c : V) : Prop :=
  V ⊧/![y,Y,x,c] φ

instance FiniteIterationStepAccepted.defined (φ : Semisentence ℒₛₑₜ 4) :
    ℒₛₑₜ-relation₄[V] (FiniteIterationStepAccepted φ : V → V → V → V → Prop) via φ :=
  ⟨fun (e : Fin 4 → V) ↦ by
    have he : ![e 0,e 1,e 2,e 3] = e :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)))))
    simp only [FiniteIterationStepAccepted,he]⟩

instance FiniteIterationStepAccepted.definable (φ : Semisentence ℒₛₑₜ 4) :
    ℒₛₑₜ-relation₄[V] (FiniteIterationStepAccepted φ : V → V → V → V → Prop) :=
  (FiniteIterationStepAccepted.defined φ).to_definable

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin l → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

private theorem zero_mem_succ_natural {k : V} (hk : k ∈ (ω : V)) : (0 : V) ∈ succ k := by
  letI := IsOrdinal.nat hk
  have h : (∅ : V) ∈ succ k := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k,mem_succ_self k⟩
  simpa only [zero_def] using h

private theorem succ_mem_succ_natural {k i : V} (hk : k ∈ (ω : V)) (hi : i ∈ k) :
    succ i ∈ succ k := by
  letI := IsOrdinal.nat hk
  letI := IsOrdinal.of_mem hi
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

theorem eval_boundedFiniteIterationWitness_iff (φ : Semisentence ℒₛₑₜ 4) (e : Fin 7 → V) :
    V ⊧/e (boundedFiniteIterationWitness φ) ↔
      e 3 ∈ (ω : V) ∧ e 5 = succ (e 3) ∧ e 4 ∈ e 6 ^ e 5 ∧
        e 2 = (e 4) ‘ (0 : V) ∧ e 0 = (e 4) ‘ (e 3) ∧
          ∀ i ∈ e 3, ∃ c ∈ e 6,
            V ⊧/![(e 4) ‘ (succ i),e 1,(e 4) ‘ i,c] φ := by
  have hRaw : V ⊧/e (boundedFiniteIterationWitness φ) ↔
      e 3 ∈ (ω : V) ∧ e 5 = succ (e 3) ∧ e 4 ∈ e 6 ^ e 5 ∧
        (∃ z ∈ e 5, z = (0 : V) ∧ e 2 = (e 4) ‘ z) ∧ e 0 = (e 4) ‘ (e 3) ∧
          ∀ i ∈ e 3, ∃ j ∈ e 5, j = succ i ∧
            ∃ x ∈ e 6, x = (e 4) ‘ i ∧ ∃ z ∈ e 6, z = (e 4) ‘ j ∧
              ∃ c ∈ e 6, V ⊧/![z,e 1,x,c] φ := by
    simp [boundedFiniteIterationWitness,eval_boundedNaturalGraph_iff,
      eval_boundedInsertGraph_iff,eval_boundedFunctionGraph_iff,
      eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨hk,hK,hf,⟨z,_hz,rfl,h0⟩,hy,hSteps⟩
    refine ⟨hk,hK,hf,h0,hy,?_⟩
    intro i hi
    obtain ⟨j,_hj,rfl,x,_hx,rfl,z,_hz,rfl,c,hc,hStep⟩ := hSteps i hi
    exact ⟨c,hc,hStep⟩
  · rintro ⟨hk,hK,hf,h0,hy,hSteps⟩
    have hValue (i : V) (hi : i ∈ e 5) : (e 4) ‘ i ∈ e 6 :=
      range_subset_of_mem_function hf _ (value_mem_range hf hi)
    refine ⟨hk,hK,hf,⟨0,hK.symm ▸ zero_mem_succ_natural hk,rfl,h0⟩,hy,?_⟩
    intro i hi
    have hiK : i ∈ e 5 := hK.symm ▸ mem_succ_iff.mpr (Or.inr hi)
    have hsK : succ i ∈ e 5 := hK.symm ▸ succ_mem_succ_natural hk hi
    obtain ⟨c,hc,hStep⟩ := hSteps i hi
    exact ⟨succ i,hsK,rfl,(e 4) ‘ i,hValue i hiK,rfl,
      (e 4) ‘ (succ i),hValue _ hsK,rfl,c,hc,hStep⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_finiteIterationCertificateGraph_iff
    (φ : Semisentence ℒₛₑₜ 4) (e : Fin 4 → V) :
    V ⊧/e (finiteIterationCertificateGraph φ) ↔
      ∃ h K U, V ⊧/![e 0,e 1,e 2,e 3,h,K,U] (boundedFiniteIterationWitness φ) := by
  simp [finiteIterationCertificateGraph,Matrix.constant_eq_singleton]

/-- Native natural induction checks every requested index, including
internally nonstandard finite indices. No external list of states is used. -/
theorem boundedFiniteIterationWitness_sound
    (φ : Semisentence ℒₛₑₜ 4) (F : V → V → V) (Y : V)
    (hStep : ∀ y Y x c : V, V ⊧/![y,Y,x,c] φ → y = F Y x)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    {a y k h K U : V} (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F Y (G i))
    (hAccept : V ⊧/![y,Y,a,k,h,K,U] (boundedFiniteIterationWitness φ)) :
    k ∈ (ω : V) ∧ y = G k := by
  letI := hG
  have hSem : k ∈ (ω : V) ∧ K = succ k ∧ h ∈ U ^ K ∧
      a = h ‘ (0 : V) ∧ y = h ‘ k ∧
        ∀ i ∈ k, ∃ c ∈ U, V ⊧/![h ‘ (succ i),Y,h ‘ i,c] φ :=
    (eval_boundedFiniteIterationWitness_iff φ _).mp hAccept
  obtain ⟨hk,hK,hf,h0,hy,hRows⟩ := hSem
  have hKOrd : IsOrdinal K := hK.symm ▸ IsOrdinal.succ (h := IsOrdinal.nat hk)
  have hAll : ∀ i ∈ (ω : V), i ∈ K → h ‘ i = G i := by
    apply naturalNumber_induction (P := fun i ↦ i ∈ K → h ‘ i = G i) (by definability)
    · intro _hi
      exact h0.symm.trans hZero.symm
    · intro i hi ih hsK
      have hiK := hKOrd.transitive _ hsK i (mem_succ_self i)
      have hik : i ∈ k := by
        have hs : succ i ∈ succ k := hK ▸ hsK
        rcases mem_succ_iff.mp hs with he | hs
        · exact he ▸ mem_succ_self i
        · exact (IsOrdinal.nat hk).transitive _ hs i (mem_succ_self i)
      obtain ⟨c,_hc,hc⟩ := hRows i hik
      have he := hStep _ Y _ c hc
      rw [ih hiK] at he
      exact he.trans (hSucc i hi).symm
  exact ⟨hk,hy.trans (hAll k hk (hK.symm ▸ mem_succ_self k))⟩

/-- Enlarging the global support preserves acceptance: only trace values
and local certificate containers, not the meaning of a step, depend on U. -/
theorem boundedFiniteIterationWitness_mono_support
    (φ : Semisentence ℒₛₑₜ 4) {y Y a k h K U W : V} (hUW : U ⊆ W)
    (hAccept : V ⊧/![y,Y,a,k,h,K,U] (boundedFiniteIterationWitness φ)) :
    V ⊧/![y,Y,a,k,h,K,W] (boundedFiniteIterationWitness φ) := by
  have hSem : k ∈ (ω : V) ∧ K = succ k ∧ h ∈ U ^ K ∧
      a = h ‘ (0 : V) ∧ y = h ‘ k ∧
        ∀ i ∈ k, ∃ c ∈ U, V ⊧/![h ‘ (succ i),Y,h ‘ i,c] φ :=
    (eval_boundedFiniteIterationWitness_iff φ _).mp hAccept
  obtain ⟨hk,hK,hf,h0,hy,hRows⟩ := hSem
  apply (eval_boundedFiniteIterationWitness_iff φ _).mpr
  refine ⟨hk,hK,mem_function_of_mem_function_of_subset hf hUW,h0,hy,?_⟩
  intro i hi
  obtain ⟨c,hc,hStep⟩ := hRows i hi
  exact ⟨c,hUW c hc,hStep⟩

private theorem reference_step_relation_definable
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) :
    ℒₛₑₜ-relation[V] (fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c) := by
  letI := hG
  exact Language.DefinableRel₄.comp (P := FiniteIterationStepAccepted φ)
    (Language.DefinableFunction₁.comp (F := G)
      (Language.DefinableFunction₁.comp (F := succ) (Language.DefinableFunction.projection 0)))
    (Language.DefinableFunction.const Y)
    (Language.DefinableFunction₁.comp (F := G) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1)

variable [V ⊧ₘ* 𝗭𝗙]

/-- A canonical trace on succ k works once all required local
certificates lie in one supplied set. Its support also includes its
range, so no total bound on G outside the finite trace is required. -/
theorem boundedFiniteIterationWitness_of_certificate_bound
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) {k C : V} (hk : k ∈ (ω : V))
    (hCert : ∀ i ∈ k, ∃ c ∈ C, V ⊧/![G (succ i),Y,G i,c] φ) :
    let h := classFunctionRestriction G hG (succ k)
    V ⊧/![G k,Y,G (0 : V),k,h,succ k,range h ∪ C] (boundedFiniteIterationWitness φ) := by
  let h := classFunctionRestriction G hG (succ k)
  have hf : h ∈ range h ^ succ k := by
    simpa only [h,domain_classFunctionRestriction] using
      (classFunctionRestriction.isFunction G hG (succ k)).mem_function
  have hv (i : V) (hi : i ∈ succ k) : h ‘ i = G i :=
    value_eq_of_kpair_mem hf (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)
  have hfU : h ∈ (range h ∪ C) ^ succ k :=
    mem_function_of_mem_function_of_subset hf (fun z hz ↦ mem_union_iff.mpr (Or.inl hz))
  apply (eval_boundedFiniteIterationWitness_iff φ _).mpr
  change k ∈ (ω : V) ∧ succ k = succ k ∧ h ∈ (range h ∪ C) ^ succ k ∧
    G (0 : V) = h ‘ (0 : V) ∧ G k = h ‘ k ∧
      ∀ i ∈ k, ∃ c ∈ range h ∪ C, V ⊧/![h ‘ (succ i),Y,h ‘ i,c] φ
  refine ⟨hk,rfl,hfU,(hv _ (zero_mem_succ_natural hk)).symm,
    (hv _ (mem_succ_self k)).symm,?_⟩
  intro i hi
  obtain ⟨c,hc,hStep⟩ := hCert i hi
  refine ⟨c,mem_union_iff.mpr (Or.inr hc),?_⟩
  rw [hv _ (succ_mem_succ_natural hk hi),hv _ (mem_succ_iff.mpr (Or.inr hi))]
  exact hStep

/-- Collection bounds local witnesses for an arbitrary native reference
sequence. This is a set-existence result, not a finite/HF claim. -/
theorem exists_boundedFiniteIterationWitness
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G)
    (hStep : ∀ i ∈ (ω : V), ∃ c, V ⊧/![G (succ i),Y,G i,c] φ)
    {k : V} (hk : k ∈ (ω : V)) :
    ∃ h K U, V ⊧/![G k,Y,G (0 : V),k,h,K,U] (boundedFiniteIterationWitness φ) := by
  letI := hG
  let P : V → V → Prop := fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c
  have hP : ℒₛₑₜ-relation[V] P := reference_step_relation_definable φ Y G hG
  obtain ⟨C,hC⟩ := collection_of_total P hP
    (fun i hi ↦ hStep i (IsOrdinal.ω.transitive _ hk i hi))
  exact ⟨classFunctionRestriction G hG (succ k),succ k,
    range (classFunctionRestriction G hG (succ k)) ∪ C,
    boundedFiniteIterationWitness_of_certificate_bound φ Y G hG hk hC⟩

/-- Internally finite witness selection in ZF gives a finite HF support
when the requested states and each local certificate are HF. This does
not assume countable choice or enumerate native naturals externally. -/
theorem exists_hf_boundedFiniteIterationWitness
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G)
    (hValues : ∀ i ∈ (ω : V), G i ∈ cumulativeHierarchy (ω : V))
    (hStep : ∀ i ∈ (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![G (succ i),Y,G i,c] φ)
    {k : V} (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![G k,Y,G (0 : V),k,h,K,U] (boundedFiniteIterationWitness φ) := by
  letI := hG
  let P : V → V → Prop := fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c
  have hP : ℒₛₑₜ-relation[V] P := reference_step_relation_definable φ Y G hG
  obtain ⟨f,hf,hfP⟩ := exists_function_on_finite_of_definableRelation
    (IsFinite.of_mem_ω hk) hP (fun i hi ↦ hStep i (IsOrdinal.ω.transitive _ hk i hi))
  have hRangeF : range f ∈ cumulativeHierarchy (ω : V) := by
    apply (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    · simpa only [domain_eq_of_mem_function hf] using IsFinite.of_mem_ω hk
    · intro i hi
      have hik : i ∈ k := (domain_eq_of_mem_function hf) ▸ hi
      exact range_subset_of_mem_function hf _ (value_mem_range hf hik)
  let h := classFunctionRestriction G hG (succ k)
  have hKHF : succ k ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hk)
  have hhHF : h ∈ cumulativeHierarchy (ω : V) :=
    classFunctionRestriction_mem_cumulativeHierarchy_omega G hG hKHF
      (fun i hi ↦ hValues i (IsOrdinal.ω.transitive _ (ω_succ_closed hk) i hi))
  have hUHF : range h ∪ range f ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (IsOrdinal.ω.range_mem_cumulativeHierarchy hhHF) hRangeF
  refine ⟨h,hhHF,succ k,hKHF,range h ∪ range f,hUHF,?_⟩
  apply boundedFiniteIterationWitness_of_certificate_bound φ Y G hG hk
  intro i hi
  exact ⟨f ‘ i,value_mem_range hf hi,hfP i hi⟩

end LO.FirstOrder.SetTheory
