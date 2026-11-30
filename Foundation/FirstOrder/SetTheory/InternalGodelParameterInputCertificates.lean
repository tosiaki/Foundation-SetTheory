module

public import Foundation.FirstOrder.SetTheory.InternalGodelEqualityFormulas
public import Foundation.FirstOrder.SetTheory.InternalSetBodyTermMapCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact parameter input map, with four common-container auxiliaries
N,R,z,a. The body-map checker certifies all native tail rows; no set of
all terms is named. Slots are t,n,C. -/
def boundedInternalGodelParameterInputTermsWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (boundedNumeralGraph 0 #1 ⋏
      (boundedTaggedKPairGraph 1 #0 #1 ⋏
        boundedInternalSetBodyTermMap.subst ![#4,#5,#0,#3,#2,#1])))))

theorem boundedInternalGodelParameterInputTermsWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelParameterInputTermsWitness :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (boundedInternalSetBodyTermMap_membershipBounded.subst ![#4,#5,#0,#3,#2,#1]))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalGodelParameterInputTermsWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalGodelParameterInputTermsWitness ↔
      ∃ N ∈ e 2, ∃ R ∈ e 2, ∃ z ∈ e 2, ∃ a ∈ e 2,
        z = ∅ ∧ a = internalSetFvar z ∧
        V ⊧/![e 0,e 1,a,N,R,z] boundedInternalSetBodyTermMap := by
  have hMap (ρ : Fin 7 → V) :
      V ⊧/ρ (boundedInternalSetBodyTermMap.subst ![#4,#5,#0,#3,#2,#1]) ↔
        V ⊧/![ρ 4,ρ 5,ρ 0,ρ 3,ρ 2,ρ 1] boundedInternalSetBodyTermMap := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#4,#5,#0,#3,#2,#1] i :
        Semiterm ℒₛₑₜ Empty 7).valm V ρ Empty.elim) = ![ρ 4,ρ 5,ρ 0,ρ 3,ρ 2,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff,boundedInternalGodelParameterInputTermsWitness,
    eval_boundedNumeralGraph_iff,eval_boundedTaggedKPairGraph_iff,
    internalSetFvar,cast_one_def,zero_def,hMap,-eval_boundedInternalSetBodyTermMap_iff]

theorem boundedInternalGodelParameterInputTermsWitness_mono_support
    {t n C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![t,n,C] boundedInternalGodelParameterInputTermsWitness) :
    V ⊧/![t,n,D] boundedInternalGodelParameterInputTermsWitness := by
  obtain ⟨N,hN,R,hR,z,hz,a,ha,h0,hF,hMap⟩ :=
    (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mp h
  exact (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mpr
    ⟨N,hCD _ hN,R,hCD _ hR,z,hCD _ hz,a,hCD _ ha,h0,hF,hMap⟩
variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalGodelParameterInputTermsWitness_sound {t n C : V}
    (h : V ⊧/![t,n,C] boundedInternalGodelParameterInputTermsWitness) :
    n ∈ (ω : V) ∧ t = internalGodelParameterInputTerms n := by
  obtain ⟨N,_hN,R,_hR,z,_hz,a,_ha,rfl,rfl,hMap⟩ :=
    (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mp h
  have hn : n ∈ (ω : V) := ((eval_boundedInternalSetBodyTermMap_iff _).mp hMap).1
  have hTerm : IsInternalSetTerm ({0} : V) n (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn,mem_singleton_iff.mpr rfl⟩
  exact ⟨hn,by simpa only [internalGodelParameterInputTerms] using
    boundedInternalSetBodyTermMap_sound hMap hTerm⟩

theorem internalGodelParameterInputTerms_mem_cumulativeHierarchy_omega {n : V}
    (hn : n ∈ (ω : V)) :
    internalGodelParameterInputTerms n ∈ cumulativeHierarchy (ω : V) := by
  have hTerm : IsInternalSetTerm ({0} : V) n (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn,mem_singleton_iff.mpr rfl⟩
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  simpa only [internalGodelParameterInputTerms] using
    internalSetBodyTermMap_mem_cumulativeHierarchy_omega hn hTerm
      (internalSetFvar_mem_cumulativeHierarchy_omega h0)

theorem exists_hf_boundedInternalGodelParameterInputTermsWitness {n : V}
    (hn : n ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelParameterInputTerms n,n,C] boundedInternalGodelParameterInputTermsWitness := by
  let N := succ n
  let R := range (internalGodelParameterInputTerms n)
  let a := internalSetFvar (0 : V)
  let C := insert N (insert R (insert (0 : V) (insert a (∅ : V))))
  have hTerm : IsInternalSetTerm ({0} : V) n a :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn,mem_singleton_iff.mpr rfl⟩
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have ha : a ∈ cumulativeHierarchy (ω : V) := internalSetFvar_mem_cumulativeHierarchy_omega h0
  have hN : N ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have hR : R ∈ cumulativeHierarchy (ω : V) :=
    internalSetBodyTermMap_range_mem_cumulativeHierarchy_omega hn hTerm ha
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hN
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hR
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy h0
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ha h0)))
  refine ⟨C,hC,(eval_boundedInternalGodelParameterInputTermsWitness_iff _).mpr ?_⟩
  refine ⟨N,by simp [C],R,by simp [C],(0 : V),by simp [C],a,by simp [C],rfl,rfl,?_⟩
  exact boundedInternalSetBodyTermMap_complete hn hTerm

theorem internalGodelParameterInputTerms_eq_iff_hf_bounded_certificate {n : V}
    (hn : n ∈ (ω : V)) (t : V) :
    t = internalGodelParameterInputTerms n ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![t,n,C] boundedInternalGodelParameterInputTermsWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelParameterInputTermsWitness hn
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalGodelParameterInputTermsWitness_sound h).2

end LO.FirstOrder.SetTheory
