module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps
public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact body-input map checking, in argument order f,n,t,N,R,z.
The range R bounds the actual values. Neither the set of all terms nor
a syntax-evaluation relation is named in this literal bounded matrix. -/
def boundedInternalSetBodyTermMap : Semisentence ℒₛₑₜ 6 :=
  boundedNaturalGraph #1 ⋏
    (boundedInsertGraph #3 #1 #1 ⋏
      (boundedRangeGraph #4 #0 ⋏
        (boundedFunctionGraph #0 #3 #4 ⋏
          (boundedNumeralGraph 0 #5 ⋏
            (boundedPairMemGraph #0 #5 #2 ⋏
              membershipBall #1 (membershipBex #4 (membershipBex #6
                (boundedInsertGraph #1 #2 #2 ⋏
                  (boundedTaggedKPairGraph 0 #0 #2 ⋏ boundedPairMemGraph #3 #1 #0)))))))))

theorem boundedInternalSetBodyTermMap_membershipBounded :
    IsMembershipBounded boundedInternalSetBodyTermMap :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedRangeGraph_membershipBounded _ _)
        (.and (boundedFunctionGraph_membershipBounded _ _ _)
          (.and (boundedNumeralGraph_membershipBounded _ _)
            (.and (boundedPairMemGraph_membershipBounded _ _ _)
              (.ball #1 (.bex #4 (.bex #6
                (.and (boundedInsertGraph_membershipBounded _ _ _)
                  (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
                    (boundedPairMemGraph_membershipBounded _ _ _)))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetBodyTermMap_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetBodyTermMap ↔
      e 1 ∈ (ω : V) ∧ e 3 = succ (e 1) ∧ e 4 = range (e 0) ∧
        e 0 ∈ (e 4) ^ (e 3) ∧ e 5 = ∅ ∧ (⟨e 5,e 2⟩ₖ : V) ∈ e 0 ∧
          ∀ i ∈ e 1, ∃ j ∈ e 3, ∃ u ∈ e 4,
            j = succ i ∧ u = internalSetBvar i ∧ (⟨j,u⟩ₖ : V) ∈ e 0 := by
  simp [boundedInternalSetBodyTermMap,eval_boundedNaturalGraph_iff,
    eval_boundedInsertGraph_iff,eval_boundedRangeGraph_iff,
    eval_boundedFunctionGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedPairMemGraph_iff,eval_boundedTaggedKPairGraph_iff,
    SetTheory.succ,internalSetBvar,zero_def]

private theorem body_map_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) :
    (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem body_map_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

private theorem body_map_function_eq_of_values {f g D A B : V}
    (hf : f ∈ A ^ D) (hg : g ∈ B ^ D)
    (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g := by
  have hf' : f ∈ (A ∪ B) ^ D :=
    mem_function_of_mem_function_of_subset hf (fun _ hx ↦ mem_union_iff.mpr (.inl hx))
  have hg' : g ∈ (A ∪ B) ^ D :=
    mem_function_of_mem_function_of_subset hg (fun _ hx ↦ mem_union_iff.mpr (.inr hx))
  exact nativeFunction_eq_of_values hf' hg' h

variable [V ⊧ₘ* 𝗭𝗙]

/-- Under the separately supplied term grammar, an accepted map is exactly
the unchanged native body-input construction, including nonstandard n. -/
theorem boundedInternalSetBodyTermMap_sound {X f n t N R z : V}
    (h : V ⊧/![f,n,t,N,R,z] boundedInternalSetBodyTermMap)
    (ht : IsInternalSetTerm X n t) :
    f = internalSetTermCons X n n t (internalSetBoundIdentity n) := by
  have hData := (eval_boundedInternalSetBodyTermMap_iff _).mp h
  change n ∈ (ω : V) ∧ N = succ n ∧ R = range f ∧
    f ∈ R ^ N ∧ z = ∅ ∧ (⟨z,t⟩ₖ : V) ∈ f ∧
      ∀ i ∈ n, ∃ j ∈ N, ∃ u ∈ R,
        j = succ i ∧ u = internalSetBvar i ∧ (⟨j,u⟩ₖ : V) ∈ f at hData
  obtain ⟨hn,rfl,_hRange,hf,rfl,hHead,hTail⟩ := hData
  have hb := internalSetBoundIdentity_mem_function (X := X) hn
  have hg := internalSetTermCons_mem_function hn hb ht
  apply body_map_function_eq_of_values hf hg
  intro i hi
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
  · have hHead' : (⟨(0 : V),t⟩ₖ : V) ∈ f := by simpa only [zero_def] using hHead
    rw [value_eq_of_kpair_mem hf hHead',internalSetTermCons_zero hn hb ht]
  · obtain ⟨k,_hk,u,_hu,rfl,rfl,hRow⟩ := hTail j hj
    rw [value_eq_of_kpair_mem hf hRow,internalSetTermCons_succ hn hb ht hj,
      internalSetBoundIdentity_value hj]

/-- The actual body-input graph satisfies the literal checker with its
actual range. No set of all terms is added to the certificate parameters. -/
theorem boundedInternalSetBodyTermMap_complete {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t) :
    V ⊧/![internalSetTermCons X n n t (internalSetBoundIdentity n),n,t,succ n,
      range (internalSetTermCons X n n t (internalSetBoundIdentity n)),∅]
        boundedInternalSetBodyTermMap := by
  let f := internalSetTermCons X n n t (internalSetBoundIdentity n)
  have hb := internalSetBoundIdentity_mem_function (X := X) hn
  have hf : f ∈ internalSetTerms X n ^ succ n := internalSetTermCons_mem_function hn hb ht
  letI : IsFunction f := IsFunction.of_mem hf
  have hHead : (⟨(0 : V),t⟩ₖ : V) ∈ f :=
    (IsFunction.value_eq_iff_kpair_mem
      ((domain_eq_of_mem_function hf).symm ▸ body_map_zero_mem_succ hn)).mp
        (internalSetTermCons_zero hn hb ht)
  apply (eval_boundedInternalSetBodyTermMap_iff _).mpr
  change n ∈ (ω : V) ∧ succ n = succ n ∧ range f = range f ∧
    f ∈ range f ^ succ n ∧ (∅ : V) = ∅ ∧ (⟨(∅ : V),t⟩ₖ : V) ∈ f ∧
      ∀ i ∈ n, ∃ j ∈ succ n, ∃ u ∈ range f,
        j = succ i ∧ u = internalSetBvar i ∧ (⟨j,u⟩ₖ : V) ∈ f
  refine ⟨hn,rfl,rfl,mem_function_range_of_mem_function hf,rfl,?_,?_⟩
  · simpa only [zero_def] using hHead
  · intro i hi
    have hsi := body_map_succ_mem_succ hn hi
    have hValue : f ‘ (succ i) = internalSetBvar i := by
      rw [internalSetTermCons_succ hn hb ht hi,internalSetBoundIdentity_value hi]
    have hRow : (⟨succ i,internalSetBvar i⟩ₖ : V) ∈ f :=
      (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hf).symm ▸ hsi)).mp hValue
    exact ⟨succ i,hsi,internalSetBvar i,mem_range_of_kpair_mem hRow,rfl,rfl,hRow⟩

private theorem body_term_map_hf_values {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t)
    (hTerm : t ∈ cumulativeHierarchy (ω : V)) :
    ∀ i ∈ domain (internalSetTermCons X n n t (internalSetBoundIdentity n)),
      (internalSetTermCons X n n t (internalSetBoundIdentity n)) ‘ i ∈
        cumulativeHierarchy (ω : V) := by
  have hb := internalSetBoundIdentity_mem_function (X := X) hn
  have hf := internalSetTermCons_mem_function hn hb ht
  intro i hi
  have hi' : i ∈ succ n := domain_eq_of_mem_function hf ▸ hi
  rcases internalAssignmentIndex_cases hn hi' with rfl | ⟨j,hj,rfl⟩
  · simpa only [internalSetTermCons_zero hn hb ht] using hTerm
  · rw [internalSetTermCons_succ hn hb ht hj,internalSetBoundIdentity_value hj]
    exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive _ hn _ hj))

/-- Actual HF membership of the entire typed body-input graph. Only the
inserted term must be HF; the whole free-name set need not be HF. -/
theorem internalSetBodyTermMap_mem_cumulativeHierarchy_omega {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t)
    (hTerm : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetTermCons X n n t (internalSetBoundIdentity n) ∈
      cumulativeHierarchy (ω : V) := by
  have hf := internalSetTermCons_mem_function hn
    (internalSetBoundIdentity_mem_function (X := X) hn) ht
  have hDomain : domain (internalSetTermCons X n n t (internalSetBoundIdentity n)) ∈
      cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  exact (IsFunction.of_mem hf).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    hDomain (isFinite_of_mem_cumulativeHierarchy_omega hDomain)
    (body_term_map_hf_values hn ht hTerm)

/-- The actual value range is HF under the same pointwise syntax bound.
This is not a claim of HF membership for the whole collection of terms. -/
theorem internalSetBodyTermMap_range_mem_cumulativeHierarchy_omega {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t)
    (hTerm : t ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetTermCons X n n t (internalSetBoundIdentity n)) ∈
      cumulativeHierarchy (ω : V) := by
  have hf := internalSetTermCons_mem_function hn
    (internalSetBoundIdentity_mem_function (X := X) hn) ht
  have hDomain : domain (internalSetTermCons X n n t (internalSetBoundIdentity n)) ∈
      cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  exact (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    (isFinite_of_mem_cumulativeHierarchy_omega hDomain) (body_term_map_hf_values hn ht hTerm)

end LO.FirstOrder.SetTheory
