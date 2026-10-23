module

public import Foundation.FirstOrder.SetTheory.InternalSetLeastFreeBoundSyntax
public import Foundation.FirstOrder.SetTheory.InternalSetLeastFreeBoundCertificates
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The positive bounded term test recognizes the exact least native
free bound, including internally nonstandard contexts and indices. -/
theorem eval_boundedInternalSetTermLeastFreeBound_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermLeastFreeBound ↔
      IsInternalSetTermLeastFreeBound (e 0) (e 1) (e 2) := by
  rw [eval_boundedInternalSetTermLeastFreeBound_iff_raw]
  constructor
  · rintro ⟨hn,hk,h⟩
    rcases h with ⟨i,hi,ht,hLabel⟩ | ⟨i,hi,ht,hLabel⟩
    · rw [ht,hLabel]
      exact isInternalSetTermLeastFreeBound_bvar_iff.mpr ⟨hn,hi,rfl⟩
    · have hiω := IsOrdinal.ω.transitive (e 2) hk i hi
      rw [ht,hLabel]
      exact isInternalSetTermLeastFreeBound_fvar_iff.mpr ⟨hn,hiω,rfl⟩
  · intro hLeast
    obtain ⟨hn,h⟩ := isInternalSetTermLeastFreeBound_iff.mp hLeast
    refine ⟨hn,hLeast.1,?_⟩
    rcases h with ⟨i,hi,ht,hLabel⟩ | ⟨i,_hi,ht,hLabel⟩
    · exact Or.inl ⟨i,hi,ht,hLabel⟩
    · exact Or.inr ⟨i,hLabel.symm ▸ mem_succ_self i,ht,hLabel⟩

variable [V ⊧ₘ* 𝗭𝗙]

private theorem stage_pair_parts {N a b : V} (hN : IsOrdinal N)
    (h : ⟨a,b⟩ₖ ∈ cumulativeHierarchy N) :
    a ∈ cumulativeHierarchy N ∧ b ∈ cumulativeHierarchy N :=
  ⟨by simpa only [kpair.π₁_kpair] using hN.kpair_fst_mem_cumulativeHierarchy h,
    by simpa only [kpair.π₂_kpair] using hN.kpair_snd_mem_cumulativeHierarchy h⟩

private theorem stage_atom_parts {N tag r t u : V} (hN : IsOrdinal N)
    (h : ⟨tag,⟨(2 : V),⟨r,⟨t,⟨u,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∈ cumulativeHierarchy N) :
    r ∈ cumulativeHierarchy N ∧ t ∈ cumulativeHierarchy N ∧ u ∈ cumulativeHierarchy N := by
  have hArgs := (stage_pair_parts hN (stage_pair_parts hN h).2).2
  have hR := stage_pair_parts hN hArgs
  have hT := stage_pair_parts hN hR.2
  exact ⟨hR.1,hT.1,(stage_pair_parts hN hT.2).1⟩

private theorem stage_union_parts {N k a b : V} (hN : IsOrdinal N)
    (hk : k ∈ cumulativeHierarchy N) (hEq : k = a ∪ b) :
    a ∈ cumulativeHierarchy N ∧ b ∈ cumulativeHierarchy N := by
  rw [hEq] at hk
  exact ⟨hN.mem_cumulativeHierarchy_of_subset hk (subset_union_left a b),
    hN.mem_cumulativeHierarchy_of_subset hk (subset_union_right a b)⟩

private theorem clause_with_stage_support {N C n p k : V} (hN : IsOrdinal N)
    (hC : C ∈ cumulativeHierarchy N) (hp : p ∈ cumulativeHierarchy N)
    (hk : k ∈ cumulativeHierarchy N)
    (h : internalSetLeastFreeBoundCertificateClause C n p k) :
    internalSetLeastFreeBoundClauseWithSupport C n p k (cumulativeHierarchy N) := by
  obtain ⟨hn,hkω,h⟩ := h
  refine ⟨hn,hkω,?_⟩
  have hTrans := cumulativeHierarchy_isTransitive hN
  rcases h with h | h | h | h | h | h | h | h
  · obtain ⟨r,t,u,a,b,rfl,hr,ht,hu,hEq⟩ := h
    obtain ⟨hrU,htU,huU⟩ := stage_atom_parts hN hp
    obtain ⟨haU,hbU⟩ := stage_union_parts hN hk hEq
    left
    exact ⟨r,hrU,t,htU,u,huU,a,haU,b,hbU,hr,rfl,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,t,a]).mpr ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,u,b]).mpr hu,hEq⟩
  · obtain ⟨r,t,u,a,b,rfl,hr,ht,hu,hEq⟩ := h
    obtain ⟨hrU,htU,huU⟩ := stage_atom_parts hN hp
    obtain ⟨haU,hbU⟩ := stage_union_parts hN hk hEq
    right; left
    exact ⟨r,hrU,t,htU,u,huU,a,haU,b,hbU,hr,rfl,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,t,a]).mpr ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,u,b]).mpr hu,hEq⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a,b,l,m,rfl,ha,hb,hEq⟩ := h
    have hArgs := (stage_pair_parts hN hp).2
    obtain ⟨haU,hbU⟩ := stage_pair_parts hN hArgs
    obtain ⟨hlU,hmU⟩ := stage_union_parts hN hk hEq
    right; right; right; right; left
    exact ⟨a,haU,b,hbU,l,hlU,m,hmU,rfl,ha,hb,hEq⟩
  · obtain ⟨a,b,l,m,rfl,ha,hb,hEq⟩ := h
    have hArgs := (stage_pair_parts hN hp).2
    obtain ⟨haU,hbU⟩ := stage_pair_parts hN hArgs
    obtain ⟨hlU,hmU⟩ := stage_union_parts hN hk hEq
    right; right; right; right; right; left
    exact ⟨a,haU,b,hbU,l,hlU,m,hmU,rfl,ha,hb,hEq⟩
  · obtain ⟨a,rfl,hRow⟩ := h
    have haU := (stage_pair_parts hN hp).2
    have hRowU := hTrans.transitive C hC _ hRow
    have hSuccU := (stage_pair_parts hN (stage_pair_parts hN hRowU).1).1
    right; right; right; right; right; right; left
    exact ⟨a,haU,hSuccU,rfl,hRow⟩
  · obtain ⟨a,rfl,hRow⟩ := h
    have haU := (stage_pair_parts hN hp).2
    have hRowU := hTrans.transitive C hC _ hRow
    have hSuccU := (stage_pair_parts hN (stage_pair_parts hN hRowU).1).1
    right; right; right; right; right; right; right
    exact ⟨a,haU,hSuccU,rfl,hRow⟩

/-- One earlier hierarchy stage supports every actual row and local
witness at once. Raw constructor arguments are pair components; union
labels are subsets of the root label; successor contexts occur in actual
child rows. No family of witness choices or external enumeration is used. -/
theorem IsInternalSetLeastFreeBoundCertificate.exists_hf_supported_certificate {C : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hCHF : C ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      IsSupportedInternalSetLeastFreeBoundCertificate C U := by
  obtain ⟨N,hN,hCN⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hCHF
  have hNOrd := IsOrdinal.nat hN
  have hTrans := cumulativeHierarchy_isTransitive hNOrd
  refine ⟨cumulativeHierarchy N,cumulativeHierarchy_mem_of_mem IsOrdinal.ω hN,?_⟩
  intro z hz
  obtain ⟨n,p,k,rfl,hClause⟩ := hC z hz
  have hRowU := hTrans.transitive C hCN _ hz
  obtain ⟨hKeyU,hkU⟩ := stage_pair_parts hNOrd hRowU
  obtain ⟨hnU,hpU⟩ := stage_pair_parts hNOrd hKeyU
  exact ⟨n,hnU,p,hpU,k,hkU,⟨n,p⟩ₖ,hKeyU,rfl,rfl,
    clause_with_stage_support hNOrd hCN hpU hkU hClause⟩

end LO.FirstOrder.SetTheory
