module

public import Foundation.FirstOrder.SetTheory.InternalSetLeastFreeBoundConstructors
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A row labels a native context/formula pair by its exact least free
bound. Child obligations use the very same certificate set. -/
def internalSetLeastFreeBoundCertificateClause (C n p k : V) : Prop :=
  n ∈ (ω : V) ∧ k ∈ (ω : V) ∧ (
    (∃ r t u a b, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTermLeastFreeBound n t a ∧
      IsInternalSetTermLeastFreeBound n u b ∧ k = a ∪ b) ∨
    (∃ r t u a b, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTermLeastFreeBound n t a ∧
      IsInternalSetTermLeastFreeBound n u b ∧ k = a ∪ b) ∨
    (p = internalSetVerum ∧ k = 0) ∨ (p = internalSetFalsum ∧ k = 0) ∨
    (∃ a b l m, p = internalSetAnd a b ∧
      ⟨⟨n,a⟩ₖ,l⟩ₖ ∈ C ∧ ⟨⟨n,b⟩ₖ,m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a b l m, p = internalSetOr a b ∧
      ⟨⟨n,a⟩ₖ,l⟩ₖ ∈ C ∧ ⟨⟨n,b⟩ₖ,m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a, p = internalSetAll a ∧ ⟨⟨succ n,a⟩ₖ,k⟩ₖ ∈ C) ∨
    (∃ a, p = internalSetExs a ∧ ⟨⟨succ n,a⟩ₖ,k⟩ₖ ∈ C))

instance internalSetLeastFreeBoundCertificateClause.definable :
    ℒₛₑₜ-relation₄[V] internalSetLeastFreeBoundCertificateClause := by
  unfold internalSetLeastFreeBoundCertificateClause
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.or
  · definability
  apply Language.Definable.or
  · definability
  apply Language.Definable.or
  · definability
  apply Language.Definable.or
  · definability
  apply Language.Definable.or
  · definability
  apply Language.Definable.or
  · definability
  apply Language.Definable.or
  · definability
  · definability

/-- Every actual member is a genuine labeled row satisfying its local
clause. Malformed members are forbidden, not silently ignored. -/
def IsInternalSetLeastFreeBoundCertificate (C : V) : Prop :=
  ∀ z ∈ C, ∃ n p k, z = ⟨⟨n,p⟩ₖ,k⟩ₖ ∧
    internalSetLeastFreeBoundCertificateClause C n p k

instance IsInternalSetLeastFreeBoundCertificate.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetLeastFreeBoundCertificate := by
  unfold IsInternalSetLeastFreeBoundCertificate
  definability

/-- Enlarging the set of child obligations preserves each local clause. -/
theorem internalSetLeastFreeBoundCertificateClause_mono {C D n p k : V}
    (hCD : C ⊆ D) (h : internalSetLeastFreeBoundCertificateClause C n p k) :
    internalSetLeastFreeBoundCertificateClause D n p k := by
  obtain ⟨hn,hk,h⟩ := h
  refine ⟨hn,hk,?_⟩
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a,b,l,m,he,ha,hb,hk⟩ := h
    right; right; right; right; left
    exact ⟨a,b,l,m,he,hCD _ ha,hCD _ hb,hk⟩
  · obtain ⟨a,b,l,m,he,ha,hb,hk⟩ := h
    right; right; right; right; right; left
    exact ⟨a,b,l,m,he,hCD _ ha,hCD _ hb,hk⟩
  · obtain ⟨a,he,ha⟩ := h
    right; right; right; right; right; right; left
    exact ⟨a,he,hCD _ ha⟩
  · obtain ⟨a,he,ha⟩ := h
    right; right; right; right; right; right; right
    exact ⟨a,he,hCD _ ha⟩

/-- Lookup recovers the clause for the actual labels in a requested row. -/
theorem IsInternalSetLeastFreeBoundCertificate.clause {C n p k : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C) (h : ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C) :
    internalSetLeastFreeBoundCertificateClause C n p k := by
  obtain ⟨n',p',k',he,hClause⟩ := hC _ h
  obtain ⟨hPair,hLabel⟩ := kpair_inj he
  obtain ⟨hContext,hCode⟩ := kpair_inj hPair
  subst n'; subst p'; subst k'
  exact hClause

theorem IsInternalSetLeastFreeBoundCertificate.empty :
    IsInternalSetLeastFreeBoundCertificate (∅ : V) := by
  intro z hz
  exact (not_mem_empty hz).elim

theorem IsInternalSetLeastFreeBoundCertificate.union {C D : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hD : IsInternalSetLeastFreeBoundCertificate D) :
    IsInternalSetLeastFreeBoundCertificate (C ∪ D) := by
  intro z hz
  rcases mem_union_iff.mp hz with hz | hz
  · obtain ⟨n,p,k,he,hClause⟩ := hC z hz
    exact ⟨n,p,k,he,internalSetLeastFreeBoundCertificateClause_mono
      (subset_union_left C D) hClause⟩
  · obtain ⟨n,p,k,he,hClause⟩ := hD z hz
    exact ⟨n,p,k,he,internalSetLeastFreeBoundCertificateClause_mono
      (subset_union_right C D) hClause⟩

theorem IsInternalSetLeastFreeBoundCertificate.insert {C n p k : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hClause : internalSetLeastFreeBoundCertificateClause C n p k) :
    IsInternalSetLeastFreeBoundCertificate (insert ⟨⟨n,p⟩ₖ,k⟩ₖ C) := by
  have hSub : C ⊆ SetTheory.insert ⟨⟨n,p⟩ₖ,k⟩ₖ C :=
    fun z hz ↦ mem_insert.mpr (Or.inr hz)
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨n,p,k,rfl,internalSetLeastFreeBoundCertificateClause_mono hSub hClause⟩
  · obtain ⟨n',p',k',he,hClause⟩ := hC z hz
    exact ⟨n',p',k',he,internalSetLeastFreeBoundCertificateClause_mono hSub hClause⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Definable native rank induction establishes exact minimality, even
for an externally ill-founded model and an arbitrary certificate set. -/
theorem IsInternalSetLeastFreeBoundCertificate.sound {C n p k : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C) (hp : ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C) :
    IsInternalSetLeastFreeBound n p k := by
  have hAll : ∀ p : V, True → ∀ n k, ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C →
      IsInternalSetLeastFreeBound n p k := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n k, ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C → IsInternalSetLeastFreeBound n p k)
      (by definability)
    intro p _ ih n k hp
    obtain ⟨hn,_hk,h⟩ := hC.clause hp
    rcases h with h | h | h | h | h | h | h | h
    · obtain ⟨r,t,u,a,b,rfl,hr,ht,hu,rfl⟩ := h
      exact IsInternalSetLeastFreeBound.rel hr ht hu
    · obtain ⟨r,t,u,a,b,rfl,hr,ht,hu,rfl⟩ := h
      exact IsInternalSetLeastFreeBound.nrel hr ht hu
    · obtain ⟨rfl,rfl⟩ := h
      exact IsInternalSetLeastFreeBound.verum hn
    · obtain ⟨rfl,rfl⟩ := h
      exact IsInternalSetLeastFreeBound.falsum hn
    · obtain ⟨a,b,l,m,rfl,ha,hb,rfl⟩ := h
      exact (ih a trivial (rank_lt_internalSetAnd_left a b) n l ha).and
        (ih b trivial (rank_lt_internalSetAnd_right a b) n m hb)
    · obtain ⟨a,b,l,m,rfl,ha,hb,rfl⟩ := h
      exact (ih a trivial (rank_lt_internalSetOr_left a b) n l ha).or
        (ih b trivial (rank_lt_internalSetOr_right a b) n m hb)
    · obtain ⟨a,rfl,ha⟩ := h
      exact (ih a trivial (rank_lt_internalSetAll a) (succ n) k ha).all hn
    · obtain ⟨a,rfl,ha⟩ := h
      exact (ih a trivial (rank_lt_internalSetExs a) (succ n) k ha).exs hn
  exact hAll p trivial n k hp

private def HasHFInternalSetLeastFreeBoundCertificate (n p : V) : Prop :=
  ∃ k, IsInternalSetLeastFreeBound n p k ∧
    ∃ C ∈ cumulativeHierarchy (ω : V),
      IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C

private instance HasHFInternalSetLeastFreeBoundCertificate.definable :
    ℒₛₑₜ-relation[V] (HasHFInternalSetLeastFreeBoundCertificate (V := V)) := by
  unfold HasHFInternalSetLeastFreeBoundCertificate
  definability

private theorem hasHFLeastCertificate_insert {C n p k : V}
    (hCHF : C ∈ cumulativeHierarchy (ω : V))
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hLeast : IsInternalSetLeastFreeBound n p k)
    (hClause : internalSetLeastFreeBoundCertificateClause C n p k) :
    HasHFInternalSetLeastFreeBoundCertificate n p := by
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hClause.1
  have hkHF := mem_cumulativeHierarchy_omega_of_mem_omega hLeast.1
  have hpω := hLeast.2.1.mono_free (IsOrdinal.ω.transitive k hLeast.1)
  have hpHF := hpω.mem_cumulativeHierarchy_omega
  have hRowHF := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF hpHF) hkHF
  exact ⟨k,hLeast,SetTheory.insert ⟨⟨n,p⟩ₖ,k⟩ₖ C,
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hRowHF hCHF,
    hC.insert hClause,mem_insert.mpr (Or.inl rfl)⟩

/-- Native formula induction constructs one genuinely labeled HF
certificate. Combining two child certificates uses native union; no
enumeration of a possibly nonstandard formula or choice is involved. -/
theorem IsInternalSetFormula.exists_hf_leastFreeBound_certificate {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃ k, IsInternalSetLeastFreeBound n p k ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C := by
  change HasHFInternalSetLeastFreeBoundCertificate n p
  refine IsInternalSetFormula.induction
    (HasHFInternalSetLeastFreeBoundCertificate (V := V))
    HasHFInternalSetLeastFreeBoundCertificate.definable
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    obtain ⟨a,ha,_⟩ := ht.existsUnique_leastFreeBound
    obtain ⟨b,hb,_⟩ := hu.existsUnique_leastFreeBound
    have hLeast := IsInternalSetLeastFreeBound.rel hr ha hb
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn,hLeast.1,Or.inl ⟨r,t,u,a,b,rfl,hr,ha,hb,rfl⟩⟩
  · intro n r t u hn hr ht hu
    obtain ⟨a,ha,_⟩ := ht.existsUnique_leastFreeBound
    obtain ⟨b,hb,_⟩ := hu.existsUnique_leastFreeBound
    have hLeast := IsInternalSetLeastFreeBound.nrel hr ha hb
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn,hLeast.1,Or.inr (Or.inl ⟨r,t,u,a,b,rfl,hr,ha,hb,rfl⟩)⟩
  · intro n hn
    have hLeast := IsInternalSetLeastFreeBound.verum hn
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn,zero_mem_ω,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  · intro n hn
    have hLeast := IsInternalSetLeastFreeBound.falsum hn
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn,zero_mem_ω,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
  · intro n p q hp _hq ihp ihq
    obtain ⟨a,ha,C,hCHF,hC,hpa⟩ := ihp
    obtain ⟨b,hb,D,hDHF,hD,hqb⟩ := ihq
    have hLeast := ha.and hb
    apply hasHFLeastCertificate_insert
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCHF hDHF) (hC.union hD) hLeast
    refine ⟨hp.context_mem_omega,hLeast.1,?_⟩
    right; right; right; right; left
    exact ⟨p,q,a,b,rfl,mem_union_iff.mpr (Or.inl hpa),
      mem_union_iff.mpr (Or.inr hqb),rfl⟩
  · intro n p q hp _hq ihp ihq
    obtain ⟨a,ha,C,hCHF,hC,hpa⟩ := ihp
    obtain ⟨b,hb,D,hDHF,hD,hqb⟩ := ihq
    have hLeast := ha.or hb
    apply hasHFLeastCertificate_insert
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCHF hDHF) (hC.union hD) hLeast
    refine ⟨hp.context_mem_omega,hLeast.1,?_⟩
    right; right; right; right; right; left
    exact ⟨p,q,a,b,rfl,mem_union_iff.mpr (Or.inl hpa),
      mem_union_iff.mpr (Or.inr hqb),rfl⟩
  · intro n p hn _hp ih
    obtain ⟨k,hLeast,C,hCHF,hC,hRow⟩ := ih
    apply hasHFLeastCertificate_insert hCHF hC (hLeast.all hn)
    refine ⟨hn,hLeast.1,?_⟩
    right; right; right; right; right; right; left
    exact ⟨p,rfl,hRow⟩
  · intro n p hn _hp ih
    obtain ⟨k,hLeast,C,hCHF,hC,hRow⟩ := ih
    apply hasHFLeastCertificate_insert hCHF hC (hLeast.exs hn)
    refine ⟨hn,hLeast.1,?_⟩
    right; right; right; right; right; right; right
    exact ⟨p,rfl,hRow⟩

/-- Completeness for the requested exact native label follows from
uniqueness of least free bounds, not a separately chosen traversal. -/
theorem IsInternalSetLeastFreeBound.exists_hf_certificate {n p k : V}
    (hp : IsInternalSetLeastFreeBound n p k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C := by
  have hpω := hp.2.1.mono_free (IsOrdinal.ω.transitive k hp.1)
  obtain ⟨l,hl,C,hCHF,hC,hRow⟩ := hpω.exists_hf_leastFreeBound_certificate
  have hkl : k = l := hp.unique hl
  exact ⟨C,hCHF,hC,hkl ▸ hRow⟩

/-- Exact least bounds are equivalent to native HF certificate existence. -/
theorem isInternalSetLeastFreeBound_iff_hf_certificate {n p k : V} :
    IsInternalSetLeastFreeBound n p k ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n,p⟩ₖ,k⟩ₖ ∈ C :=
  ⟨IsInternalSetLeastFreeBound.exists_hf_certificate,
    fun ⟨_C,_hCHF,hC,hRow⟩ ↦ hC.sound hRow⟩

end LO.FirstOrder.SetTheory
