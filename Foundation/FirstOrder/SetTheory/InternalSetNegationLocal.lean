module

public import Foundation.FirstOrder.SetTheory.LocalRecursionOnSupport
public import Foundation.FirstOrder.SetTheory.InternalSetNegationHF

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Actual recursive reads of the totalized negation step. This relation
does not test formula grammar or hereditary finiteness. Its fixed formula
is not asserted to be membership-bounded. -/
def internalSetNegChild.dfn : Semisentence ℒₛₑₜ 2 := f“q p.
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 4).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 5).name))) ∧
    (q = !kpair.π₁.dfn (!kpair.π₂.dfn p) ∨ q = !kpair.π₂.dfn (!kpair.π₂.dfn p))) ∨
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 6).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 7).name))) ∧ q = !kpair.π₂.dfn p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def internalSetNegChild (q p : V) : Prop :=
  ((kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)) ∧
    (q = kpair.π₁ (kpair.π₂ p) ∨ q = kpair.π₂ (kpair.π₂ p))) ∨
  ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) ∧ q = kpair.π₂ p)

instance internalSetNegChild.defined :
    ℒₛₑₜ-relation[V] internalSetNegChild via internalSetNegChild.dfn :=
  ⟨fun v ↦ by simp [internalSetNegChild.dfn, internalSetNegChild]⟩

instance internalSetNegChild.definable : ℒₛₑₜ-relation[V] internalSetNegChild :=
  internalSetNegChild.defined.to_definable

/-- Locality holds on arbitrary raw histories, including malformed ones.
Rank decrease is a separate property, established below only on HF nodes. -/
theorem internalSetNegStep_local {p h₁ h₂ : V}
    (hAgree : ∀ q, internalSetNegChild q p → h₁ ‘ q = h₂ ‘ q) :
    internalSetNegStep p h₁ = internalSetNegStep p h₂ := by
  classical
  unfold internalSetNegStep
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  · rw [hAgree _ (Or.inl ⟨Or.inl h4,Or.inl rfl⟩),
      hAgree _ (Or.inl ⟨Or.inl h4,Or.inr rfl⟩)]
  · rw [hAgree _ (Or.inl ⟨Or.inr h5,Or.inl rfl⟩),
      hAgree _ (Or.inl ⟨Or.inr h5,Or.inr rfl⟩)]
  · rw [hAgree _ (Or.inr ⟨Or.inl h6,rfl⟩)]
  · rw [hAgree _ (Or.inr ⟨Or.inr h7,rfl⟩)]

theorem internalSetNegStep_isPredecessorLocal :
    IsPredecessorLocal internalSetNegChild (internalSetNegStep : V → V → V) := by
  intro p f g _hf _hg hAgree
  exact internalSetNegStep_local hAgree

variable [V ⊧ₘ* 𝗭𝗙]

/-- Raw total projections do not increase rank. Equality can occur at
infinite limit ranks, so this is deliberately not a strict bound. -/
theorem rank_kpair_fst_subset (p : V) : rank (kpair.π₁ p) ⊆ rank p := by
  have hOrd : IsOrdinal (succ (rank p)) := (rank_isOrdinal p).succ
  have hMem := rank_mem_of_mem_cumulativeHierarchy hOrd
    (hOrd.kpair_fst_mem_cumulativeHierarchy (mem_cumulativeHierarchy_succ_rank p))
  rcases mem_succ_iff.mp hMem with he | hlt
  · rw [he]
  · exact (rank_isOrdinal p).transitive _ hlt

theorem rank_kpair_snd_subset (p : V) : rank (kpair.π₂ p) ⊆ rank p := by
  have hOrd : IsOrdinal (succ (rank p)) := (rank_isOrdinal p).succ
  have hMem := rank_mem_of_mem_cumulativeHierarchy hOrd
    (hOrd.kpair_snd_mem_cumulativeHierarchy (mem_cumulativeHierarchy_succ_rank p))
  rcases mem_succ_iff.mp hMem with he | hlt
  · rw [he]
  · exact (rank_isOrdinal p).transitive _ hlt

private theorem exists_succ_rank_of_hf_ne_empty {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    ∃ n ∈ (ω : V), rank p = succ n := by
  rcases mem_ω_eq_zero_or_eq_succ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) with hZero | hSucc
  · have hSub := subset_cumulativeHierarchy_rank p
    rw [hZero,cumulativeHierarchy_zero] at hSub
    exact (h0 (subset_empty_iff_eq_empty.mp hSub)).elim
  · exact hSucc

private theorem rank_sUnion_lt_of_subset_union_at_successor_rank {p n S : V}
    (hn : IsOrdinal n) (hRank : rank p = succ n) (hS : S ⊆ ⋃ˢ p) :
    rank (⋃ˢ S) ∈ rank p := by
  have hSupport : p ⊆ ℘ (cumulativeHierarchy n) := by
    simpa only [hRank,cumulativeHierarchy_succ hn] using subset_cumulativeHierarchy_rank p
  have hUnion : ⋃ˢ p ⊆ cumulativeHierarchy n := by
    intro z hz
    obtain ⟨u,hu,hzu⟩ := mem_sUnion_iff.mp hz
    exact mem_power_iff.mp (hSupport u hu) z hzu
  apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
  rw [hRank,cumulativeHierarchy_succ hn]
  apply mem_power_iff.mpr
  intro z hz
  obtain ⟨u,hu,hzu⟩ := mem_sUnion_iff.mp hz
  exact (cumulativeHierarchy_isTransitive hn).transitive u (hUnion u (hS u hu)) z hzu

/-- Every nonempty native HF set has successor rank, so even its total
raw projections have strictly smaller rank. No pair grammar is assumed. -/
theorem rank_kpair_fst_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₁ p) ∈ rank p := by
  obtain ⟨n,hn,hRank⟩ := exists_succ_rank_of_hf_ne_empty hp h0
  unfold kpair.π₁
  exact rank_sUnion_lt_of_subset_union_at_successor_rank (IsOrdinal.nat hn) hRank
    (show ⋂ˢ p ⊆ ⋃ˢ p from sep_subset)

theorem rank_kpair_snd_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₂ p) ∈ rank p := by
  obtain ⟨n,hn,hRank⟩ := exists_succ_rank_of_hf_ne_empty hp h0
  unfold kpair.π₂
  exact rank_sUnion_lt_of_subset_union_at_successor_rank (IsOrdinal.nat hn) hRank sep_subset

/-- A malformed payload may be empty. Stage closure still bounds its
nested projections strictly below the original nonempty HF input. -/
theorem rank_kpair_fst_snd_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₁ (kpair.π₂ p)) ∈ rank p := by
  apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
  exact (rank_isOrdinal p).kpair_fst_mem_cumulativeHierarchy
    ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (rank_kpair_snd_lt_of_hf hp h0))

theorem rank_kpair_snd_snd_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₂ (kpair.π₂ p)) ∈ rank p := by
  apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
  exact (rank_isOrdinal p).kpair_snd_mem_cumulativeHierarchy
    ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (rank_kpair_snd_lt_of_hf hp h0))

/-- Raw negation dependencies decrease rank at HF nodes only. There is
no assertion of this property on arbitrary infinite raw inputs. -/
theorem internalSetNegChild_rank_lt_of_hf {q p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hChild : internalSetNegChild q p) :
    rank q ∈ rank p := by
  have h0 : p ≠ ∅ := by
    intro he
    rw [he] at hChild
    have hTag : kpair.π₁ (∅ : V) = (0 : V) := by simp [kpair.π₁,zero_def]
    simp [internalSetNegChild,hTag] at hChild
  rcases hChild with ⟨_hTag,hq⟩ | ⟨_hTag,rfl⟩
  · rcases hq with rfl | rfl
    · exact rank_kpair_fst_snd_lt_of_hf hp h0
    · exact rank_kpair_snd_snd_lt_of_hf hp h0
  · exact rank_kpair_snd_lt_of_hf hp h0

end LO.FirstOrder.SetTheory
