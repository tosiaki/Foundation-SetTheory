module

public import Foundation.FirstOrder.SetTheory.LocalRecursionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxHFCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The two immediate components of an actual Kuratowski pair. Nonpair
raw inputs have no children. This relation is not a syntax recognizer. -/
def internalSetPairChild.dfn : Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ a b, !kpair.dfn p a b ∧ (q = a ∨ q = b)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def internalSetPairChild (q p : V) : Prop :=
  ∃ a b, p = ⟨a,b⟩ₖ ∧ (q = a ∨ q = b)

instance internalSetPairChild.defined :
    ℒₛₑₜ-relation[V] internalSetPairChild via internalSetPairChild.dfn :=
  ⟨fun v ↦ by simp [internalSetPairChild.dfn, internalSetPairChild]⟩

instance internalSetPairChild.definable : ℒₛₑₜ-relation[V] internalSetPairChild :=
  internalSetPairChild.defined.to_definable

@[simp] theorem internalSetPairChild_kpair_left (a b : V) :
    internalSetPairChild a ⟨a,b⟩ₖ := ⟨a,b,rfl,Or.inl rfl⟩

@[simp] theorem internalSetPairChild_kpair_right (a b : V) :
    internalSetPairChild b ⟨a,b⟩ₖ := ⟨a,b,rfl,Or.inr rfl⟩

@[simp] theorem internalSetPairChild_kpair_iff {q a b : V} :
    internalSetPairChild q ⟨a,b⟩ₖ ↔ q = a ∨ q = b := by
  constructor
  · rintro ⟨x,y,h,hq⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp h
    exact hq
  · intro h
    exact ⟨a,b,rfl,h⟩

theorem not_internalSetPairChild_of_not_pair {q p : V} (hp : ¬ IsKPair p) :
    ¬ internalSetPairChild q p := by
  rintro ⟨a,b,hpab,_⟩
  exact hp ⟨a,b,hpab⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetPairChild_rank_lt {q p : V} (h : internalSetPairChild q p) :
    rank q ∈ rank p := by
  obtain ⟨a,b,rfl,h⟩ := h
  rcases h with hqa | hqb
  · rw [hqa]
    exact rank_lt_kpair_left a b
  · rw [hqb]
    exact rank_lt_kpair_right a b

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The decoder step inspects history only at its actual pair children.
The histories are arbitrary raw sets; functionhood is not required. -/
theorem internalSetHFDecodeStep_local {p h₁ h₂ : V}
    (hAgree : ∀ q, internalSetPairChild q p → h₁ ‘ q = h₂ ‘ q) :
    internalSetHFDecodeStep p h₁ = internalSetHFDecodeStep p h₂ := by
  classical
  by_cases hp : IsKPair p
  · obtain ⟨a,b,rfl⟩ := hp
    simp only [internalSetHFDecodeStep, isKPair_kpair, if_true,
      kpair.π₁_kpair, kpair.π₂_kpair]
    rw [hAgree a (internalSetPairChild_kpair_left a b),
      hAgree b (internalSetPairChild_kpair_right a b)]
  · simp [internalSetHFDecodeStep, hp]

/-- The insertion-name compiler has the same local dependency relation,
including the unchanged empty-name default on every nonpair raw input. -/
theorem internalSetHFNameStep_local {p h₁ h₂ : V}
    (hAgree : ∀ q, internalSetPairChild q p → h₁ ‘ q = h₂ ‘ q) :
    internalSetHFNameStep p h₁ = internalSetHFNameStep p h₂ := by
  classical
  by_cases hp : IsKPair p
  · obtain ⟨a,b,rfl⟩ := hp
    simp only [internalSetHFNameStep, isKPair_kpair, if_true,
      kpair.π₁_kpair, kpair.π₂_kpair]
    rw [hAgree a (internalSetPairChild_kpair_left a b),
      hAgree b (internalSetPairChild_kpair_right a b)]
  · simp [internalSetHFNameStep, hp]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetHFDecodeStep_isPredecessorLocal :
    IsPredecessorLocal internalSetPairChild (internalSetHFDecodeStep : V → V → V) := by
  intro p f g _ _ hAgree
  exact internalSetHFDecodeStep_local hAgree

theorem internalSetHFNameStep_isPredecessorLocal :
    IsPredecessorLocal internalSetPairChild (internalSetHFNameStep : V → V → V) := by
  intro p f g _ _ hAgree
  exact internalSetHFNameStep_local hAgree

/-- At HF inputs an HF local graph suffices: its domain need only be
closed under the two actual pair children, not all lower-rank sets. -/
theorem exists_hf_internalSetHFDecode_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V),
      IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep f ∧
      ⟨p,internalSetHFDecode p⟩ₖ ∈ f :=
  exists_hf_localRecursionGraph_of_values internalSetPairChild internalSetHFDecodeStep
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFDecodeStep_isPredecessorLocal internalSetHFDecodeStep.definable
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFDecode_eq_iff_hf_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFDecode p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep f ∧ ⟨p,y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf_local internalSetPairChild internalSetPairChild.definable
    internalSetHFDecodeStep internalSetHFDecodeStep.definable
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFDecodeStep_isPredecessorLocal
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp y

/-- This bridges the original fixed graph to a rank-free local graph
predicate. It does not yet assert membership-bounded syntax. -/
theorem eval_internalSetHFDecode_dfn_iff_hf_local_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetHFDecode.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep f ∧ ⟨p,y⟩ₖ ∈ f := by
  simpa using internalSetHFDecode_eq_iff_hf_local_certificate hp y

theorem exists_hf_internalSetHFName_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V),
      IsLocalRecursionGraph internalSetPairChild internalSetHFNameStep f ∧
      ⟨p,internalSetHFName p⟩ₖ ∈ f :=
  exists_hf_localRecursionGraph_of_values internalSetPairChild internalSetHFNameStep
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFNameStep_isPredecessorLocal internalSetHFNameStep.definable
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFName_eq_iff_hf_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFName p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFNameStep f ∧ ⟨p,y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf_local internalSetPairChild internalSetPairChild.definable
    internalSetHFNameStep internalSetHFNameStep.definable
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFNameStep_isPredecessorLocal
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp y

theorem eval_internalSetHFName_dfn_iff_hf_local_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetHFName.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFNameStep f ∧ ⟨p,y⟩ₖ ∈ f := by
  simpa using internalSetHFName_eq_iff_hf_local_certificate hp y

end LO.FirstOrder.SetTheory
