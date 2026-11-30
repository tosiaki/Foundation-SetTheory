module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedElimination
public import Foundation.FirstOrder.SetTheory.InternalSetNegationLocal

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The requested formula/depth reads of guarded hole elimination.
A guarded quantifier reads only the right-hand body inside its guard,
not the guard itself. This fixed formula is not claimed bounded. -/
def internalSetGuardedEliminationRead.dfn : Semisentence ℒₛₑₜ 4 := f“q l p d.
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 4).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 5).name))) ∧
    (q = !kpair.π₁.dfn (!kpair.π₂.dfn p) ∨
      q = !kpair.π₂.dfn (!kpair.π₂.dfn p)) ∧ l = d) ∨
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 6).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 7).name))) ∧
    q = !kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn p)) ∧ l = !succ.dfn d)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Raw recursive reads, with no syntax or finiteness test inserted.
Total projections also give the specified reads on malformed inputs. -/
def internalSetGuardedEliminationRead (q l p d : V) : Prop :=
  ((kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)) ∧
    (q = kpair.π₁ (kpair.π₂ p) ∨ q = kpair.π₂ (kpair.π₂ p)) ∧ l = d) ∨
  ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) ∧
    q = kpair.π₂ (kpair.π₂ (kpair.π₂ p)) ∧ l = succ d)

instance internalSetGuardedEliminationRead.defined :
    ℒₛₑₜ-relation₄[V] internalSetGuardedEliminationRead via internalSetGuardedEliminationRead.dfn :=
  ⟨fun v ↦ by simp [internalSetGuardedEliminationRead.dfn, internalSetGuardedEliminationRead]⟩

instance internalSetGuardedEliminationRead.definable :
    ℒₛₑₜ-relation₄[V] internalSetGuardedEliminationRead :=
  internalSetGuardedEliminationRead.defined.to_definable

variable [V ⊧ₘ* 𝗭𝗙]

/-- Recursive reads decrease the formula rank, even for malformed HF
nodes. There is no claim about the rank of the packed formula/depth pair. -/
theorem internalSetGuardedEliminationRead_rank_lt_of_hf {q l p d : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetGuardedEliminationRead q l p d) : rank q ∈ rank p := by
  have h0 : p ≠ ∅ := by
    intro he
    rw [he] at hRead
    have hTag : kpair.π₁ (∅ : V) = (0 : V) := by simp [kpair.π₁,zero_def]
    simp [internalSetGuardedEliminationRead,hTag] at hRead
  rcases hRead with ⟨_,hChild,_⟩ | ⟨_,rfl,_⟩
  · rcases hChild with rfl | rfl
    · exact rank_kpair_fst_snd_lt_of_hf hp h0
    · exact rank_kpair_snd_snd_lt_of_hf hp h0
  · apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
    exact (rank_isOrdinal p).kpair_snd_mem_cumulativeHierarchy
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr
        (rank_kpair_snd_snd_lt_of_hf hp h0))

/-- Only the actual requested child/depth pairs matter to the step.
The seed and both histories remain arbitrary raw sets. -/
theorem internalSetGuardedEliminationStepAt_local (E : V → V → V → V → V)
    {s p h₁ h₂ d : V}
    (hAgree : ∀ q l, internalSetGuardedEliminationRead q l p d →
      (h₁ ‘ q) ‘ l = (h₂ ‘ q) ‘ l) :
    internalSetGuardedEliminationStepAt E s p h₁ d =
      internalSetGuardedEliminationStepAt E s p h₂ d := by
  classical
  unfold internalSetGuardedEliminationStepAt
  by_cases h0 : kpair.π₁ p = (0 : V)
  · simp only [if_pos h0]
  simp only [if_neg h0]
  by_cases h1 : kpair.π₁ p = (1 : V)
  · simp only [if_pos h1]
  simp only [if_neg h1]
  by_cases h2 : kpair.π₁ p = (2 : V)
  · simp only [if_pos h2]
  simp only [if_neg h2]
  by_cases h3 : kpair.π₁ p = (3 : V)
  · simp only [if_pos h3]
  simp only [if_neg h3]
  by_cases h4 : kpair.π₁ p = (4 : V)
  · simp only [if_pos h4]
    rw [hAgree _ _ (Or.inl ⟨Or.inl h4,Or.inl rfl,rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inl h4,Or.inr rfl,rfl⟩)]
  simp only [if_neg h4]
  by_cases h5 : kpair.π₁ p = (5 : V)
  · simp only [if_pos h5]
    rw [hAgree _ _ (Or.inl ⟨Or.inr h5,Or.inl rfl,rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inr h5,Or.inr rfl,rfl⟩)]
  simp only [if_neg h5]
  by_cases h6 : kpair.π₁ p = (6 : V)
  · simp only [if_pos h6]
    rw [hAgree _ _ (Or.inr ⟨Or.inl h6,rfl,rfl⟩)]
  simp only [if_neg h6]
  by_cases h7 : kpair.π₁ p = (7 : V)
  · simp only [if_pos h7]
    rw [hAgree _ _ (Or.inr ⟨Or.inr h7,rfl,rfl⟩)]
  simp only [if_neg h7]


/-- A requested pair domain consists of HF formula nodes and native
natural depths, and contains every actual child/depth read. It need not
be a product: quantifiers may increase the second coordinate. -/
def IsInternalSetGuardedEliminationDependencyDomain (D : V) : Prop :=
  D ⊆ (cumulativeHierarchy (ω : V) ×ˢ (ω : V)) ∧
    ∀ p k, ⟨p,k⟩ₖ ∈ D → ∀ q l, internalSetGuardedEliminationRead q l p k → ⟨q,l⟩ₖ ∈ D

instance IsInternalSetGuardedEliminationDependencyDomain.definable :
    ℒₛₑₜ-predicate[V] (IsInternalSetGuardedEliminationDependencyDomain : V → Prop) := by
  unfold IsInternalSetGuardedEliminationDependencyDomain
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetGuardedEliminationDependencyDomain.empty :
    IsInternalSetGuardedEliminationDependencyDomain (∅ : V) := by
  constructor
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro p k hpk
    exact (not_mem_empty hpk).elim

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetGuardedEliminationDependencyDomain.union {D E : V}
    (hD : IsInternalSetGuardedEliminationDependencyDomain D)
    (hE : IsInternalSetGuardedEliminationDependencyDomain E) :
    IsInternalSetGuardedEliminationDependencyDomain (D ∪ E) := by
  constructor
  · intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact hD.1 x hx
    · exact hE.1 x hx
  · intro p k hpk q l hRead
    rcases mem_union_iff.mp hpk with hpk | hpk
    · exact mem_union_iff.mpr (Or.inl (hD.2 p k hpk q l hRead))
    · exact mem_union_iff.mpr (Or.inr (hE.2 p k hpk q l hRead))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetGuardedEliminationDependencyDomain.insert {D p k : V}
    (hD : IsInternalSetGuardedEliminationDependencyDomain D)
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hReads : ∀ q l, internalSetGuardedEliminationRead q l p k → ⟨q,l⟩ₖ ∈ D) :
    IsInternalSetGuardedEliminationDependencyDomain (insert ⟨p,k⟩ₖ D) := by
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact kpair_mem_iff.mpr ⟨hp,hk⟩
    · exact hD.1 x hx
  · intro q l hql u v hRead
    rcases mem_insert.mp hql with hEq | hql
    · obtain ⟨rfl,rfl⟩ := kpair_inj hEq
      exact mem_insert.mpr (Or.inr (hReads u v hRead))
    · exact mem_insert.mpr (Or.inr (hD.2 q l hql u v hRead))

/-- Every requested native finite computation has an HF dependency-closed
pair domain. Native rank induction combines only the one or two actual
child domains. No uniform depth table, external enumeration, or choice
of a family of certificates is used. -/
theorem exists_hf_internalSetGuardedEliminationDependencyDomain {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨p,k⟩ₖ ∈ D := by
  have hAll : ∀ p : V, True → p ∈ cumulativeHierarchy (ω : V) →
      ∀ k ∈ (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
        IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨p,k⟩ₖ ∈ D := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V) → ∀ k ∈ (ω : V),
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨p,k⟩ₖ ∈ D) (by definability)
    intro p _ ih hp k hk
    have hRoot : ⟨p,k⟩ₖ ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hk)
    have hAdjoin (D : V) (hD : D ∈ cumulativeHierarchy (ω : V))
        (hDom : IsInternalSetGuardedEliminationDependencyDomain D)
        (hReads : ∀ q l, internalSetGuardedEliminationRead q l p k → ⟨q,l⟩ₖ ∈ D) :
        ∃ E ∈ cumulativeHierarchy (ω : V),
          IsInternalSetGuardedEliminationDependencyDomain E ∧ ⟨p,k⟩ₖ ∈ E :=
      ⟨insert ⟨p,k⟩ₖ D,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hRoot hD,
        hDom.insert hp hk hReads,mem_insert.mpr (Or.inl rfl)⟩
    have hChild (q l : V) (hRead : internalSetGuardedEliminationRead q l p k) :
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨q,l⟩ₖ ∈ D := by
      have hRank := internalSetGuardedEliminationRead_rank_lt_of_hf hp hRead
      have hq : q ∈ cumulativeHierarchy (ω : V) :=
        (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr
          (IsOrdinal.ω.transitive _ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) _ hRank)
      have hl : l ∈ (ω : V) := by
        rcases hRead with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
        · exact hk
        · exact ω_succ_closed hk
      exact ih q trivial hRank hq l hl
    classical
    by_cases hBinary : kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)
    · obtain ⟨D,hD,hDom,hLeft⟩ := hChild _ k (Or.inl ⟨hBinary,Or.inl rfl,rfl⟩)
      obtain ⟨E,hE,hEom,hRight⟩ := hChild _ k (Or.inl ⟨hBinary,Or.inr rfl,rfl⟩)
      apply hAdjoin (D ∪ E) (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hD hE)
        (hDom.union hEom)
      intro q l hRead
      rcases hRead with ⟨_,hTarget,rfl⟩ | ⟨hTag,_,_⟩
      · rcases hTarget with rfl | rfl
        · exact mem_union_iff.mpr (Or.inl hLeft)
        · exact mem_union_iff.mpr (Or.inr hRight)
      · rcases hBinary with h4 | h5 <;> rcases hTag with h6 | h7 <;>
          simp_all
    · by_cases hUnary : kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)
      · obtain ⟨D,hD,hDom,hChildMem⟩ := hChild _ (succ k) (Or.inr ⟨hUnary,rfl,rfl⟩)
        apply hAdjoin D hD hDom
        intro q l hRead
        rcases hRead with ⟨hTag,_,_⟩ | ⟨_,rfl,rfl⟩
        · exact (hBinary hTag).elim
        · exact hChildMem
      · apply hAdjoin ∅ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
          IsInternalSetGuardedEliminationDependencyDomain.empty
        intro q l hRead
        rcases hRead with ⟨hTag,_,_⟩ | ⟨hTag,_,_⟩
        · exact (hBinary hTag).elim
        · exact (hUnary hTag).elim
  exact hAll p trivial hp k hk


variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The native recursion table is a genuine total function on omega,
without any syntax or seed premise. -/
theorem internalSetGuardedEliminationTable_isFunction (s p : V) :
    IsFunction (internalSetGuardedEliminationTable E s p) := by
  rw [internalSetGuardedEliminationTable_eq,internalSetGuardedEliminationStep]
  infer_instance

theorem internalSetGuardedEliminationTable_domain (s p : V) :
    domain (internalSetGuardedEliminationTable E s p) = (ω : V) := by
  rw [internalSetGuardedEliminationTable_eq,internalSetGuardedEliminationStep,
    domain_classFunctionRestriction]

/-- Even HF syntax and seed do not make the complete omega table HF.
Finite production certificates must keep only requested depths. -/
theorem internalSetGuardedEliminationTable_not_mem_cumulativeHierarchy_omega (s p : V) :
    internalSetGuardedEliminationTable E s p ∉ cumulativeHierarchy (ω : V) := by
  intro hTable
  have hDomain := IsOrdinal.ω.domain_mem_cumulativeHierarchy hTable
  rw [internalSetGuardedEliminationTable_domain] at hDomain
  have hRank := rank_mem_omega_of_mem_cumulativeHierarchy_omega hDomain
  rw [rank_ordinal IsOrdinal.ω] at hRank
  exact mem_irrefl (ω : V) hRank

/-- Exact recurrence from an arbitrary sparse raw history that agrees
at the actual reads. Only the source node is HF and the depth natural. -/
theorem internalSetGuardedEliminationPackedAt_eq_of_read_agreement {s p d h : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hAgree : ∀ q l, internalSetGuardedEliminationRead q l p d →
      (h ‘ q) ‘ l = internalSetGuardedEliminationPackedAt E s l q) :
    internalSetGuardedEliminationPackedAt E s d p =
      internalSetGuardedEliminationStepAt E s p h d := by
  refine (internalSetGuardedEliminationPackedAt_eq E hd).trans
    (internalSetGuardedEliminationStepAt_local E ?_)
  intro q l hRead
  have hValue := internalSetGuardedEliminationHistory_value E
    (q := s) (internalSetGuardedEliminationRead_rank_lt_of_hf hp hRead)
  exact (congrArg (fun z : V ↦ z ‘ l) hValue).trans (hAgree q l hRead).symm


end LO.FirstOrder.SetTheory

