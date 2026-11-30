module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationLocal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A raw guarded read from a typed bounded source remains typed in the
same free-name context and its own native binder context. This statement
needs neither a syntax enumerator nor a semantic operation. -/
theorem internalSetGuardedEliminationRead_bounded
    {Y seed p d q l : V}
    (hp : IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p)
    (hd : d ∈ (ω : V)) (hRead : internalSetGuardedEliminationRead q l p d) :
    IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed l) q := by
  rcases hp.cases with h | h | h | h | h | h | h | h
  · obtain ⟨r,z,u,rfl,_hr,_hz,_hu⟩ := h
    simp [internalSetGuardedEliminationRead,internalSetRel] at hRead
  · obtain ⟨r,z,u,rfl,_hr,_hz,_hu⟩ := h
    simp [internalSetGuardedEliminationRead,internalSetNRel] at hRead
  · subst p
    simp [internalSetGuardedEliminationRead,internalSetVerum] at hRead
  · subst p
    simp [internalSetGuardedEliminationRead,internalSetFalsum] at hRead
  · obtain ⟨a,b,rfl,ha,hb⟩ := h
    have h : (q = a ∨ q = b) ∧ l = d := by
      simpa [internalSetGuardedEliminationRead,internalSetAnd] using hRead
    rcases h with ⟨rfl | rfl,rfl⟩
    · exact ha
    · exact hb
  · obtain ⟨a,b,rfl,ha,hb⟩ := h
    have h : (q = a ∨ q = b) ∧ l = d := by
      simpa [internalSetGuardedEliminationRead,internalSetOr] using hRead
    rcases h with ⟨rfl | rfl,rfl⟩
    · exact ha
    · exact hb
  · obtain ⟨u,a,rfl,_hu,ha⟩ := h
    have h : q = a ∧ l = succ d := by
      simpa [internalSetGuardedEliminationRead,internalSetMembershipBall,
        internalSetAll,internalSetOr] using hRead
    obtain ⟨rfl,rfl⟩ := h
    rw [internalSetGuardedEliminationContextAt_succ seed hd]
    exact ha
  · obtain ⟨u,a,rfl,_hu,ha⟩ := h
    have h : q = a ∧ l = succ d := by
      simpa [internalSetGuardedEliminationRead,internalSetMembershipBex,
        internalSetExs,internalSetAnd] using hRead
    obtain ⟨rfl,rfl⟩ := h
    rw [internalSetGuardedEliminationContextAt_succ seed hd]
    exact ha

/-- A sparse requested-pair domain is both raw dependency-closed and
typed at each pair's own native binder context. Y and seed are independent
parameters; the actual compiler specializes them to insert s X and its seed. -/
def IsInternalSetGuardedEliminationTypedDependencyDomain (Y seed D : V) : Prop :=
  IsInternalSetGuardedEliminationDependencyDomain D ∧
    ∀ p d, ⟨p,d⟩ₖ ∈ D →
      IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p

instance IsInternalSetGuardedEliminationTypedDependencyDomain.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetGuardedEliminationTypedDependencyDomain := by
  letI : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  unfold IsInternalSetGuardedEliminationTypedDependencyDomain
  apply Language.Definable.and
  · exact Language.DefinablePred.comp
      (P := IsInternalSetGuardedEliminationDependencyDomain) (.projection 2)
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
        (Language.DefinableFunction₂.comp (F := kpair) (.projection 1) (.projection 0))
        (.projection 4)
    · exact Language.DefinableRel₃.comp (P := IsInternalBoundedFormula) (.projection 2)
        (Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
          (.projection 3) (.projection 0)) (.projection 1)

/-- Deterministic Separation trims a raw domain to exactly its typed
pairs. No new recursion or choice of certificates is involved. -/
noncomputable def internalSetGuardedEliminationTypedDomain (Y seed D : V) : V :=
  {a ∈ D; IsInternalBoundedFormula Y
    (internalSetGuardedEliminationContextAt seed (kpair.π₂ a)) (kpair.π₁ a)}

instance internalSetGuardedEliminationTypedDomain.definable :
    ℒₛₑₜ-function₃[V] internalSetGuardedEliminationTypedDomain := by
  letI : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  have hR : ℒₛₑₜ-relation₄[V] (fun T Y seed D ↦ ∀ a,
      a ∈ T ↔ a ∈ D ∧ IsInternalBoundedFormula Y
        (internalSetGuardedEliminationContextAt seed (kpair.π₂ a)) (kpair.π₁ a)) :=
    Language.Definable.all
      ((Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection 0) (.projection 1)).biconditional
        ((Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection 0) (.projection 4)).and
          (Language.DefinableRel₃.comp (P := IsInternalBoundedFormula) (.projection 2)
            (Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
              (.projection 3) (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 0)))
            (Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 0)))))
  apply hR.of_iff
  intro w
  simp only [mem_ext_iff,internalSetGuardedEliminationTypedDomain,mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetGuardedEliminationTypedDomain_iff
    {Y seed D p d : V} :
    ⟨p,d⟩ₖ ∈ internalSetGuardedEliminationTypedDomain Y seed D ↔
      ⟨p,d⟩ₖ ∈ D ∧
        IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p := by
  simp only [internalSetGuardedEliminationTypedDomain,mem_sep_iff,kpair.π₁_kpair,kpair.π₂_kpair]

theorem internalSetGuardedEliminationTypedDomain_subset (Y seed D : V) :
    internalSetGuardedEliminationTypedDomain Y seed D ⊆ D :=
  sep_subset

/-- Typed read preservation makes the Separation-trimmed domain raw
dependency-closed as well as typed. -/
theorem internalSetGuardedEliminationTypedDomain_isTyped {Y seed D : V}
    (hD : IsInternalSetGuardedEliminationDependencyDomain D) :
    IsInternalSetGuardedEliminationTypedDependencyDomain Y seed
      (internalSetGuardedEliminationTypedDomain Y seed D) := by
  constructor
  · constructor
    · intro a ha
      exact hD.1 a (internalSetGuardedEliminationTypedDomain_subset Y seed D a ha)
    · intro p d hpd q l hRead
      obtain ⟨hpd,hp⟩ := kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mp hpd
      have hd : d ∈ (ω : V) := (kpair_mem_iff.mp (hD.1 _ hpd)).2
      exact kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mpr
        ⟨hD.2 p d hpd q l hRead,internalSetGuardedEliminationRead_bounded hp hd hRead⟩
  · intro p d hpd
    exact (kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mp hpd).2

/-- An actual subset of an actual HF set is HF in ZF. This bound does
not replace HF membership of the domain by pointwise HF membership. -/
theorem internalSetGuardedEliminationTypedDomain_mem_cumulativeHierarchy_omega
    {Y seed D : V} (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationTypedDomain Y seed D ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset hD
    (internalSetGuardedEliminationTypedDomain_subset Y seed D)

/-- A typed root has an actual HF typed dependency domain: first take
the prior raw HF domain, then apply the fixed Separation trim. -/
theorem exists_hf_internalSetGuardedEliminationTypedDependencyDomain
    {Y seed p d : V} (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationTypedDependencyDomain Y seed D ∧ ⟨p,d⟩ₖ ∈ D := by
  obtain ⟨D,hD,hRaw,hRoot⟩ := exists_hf_internalSetGuardedEliminationDependencyDomain hpHF hd
  exact ⟨internalSetGuardedEliminationTypedDomain Y seed D,
    internalSetGuardedEliminationTypedDomain_mem_cumulativeHierarchy_omega hD,
    internalSetGuardedEliminationTypedDomain_isTyped hRaw,
    kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mpr ⟨hRoot,hp⟩⟩

theorem internalSetGuardedEliminationTypedDependencyDomain_empty (Y seed : V) :
    IsInternalSetGuardedEliminationTypedDependencyDomain Y seed (∅ : V) := by
  refine ⟨IsInternalSetGuardedEliminationDependencyDomain.empty,?_⟩
  intro p d hpd
  exact (not_mem_empty hpd).elim

/-- Typed domains for the same names and seed can be combined without
changing the binder contexts or choosing new recursive computations. -/
theorem internalSetGuardedEliminationTypedDependencyDomain_union
    {Y seed D T : V}
    (hD : IsInternalSetGuardedEliminationTypedDependencyDomain Y seed D)
    (hT : IsInternalSetGuardedEliminationTypedDependencyDomain Y seed T) :
    IsInternalSetGuardedEliminationTypedDependencyDomain Y seed (D ∪ T) := by
  refine ⟨hD.1.union hT.1,?_⟩
  intro p d hpd
  rcases mem_union_iff.mp hpd with hpd | hpd
  · exact hD.2 p d hpd
  · exact hT.2 p d hpd

theorem internalSetGuardedEliminationTypedDomain_idempotent (Y seed D : V) :
    internalSetGuardedEliminationTypedDomain Y seed
      (internalSetGuardedEliminationTypedDomain Y seed D) =
      internalSetGuardedEliminationTypedDomain Y seed D := by
  apply mem_ext_iff.mpr
  intro a
  constructor
  · intro ha
    exact (mem_sep_iff.mp ha).1
  · intro ha
    exact mem_sep_iff.mpr ⟨ha,(mem_sep_iff.mp ha).2⟩

end LO.FirstOrder.SetTheory
