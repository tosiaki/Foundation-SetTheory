module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A local parsing clause records immediate subformula obligations as
native context/code pairs in the supplied certificate set. -/
def internalSetFormulaCertificateClause (X C n p : V) : Prop :=
  n ∈ (ω : V) ∧ (
    (∃ r t u, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r t u, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a b, p = internalSetAnd a b ∧ ⟨n, a⟩ₖ ∈ C ∧ ⟨n, b⟩ₖ ∈ C) ∨
    (∃ a b, p = internalSetOr a b ∧ ⟨n, a⟩ₖ ∈ C ∧ ⟨n, b⟩ₖ ∈ C) ∨
    (∃ a, p = internalSetAll a ∧ ⟨succ n, a⟩ₖ ∈ C) ∨
    (∃ a, p = internalSetExs a ∧ ⟨succ n, a⟩ₖ ∈ C))

instance internalSetFormulaCertificateClause.definable :
    ℒₛₑₜ-relation₄[V] internalSetFormulaCertificateClause := by
  unfold internalSetFormulaCertificateClause
  definability

/-- Every actual context/code pair in a certificate satisfies its local
parsing clause. Other elements of C are ignored and cannot certify a
formula. The certificate need not be externally finite. -/
def IsInternalSetFormulaCertificate (X C : V) : Prop :=
  ∀ n p, ⟨n, p⟩ₖ ∈ C → internalSetFormulaCertificateClause X C n p

instance IsInternalSetFormulaCertificate.definable :
    ℒₛₑₜ-relation[V] IsInternalSetFormulaCertificate := by
  unfold IsInternalSetFormulaCertificate
  definability

variable [V ⊧ₘ* 𝗭𝗙]

/-- Internal Foundation, expressed as definable rank induction, makes
local parsing certificates sound even in externally ill-founded models.
No external recursion over the purported certificate is used. -/
theorem IsInternalSetFormulaCertificate.formula {X C n p : V}
    (hC : IsInternalSetFormulaCertificate X C) (hp : ⟨n, p⟩ₖ ∈ C) :
    IsInternalSetFormula X n p := by
  have hAll : ∀ p : V, True → ∀ n, ⟨n, p⟩ₖ ∈ C → IsInternalSetFormula X n p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n, ⟨n, p⟩ₖ ∈ C → IsInternalSetFormula X n p) (by definability)
    intro p _ ih n hp
    obtain ⟨hn, h⟩ := hC n p hp
    rcases h with h | h | h | h | h | h | h | h
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact isInternalSetFormula_rel_iff.mpr ⟨hn, hr, ht, hu⟩
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact isInternalSetFormula_nrel_iff.mpr ⟨hn, hr, ht, hu⟩
    · subst p
      exact isInternalSetFormula_verum_iff.mpr hn
    · subst p
      exact isInternalSetFormula_falsum_iff.mpr hn
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact isInternalSetFormula_and_iff.mpr
        ⟨ih a trivial (rank_lt_internalSetAnd_left a b) n ha,
          ih b trivial (rank_lt_internalSetAnd_right a b) n hb⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact isInternalSetFormula_or_iff.mpr
        ⟨ih a trivial (rank_lt_internalSetOr_left a b) n ha,
          ih b trivial (rank_lt_internalSetOr_right a b) n hb⟩
    · obtain ⟨a, rfl, ha⟩ := h
      exact isInternalSetFormula_all_iff.mpr
        ⟨hn, ih a trivial (rank_lt_internalSetAll a) (succ n) ha⟩
    · obtain ⟨a, rfl, ha⟩ := h
      exact isInternalSetFormula_exs_iff.mpr
        ⟨hn, ih a trivial (rank_lt_internalSetExs a) (succ n) ha⟩
  exact hAll p trivial n hp

/-- A certificate can be formed by Separation on omega times one bounded
hierarchy stage. All valid contexts for the bounded codes are included;
no family of individual parse witnesses is selected. -/
theorem IsInternalSetFormula.exists_certificate {X n p : V}
    (hp : IsInternalSetFormula X n p) :
    ∃ C, IsInternalSetFormulaCertificate X C ∧ ⟨n, p⟩ₖ ∈ C := by
  let B : V := cumulativeHierarchy (succ (rank p))
  have hStage : IsOrdinal (succ (rank p)) := (rank_isOrdinal p).succ
  let C : V := {z ∈ (ω : V) ×ˢ B;
    IsInternalSetFormula X (kpair.π₁ z) (kpair.π₂ z)}
  have hMem {j q : V} :
      ⟨j, q⟩ₖ ∈ C ↔ (j ∈ (ω : V) ∧ q ∈ B) ∧ IsInternalSetFormula X j q := by
    simp only [C, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hDown {q a : V} (hq : q ∈ B) (ha : rank a ∈ rank q) : a ∈ B := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hStage).mpr
    exact hStage.transitive (rank q)
      ((mem_cumulativeHierarchy_iff_rank_lt hStage).mp hq) (rank a) ha
  refine ⟨C, ?_, hMem.mpr ⟨⟨hp.context_mem_omega, mem_cumulativeHierarchy_succ_rank p⟩, hp⟩⟩
  intro j q hq
  obtain ⟨⟨hj, hqB⟩, hForm⟩ := hMem.mp hq
  refine ⟨hj, ?_⟩
  rcases hForm.cases with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    right; right; right; right; left
    exact ⟨a, b, rfl,
      hMem.mpr ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetAnd_left a b)⟩, ha⟩,
      hMem.mpr ⟨⟨hb.context_mem_omega, hDown hqB (rank_lt_internalSetAnd_right a b)⟩, hb⟩⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    right; right; right; right; right; left
    exact ⟨a, b, rfl,
      hMem.mpr ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetOr_left a b)⟩, ha⟩,
      hMem.mpr ⟨⟨hb.context_mem_omega, hDown hqB (rank_lt_internalSetOr_right a b)⟩, hb⟩⟩
  · obtain ⟨a, rfl, ha⟩ := h
    right; right; right; right; right; right; left
    exact ⟨a, rfl, hMem.mpr
      ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetAll a)⟩, ha⟩⟩
  · obtain ⟨a, rfl, ha⟩ := h
    right; right; right; right; right; right; right
    exact ⟨a, rfl, hMem.mpr
      ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetExs a)⟩, ha⟩⟩

/-- Uniform native grammar is equivalent to existence of a local parsing
certificate. This covers all native codes and internal finite contexts,
not just quotations of externally finite formulas. -/
theorem isInternalSetFormula_iff_certificate {X n p : V} :
    IsInternalSetFormula X n p ↔
      ∃ C, IsInternalSetFormulaCertificate X C ∧ ⟨n, p⟩ₖ ∈ C :=
  ⟨IsInternalSetFormula.exists_certificate, fun ⟨_C, hC, hp⟩ ↦ hC.formula hp⟩

end LO.FirstOrder.SetTheory

