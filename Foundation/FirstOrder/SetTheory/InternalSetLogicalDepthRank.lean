module

public import Foundation.FirstOrder.SetTheory.InternalSetLogicalDepthSkeleton
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A standard bound on the set-theoretic rank bounds the logical depth.
The rank counts the encoding of names as well; it need not be the least
logical-depth bound. This works for arbitrary free-name sets and contexts. -/
theorem IsInternalSetFormula.logicalDepthLE_of_rank_lt {X n p : V}
    (hp : IsInternalSetFormula X n p) {d : ℕ} (hd : rank p ∈ (d : V)) :
    InternalSetLogicalDepthLE d p := by
  induction d generalizing n p with
  | zero => exact (not_mem_empty hd).elim
  | succ d ih =>
    have hChild {a : V} (ha : rank a ∈ rank p) : rank a ∈ (d : V) := by
      rw [num_succ_def] at hd
      rcases mem_succ_iff.mp hd with he | hl
      · exact he ▸ ha
      · exact (IsOrdinal.nat (ofNat_mem_ω d)).transitive _ hl _ ha
    rcases hp.cases with ⟨r,t,u,rfl,_⟩ | ⟨r,t,u,rfl,_⟩ | rfl | rfl |
      ⟨a,b,rfl,ha,hb⟩ | ⟨a,b,rfl,ha,hb⟩ | ⟨a,rfl,ha⟩ | ⟨a,rfl,ha⟩
    · exact .inl (.inr (.inr ⟨r,t,u,.inl rfl⟩))
    · exact .inl (.inr (.inr ⟨r,t,u,.inr rfl⟩))
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
    · exact .inr (.inl ⟨a,b,.inl rfl,ih ha (hChild (rank_lt_internalSetAnd_left a b)),
        ih hb (hChild (rank_lt_internalSetAnd_right a b))⟩)
    · exact .inr (.inl ⟨a,b,.inr rfl,ih ha (hChild (rank_lt_internalSetOr_left a b)),
        ih hb (hChild (rank_lt_internalSetOr_right a b))⟩)
    · exact .inr (.inr ⟨a,.inl rfl,ih ha (hChild (rank_lt_internalSetAll a))⟩)
    · exact .inr (.inr ⟨a,.inr rfl,ih ha (hChild (rank_lt_internalSetExs a))⟩)

/-- In an ω-standard ambient model, all native formulas with hereditarily
finite names have standard logical depth. The hypothesis on ω is external. -/
theorem IsInternalSetFormula.exists_standardLogicalDepth_of_omegaStandard {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ cumulativeHierarchy (ω : V))
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) :
    ∃ d : ℕ, InternalSetLogicalDepthLE d p := by
  obtain ⟨d,hd⟩ := hStd (rank p)
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mp (hp.mem_cumulativeHierarchy_omega_of_free_codes hX))
  exact ⟨d+1,hp.logicalDepthLE_of_rank_lt (by rw [num_succ_def,hd]; exact mem_succ_self _)⟩

end LO.FirstOrder.SetTheory
