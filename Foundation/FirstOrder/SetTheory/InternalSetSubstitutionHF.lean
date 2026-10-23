module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionLocal
public import Foundation.FirstOrder.SetTheory.InternalSetTermShiftBounded
public import Foundation.FirstOrder.SetTheory.InternalSetTermValueBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The literal bounding product gives an HF term set even for malformed
HF contexts. No native-natural or term-validity hypothesis is needed. -/
theorem internalSetTerms_mem_cumulativeHierarchy_omega {Y m : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V)) :
    internalSetTerms Y m ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hm hY)) sep_subset

/-- A raw map is filtered by the same finite bounding product as in the
old operation. Functionhood and validity of its entries are unnecessary. -/
theorem internalSetShiftMap_mem_cumulativeHierarchy_omega {Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    internalSetShiftMap Y m s ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hs)
      (internalSetTerms_mem_cumulativeHierarchy_omega hY
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm))) sep_subset

/-- The prepend filter has an HF bounding product regardless of the
inserted value and the raw history supplied to it. -/
theorem assignmentPrepend_mem_cumulativeHierarchy_omega {A n : V}
    (hA : A ∈ cumulativeHierarchy (ω : V))
    (hn : n ∈ cumulativeHierarchy (ω : V)) (a v : V) :
    assignmentPrepend A n a v ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hn hn) hA) sep_subset

theorem internalSetBoundLift_mem_cumulativeHierarchy_omega {Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetBoundLift Y m b ∈ cumulativeHierarchy (ω : V) :=
  assignmentPrepend_mem_cumulativeHierarchy_omega
    (internalSetTerms_mem_cumulativeHierarchy_omega hY
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm))
    (IsOrdinal.ω.domain_mem_cumulativeHierarchy hb) _ _

theorem internalSetSubstStateStep_mem_cumulativeHierarchy_omega {Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstStateStep Y s ∈ cumulativeHierarchy (ω : V) := by
  have hm := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs
  have hTail := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (internalSetBoundLift_mem_cumulativeHierarchy_omega hY hm
        (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail))
      (internalSetShiftMap_mem_cumulativeHierarchy_omega hY hm
        (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hTail)))

/-- Every individual internally finite iteration state is HF for an HF
seed. Native natural induction includes nonstandard finite depths. -/
theorem internalSetSubstState_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstState Y m b f k ∈ cumulativeHierarchy (ω : V) := by
  have hState : ℒₛₑₜ-function₁[V] (internalSetSubstState Y m b f) :=
    Language.DefinableFunction₅.comp (F := internalSetSubstState)
      (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
      (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
      (Language.DefinableFunction.projection 0)
  letI hMem : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  have hPredicate : ℒₛₑₜ-predicate[V]
      (fun k ↦ internalSetSubstState Y m b f k ∈ cumulativeHierarchy (ω : V)) :=
    Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
      hState (Language.DefinableFunction.const (cumulativeHierarchy (ω : V)))
  apply naturalNumber_induction
    (P := fun k ↦ internalSetSubstState Y m b f k ∈ cumulativeHierarchy (ω : V))
    hPredicate ?_ ?_ k hk
  · rw [internalSetSubstState_zero]
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hm
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf)
  · intro i hi ih
    rw [internalSetSubstState_succ Y m b f hi]
    exact internalSetSubstStateStep_mem_cumulativeHierarchy_omega hY ih

theorem internalSetSubstContextAt_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstContextAt Y m b f k ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hk)

theorem internalSetSubstBoundAt_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstBoundAt Y m b f k ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
      (internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hk))

theorem internalSetSubstFreeAt_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstFreeAt Y m b f k ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
      (internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hk))

private theorem seed_parts_hf {s : V} (hs : s ∈ cumulativeHierarchy (ω : V)) :
    kpair.π₁ s ∈ cumulativeHierarchy (ω : V) ∧
      kpair.π₁ (kpair.π₂ s) ∈ cumulativeHierarchy (ω : V) ∧
      kpair.π₁ (kpair.π₂ (kpair.π₂ s)) ∈ cumulativeHierarchy (ω : V) ∧
      kpair.π₂ (kpair.π₂ (kpair.π₂ s)) ∈ cumulativeHierarchy (ω : V) := by
  have hTail := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hMaps := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hTail
  exact ⟨IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs,
    IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail,
    IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hMaps,
    IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hMaps⟩

theorem internalSetSubstBoundPackedAt_mem_cumulativeHierarchy_omega {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstBoundPackedAt s k ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨hY,hm,hb,hf⟩ := seed_parts_hf hs
  exact internalSetSubstBoundAt_mem_cumulativeHierarchy_omega hY hm hb hf hk

theorem internalSetSubstFreePackedAt_mem_cumulativeHierarchy_omega {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstFreePackedAt s k ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨hY,hm,hb,hf⟩ := seed_parts_hf hs
  exact internalSetSubstFreeAt_mem_cumulativeHierarchy_omega hY hm hb hf hk

/-- Total lookup stays HF even for an arbitrary malformed term input. -/
theorem internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) (t : V) :
    internalSetSubstTermPackedAt s k t ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.internalSetTermSubst_mem_cumulativeHierarchy
    (internalSetSubstBoundPackedAt_mem_cumulativeHierarchy_omega hs hk)
    (internalSetSubstFreePackedAt_mem_cumulativeHierarchy_omega hs hk) t

/-- A pointwise HF bound needs only the values actually read at the
current child/depth pairs. The complete history may be infinite. -/
theorem internalSetSubstStepAt_mem_cumulativeHierarchy_omega_of_reads {s p h k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hRead : ∀ q l, internalSetSubstRead q l p k →
      (h ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstStepAt s p h k ∈ cumulativeHierarchy (ω : V) := by
  classical
  have hRel := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
      (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp))
  have hTerm := internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega hs hk
  unfold internalSetSubstStepAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · exact internalSetRel_mem_cumulativeHierarchy_omega hRel (hTerm _) (hTerm _)
  · exact internalSetNRel_mem_cumulativeHierarchy_omega hRel (hTerm _) (hTerm _)
  · exact internalSetVerum_mem_cumulativeHierarchy_omega
  · exact internalSetFalsum_mem_cumulativeHierarchy_omega
  · exact internalSetAnd_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inl ⟨Or.inl h4,Or.inl rfl,rfl⟩))
      (hRead _ _ (Or.inl ⟨Or.inl h4,Or.inr rfl,rfl⟩))
  · exact internalSetOr_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inl ⟨Or.inr h5,Or.inl rfl,rfl⟩))
      (hRead _ _ (Or.inl ⟨Or.inr h5,Or.inr rfl,rfl⟩))
  · exact internalSetAll_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inr ⟨Or.inl h6,rfl,rfl⟩))
  · exact internalSetExs_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inr ⟨Or.inr h7,rfl,rfl⟩))
  · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- Requested substitution values are HF for raw HF seeds and inputs.
The proof inducts internally on the formula rank and quantifies over all
native finite depths; it never asserts that an omega-indexed table is HF. -/
theorem internalSetSubstPackedAt_mem_cumulativeHierarchy_omega {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstPackedAt s k p ∈ cumulativeHierarchy (ω : V) := by
  have hAll : ∀ p : V, True → p ∈ cumulativeHierarchy (ω : V) →
      ∀ k ∈ (ω : V), internalSetSubstPackedAt s k p ∈ cumulativeHierarchy (ω : V) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V) → ∀ k ∈ (ω : V),
        internalSetSubstPackedAt s k p ∈ cumulativeHierarchy (ω : V)) (by definability)
    intro p _ ih hp k hk
    let H := classFunctionRestriction (rankRecursion (internalSetSubstStep s) (by definability))
      (rankRecursion.definable (internalSetSubstStep s) (by definability))
      (cumulativeHierarchy (rank p))
    have hReadValue (q l : V) (hRead : internalSetSubstRead q l p k) :
        (H ‘ q) ‘ l = internalSetSubstPackedAt s l q := by
      have hValue : H ‘ q = internalSetSubstTable s q :=
        rankRecursion_history_value (internalSetSubstStep s) (by definability)
          (internalSetSubstRead_rank_lt_of_hf hp hRead)
      exact congrArg (fun z : V ↦ z ‘ l) hValue
    rw [internalSetSubstPackedAt_eq_of_read_agreement hp hk hReadValue]
    apply internalSetSubstStepAt_mem_cumulativeHierarchy_omega_of_reads hs hp hk
    intro q l hRead
    rw [hReadValue q l hRead]
    have hRank := internalSetSubstRead_rank_lt_of_hf hp hRead
    have hqHF : q ∈ cumulativeHierarchy (ω : V) :=
      (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr
        (IsOrdinal.ω.transitive _ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) _ hRank)
    have hl : l ∈ (ω : V) := by
      rcases hRead with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact hk
      · exact ω_succ_closed hk
    exact ih q trivial hRank hqHF l hl
  exact hAll p trivial hp k hk

theorem internalSetSubstAt_mem_cumulativeHierarchy_omega {Y m b f k p : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k p ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstPackedAt_mem_cumulativeHierarchy_omega
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hY
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hm
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf))) hp hk

theorem internalSetSubst_mem_cumulativeHierarchy_omega {Y m b f p : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubst Y m b f p ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstAt_mem_cumulativeHierarchy_omega hY hm hb hf hp zero_mem_ω

end LO.FirstOrder.SetTheory
