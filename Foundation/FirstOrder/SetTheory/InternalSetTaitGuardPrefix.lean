module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitGuardedQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The negative domain assumption for free variable i in a one-sided sequent. -/
noncomputable def internalSetGuardAt (G i : V) : V :=
  internalSetNeg (internalSetSyntacticSubst (internalSetFvar i) G)

instance internalSetGuardAt.definable : ℒₛₑₜ-function₂[V] internalSetGuardAt := by
  unfold internalSetGuardAt
  definability

noncomputable def internalSetGuardPrefix (G n : V) : V :=
  repl n (fun i p ↦ p = internalSetGuardAt G i) (by definability)
    (fun i ↦ ⟨internalSetGuardAt G i, rfl, fun _ h ↦ h⟩)

@[simp] theorem mem_internalSetGuardPrefix {p G n : V} :
    p ∈ internalSetGuardPrefix G n ↔ ∃ i ∈ n, p = internalSetGuardAt G i := mem_repl_iff

instance internalSetGuardPrefix.definable : ℒₛₑₜ-function₂[V] internalSetGuardPrefix := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z G n ↦ ∀ p, p ∈ z ↔ ∃ i ∈ n, p = internalSetGuardAt G i) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, mem_internalSetGuardPrefix]
  rfl

theorem internalSetGuardAt_mem_guardPrefix (G : V) {i n : V} (hi : i ∈ n) :
    internalSetGuardAt G i ∈ internalSetGuardPrefix G n :=
  mem_internalSetGuardPrefix.mpr ⟨i, hi, rfl⟩

theorem internalSetGuardPrefix_mono (G : V) {n m : V} (h : n ⊆ m) :
    internalSetGuardPrefix G n ⊆ internalSetGuardPrefix G m := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_internalSetGuardPrefix.mp hp
  exact internalSetGuardAt_mem_guardPrefix G (h i hi)

@[simp] theorem internalSetGuardPrefix_zero (G : V) : internalSetGuardPrefix G 0 = ∅ := by
  ext x
  simp [zero_def]

theorem internalSetGuardPrefix_snoc (G n : V) :
    internalSetGuardPrefix G (succ n) = insert (internalSetGuardAt G n) (internalSetGuardPrefix G n) := by
  ext x
  simp only [mem_internalSetGuardPrefix, mem_succ_iff, mem_insert]
  constructor
  · rintro ⟨i, rfl | hi, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨i, hi, he⟩
  · rintro (he | ⟨i, hi, he⟩)
    · exact ⟨n, Or.inl rfl, he⟩
    · exact ⟨i, Or.inr hi, he⟩

theorem internalSetGuardAt_open {G i : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hi : i ∈ (ω : V)) : IsInternalSetOpenFormula (internalSetGuardAt G i) :=
  ((hG.mono_free (empty_subset _)).syntacticSubst
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩)).neg

theorem internalSetGuardPrefix_sequent {G n : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hn : n ∈ (ω : V)) : IsInternalSetSequent (internalSetGuardPrefix G n) := by
  apply naturalNumber_induction (P := fun k ↦ IsInternalSetSequent (internalSetGuardPrefix G k))
    (by definability) ?_ ?_ n hn
  · simpa only [internalSetGuardPrefix_zero] using (isInternalSetSequent_empty (V := V))
  · intro k hk ih
    rw [internalSetGuardPrefix_snoc]
    exact ih.insert (internalSetGuardAt_open hG hk)

theorem internalSetSyntacticShift_guardAt {G i : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hi : i ∈ (ω : V)) :
    internalSetSyntacticShift (internalSetGuardAt G i) = internalSetGuardAt G (succ i) := by
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar i) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩
  simp only [internalSetGuardAt, internalSetSyntacticShift_neg ((hG.mono_free (empty_subset _)).syntacticSubst ht),
    internalSetSyntacticShift_subst_of_closed hG ht, internalSetTermFreeShift_fvar hi]

/-- Opening a binder creates exactly the guard at zero and shifts all old guards. -/
theorem internalSetGuardPrefix_succ {G n : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hn : n ∈ (ω : V)) : internalSetGuardPrefix G (succ n) =
      insert (internalSetGuardAt G 0) (internalSetShiftSequent (internalSetGuardPrefix G n)) := by
  letI := IsOrdinal.nat hn
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_internalSetGuardPrefix.mp hp
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · simp
    · exact mem_insert.mpr (.inr (mem_internalSetShiftSequent.mpr
        ⟨_, internalSetGuardAt_mem_guardPrefix G hj,
        (internalSetSyntacticShift_guardAt hG (IsOrdinal.ω.transitive _ hn _ hj)).symm⟩))
  · intro hp
    rcases mem_insert.mp hp with rfl | hp
    · exact internalSetGuardAt_mem_guardPrefix G
        (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩)
    · obtain ⟨q, hq, rfl⟩ := mem_internalSetShiftSequent.mp hp
      obtain ⟨j, hj, rfl⟩ := mem_internalSetGuardPrefix.mp hq
      have hjω := IsOrdinal.ω.transitive _ hn _ hj
      letI := IsOrdinal.nat hjω
      rw [internalSetSyntacticShift_guardAt hG hjω]
      exact internalSetGuardAt_mem_guardPrefix G
        (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hj)))

theorem internalSetShiftSequent_union (Γ Δ : V) : internalSetShiftSequent (Γ ∪ Δ) =
    internalSetShiftSequent Γ ∪ internalSetShiftSequent Δ := by
  ext x
  simp only [mem_internalSetShiftSequent, mem_union_iff, or_and_right, exists_or]

/-- The explicit set of guards coincides with the recursive eigenvariable contexts. -/
theorem internalSetGuardPrefix_eq_guardContexts {G n : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hn : n ∈ (ω : V)) :
    internalSetGuardPrefix G n = (internalSetGuardContexts G ∅) ‘ n := by
  let D := internalSetGuardContexts G ∅
  have hD := internalSetGuardContexts_spec G ∅
  apply naturalNumber_induction (P := fun k ↦ internalSetGuardPrefix G k = D ‘ k)
    (by definability) ?_ ?_ n hn
  · exact (internalSetGuardPrefix_zero G).trans hD.2.2.1.symm
  · intro k hk ih
    rw [internalSetGuardPrefix_succ hG hk, ih]
    exact (hD.2.2.2 k hk).symm

theorem InternalSetTaitProvable.discharge_guardPrefix {T G n : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hne : InternalSetTaitProvable T ({internalSetExs G} : V)) (hn : n ∈ (ω : V))
    (h : InternalSetTaitProvable T (internalSetGuardPrefix G n)) : InternalSetTaitProvable T ∅ :=
  discharge_guard_contexts hG isInternalSetSequent_empty hne hn (internalSetGuardPrefix_eq_guardContexts hG hn ▸ h)

end LO.FirstOrder.SetTheory
