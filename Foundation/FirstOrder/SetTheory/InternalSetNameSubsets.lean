module

public import Foundation.FirstOrder.SetTheory.InternalSetNameMembership
public import Foundation.FirstOrder.SetTheory.InternalSetSubsetProofs

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual signed subset diagrams between native unary names. -/
def InternalSetNameSubset (T a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetSubsetInstance s t} : V)))

/-- The negative diagram is a proof of the literal native negation of
subset, not host-level failure to find a positive subset proof. -/
def InternalSetNameNSubset (T a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetNeg (internalSetSubsetInstance s t)} : V)))

instance InternalSetNameSubset.definable : ℒₛₑₜ-relation₃[V] InternalSetNameSubset := by
  unfold InternalSetNameSubset
  definability

instance InternalSetNameNSubset.definable : ℒₛₑₜ-relation₃[V] InternalSetNameNSubset := by
  unfold InternalSetNameNSubset
  definability

theorem InternalSetNameSubset.mono {T U a b : V}
    (h : InternalSetNameSubset T a b) (hTU : T ⊆ U) : InternalSetNameSubset U a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameNSubset.mono {T U a b : V}
    (h : InternalSetNameNSubset T a b) (hTU : T ⊆ U) : InternalSetNameNSubset U a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameSubset.context {T a b s t Γ : V}
    (h : InternalSetNameSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          (insert (internalSetSubsetInstance s t) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameNSubset.context {T a b s t Γ : V}
    (h : InternalSetNameNSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameSubset.of_instances {T a b s t Γ : V}
    (h : InternalSetNameSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

theorem InternalSetNameNSubset.of_instances {T a b s t Γ : V}
    (h : InternalSetNameNSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

private theorem signed_of_context_rule {T a b : V} (P : V → V → V)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hP : ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t → IsInternalSetOpenFormula (P s t))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (P s t) Γ)) :
    ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) ({P s t} : V))) := by
  intro s t hs ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s a))
    (insert (internalSetNeg (internalSetSyntacticSubst t b)) ({P s t} : V))
  have hAf := (ha.mono_free (empty_subset (ω : V))).syntacticSubst hs
  have hBf := (hb.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr (hP s t hs ht)).insert hBf.neg).insert hAf.neg
  have hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst s a)
      (hΓ.insert hAf) (by simp) (by simp [Γ])
  have hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t b)
      (hΓ.insert hBf) (by simp) (by simp [Γ])
  exact (hRule s t Γ hs ht hA hB).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

theorem InternalSetNameSubset.of_context_rule {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ)) :
    InternalSetNameSubset T a b :=
  signed_of_context_rule internalSetSubsetInstance ha hb
    (fun _ _ hs ht ↦ internalSetSubsetInstance_formula hs ht) hRule

theorem InternalSetNameNSubset.of_context_rule {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ)) :
    InternalSetNameNSubset T a b :=
  signed_of_context_rule (fun s t ↦ internalSetNeg (internalSetSubsetInstance s t)) ha hb
    (fun _ _ hs ht ↦ (internalSetSubsetInstance_formula hs ht).neg) hRule

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_zero : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_one : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (1 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω 1⟩

private noncomputable def shiftTerm2 (t : V) : V :=
  internalSetTermFreeShift (internalSetTermFreeShift t)

private theorem shift_instance_twice {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSyntacticSubst t p)) =
      internalSetSyntacticSubst (shiftTerm2 t) p := by
  rw [internalSetSyntacticShift_subst_of_closed hp ht,
    internalSetSyntacticShift_subst_of_closed hp ht.termFreeShift]
  rfl

private theorem shift_subset_twice {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSubsetInstance s t)) =
      internalSetSubsetInstance (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_subsetInstance hs ht,
    internalSetSyntacticShift_subsetInstance hs.termFreeShift ht.termFreeShift]
  rfl

private theorem shift_nsubset_twice {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift
      (internalSetSyntacticShift (internalSetNeg (internalSetSubsetInstance s t))) =
        internalSetNeg (internalSetSubsetInstance (shiftTerm2 s) (shiftTerm2 t)) := by
  rw [internalSetSyntacticShift_neg (internalSetSubsetInstance_formula hs ht),
    internalSetSyntacticShift_neg (internalSetSubsetInstance_formula hs ht).syntacticShift,
    shift_subset_twice hs ht]

private theorem mem_shift_twice {p Γ : V} (hp : p ∈ Γ) :
    internalSetSyntacticShift (internalSetSyntacticShift p) ∈
      internalSetShiftSequent (internalSetShiftSequent Γ) :=
  mem_internalSetShiftSequent.mpr
    ⟨internalSetSyntacticShift p,mem_internalSetShiftSequent.mpr ⟨p,hp,rfl⟩,rfl⟩

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

/-- A uniform two-witness frame for positive and negative subset outputs
from a left insertion name. Every old free term and side formula shifts twice. -/
private theorem insert_left_relation_context {T Γ c b d s t : V} (R : V → V → V)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hInsert : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName c b)) Γ))
    (hD : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t d) Γ))
    (hR : IsInternalSetOpenFormula (R s t))
    (hShift : internalSetSyntacticShift (internalSetSyntacticShift (R s t)) =
      R (shiftTerm2 s) (shiftTerm2 t))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) c) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (shiftTerm2 t) d) Δ) →
      InternalSetTaitProvable T (insert (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Δ) →
      InternalSetTaitProvable T (insert (R (shiftTerm2 s) (shiftTerm2 t)) Δ)) :
    InternalSetTaitProvable T (insert (R s t) Γ) := by
  let Δ : V := insert (R s t) Γ
  let K : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) c))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Δ))))
  have hΓ : IsInternalSetSequent Γ := hD.sequent.subset (by intro p hp; simp [hp])
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hR
  have hC := (hc.mono_free (empty_subset (ω : V))).syntacticSubst fresh_one
  have hB := (hb.mono_free (empty_subset (ω : V))).syntacticSubst fresh_zero
  have hI : IsInternalSetOpenFormula (internalSetInsertGraph (shiftTerm2 s)
      (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) :=
    internalSetInsertGraph_formula hs.termFreeShift.termFreeShift fresh_one fresh_zero
  have hK : IsInternalSetSequent K :=
    ((hΔ.shift.shift.insert hI.neg).insert hB.neg).insert hC.neg
  have hInsertForm := hInsert.sequent.2
    (internalSetSyntacticSubst s (internalSetInsertName c b)) (by simp)
  have hInsert' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName c b)) Δ) :=
    hInsert.weaken (hΔ.insert hInsertForm) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hp))))
  apply hInsert'.insertName_elim hc hb hs hRefl
  change InternalSetTaitProvable T K
  have hCpos := identity_of_neg_mem (T := T) hK hC (by simp [K])
  have hBpos := identity_of_neg_mem (T := T) hK hB (by simp [K])
  have hIpos := identity_of_neg_mem (T := T) hK hI (by simp [K])
  have hDshift := hD.shift.shift
  rw [internalSetShiftSequent_insert,internalSetShiftSequent_insert,
    shift_instance_twice hd ht] at hDshift
  have hSub : Γ ⊆ Δ := by intro p hp; simp [Δ,hp]
  have hSub2 := internalSetShiftSequent_mono (internalSetShiftSequent_mono hSub)
  have hDpos : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (shiftTerm2 t) d) K) :=
    hDshift.weaken (hK.insert
      ((hd.mono_free (empty_subset _)).syntacticSubst ht.termFreeShift.termFreeShift)) (by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · simp
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
            (mem_insert.mpr (.inr (hSub2 p hp)))))))))
  have hOut := hBuild K hK hCpos hBpos hDpos hIpos
  have hOutMem : R (shiftTerm2 s) (shiftTerm2 t) ∈ K := by
    have hh := mem_shift_twice (Γ := Δ) (p := R s t) (by simp [Δ])
    rw [hShift] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  apply hOut.weaken hK
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact hOutMem
  · exact hp

/-- The empty name is a subset of every grammatical native name. -/
theorem internalSetNameSubset_emptyName_left {T b : V}
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V)) :
    InternalSetNameSubset T (internalSetEmptyName : V) b := by
  apply InternalSetNameSubset.of_context_rule internalSetEmptyName_formula hb
  intro s t Γ hs ht hEmpty _hB
  exact InternalSetTaitProvable.subset_empty_context hSeed hs ht hEmpty

/-- Inserting a member of d into a subset of d preserves subset. -/
theorem InternalSetNameSubset.insertName {T c b d : V}
    (hSub : InternalSetNameSubset T b d)
    (hMem : InternalSetNameRel T (1 : V) c d)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameSubset T (internalSetInsertName c b) d := by
  apply InternalSetNameSubset.of_context_rule (hc.insertName hb) hd
  intro s t Γ hs ht hInsert hD
  apply insert_left_relation_context internalSetSubsetInstance hc hb hd hs ht hInsert hD
    (internalSetSubsetInstance_formula hs ht) (shift_subset_twice hs ht) hRefl
  intro Δ _hΔ hC hB hD2 hI
  exact InternalSetTaitProvable.subset_insert_context hSeed
    hs.termFreeShift.termFreeShift ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hMem.of_instances fresh_one ht.termFreeShift.termFreeShift hC hD2)
    (hSub.of_instances fresh_zero ht.termFreeShift.termFreeShift hB hD2)

/-- A newly inserted nonmember is a witness to failure of subset. -/
theorem InternalSetNameNRel.not_subset_insert_head {T c b d : V}
    (hNMem : InternalSetNameNRel T (1 : V) c d)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameNSubset T (internalSetInsertName c b) d := by
  apply InternalSetNameNSubset.of_context_rule (hc.insertName hb) hd
  intro s t Γ hs ht hInsert hD
  apply insert_left_relation_context (fun s t ↦ internalSetNeg (internalSetSubsetInstance s t))
    hc hb hd hs ht hInsert hD (internalSetSubsetInstance_formula hs ht).neg
    (shift_nsubset_twice hs ht) hRefl
  intro Δ _hΔ hC _hB hD2 hI
  exact InternalSetTaitProvable.not_subset_insert_head_context hSeed
    hs.termFreeShift.termFreeShift ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hNMem.of_instances fresh_one ht.termFreeShift.termFreeShift hC hD2)

/-- Failure of subset for the tail persists after insertion. -/
theorem InternalSetNameNSubset.insertName {T c b d : V}
    (hNSub : InternalSetNameNSubset T b d)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameNSubset T (internalSetInsertName c b) d := by
  apply InternalSetNameNSubset.of_context_rule (hc.insertName hb) hd
  intro s t Γ hs ht hInsert hD
  apply insert_left_relation_context (fun s t ↦ internalSetNeg (internalSetSubsetInstance s t))
    hc hb hd hs ht hInsert hD (internalSetSubsetInstance_formula hs ht).neg
    (shift_nsubset_twice hs ht) hRefl
  intro Δ _hΔ _hC hB hD2 hI
  exact InternalSetTaitProvable.not_subset_insert_tail_context hSeed
    hs.termFreeShift.termFreeShift ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hNSub.of_instances fresh_zero ht.termFreeShift.termFreeShift hB hD2)

/-- Two actual subset diagrams yield the signed equality diagram. -/
theorem InternalSetNameSubset.eq_of_mutual {T a b : V}
    (hST : InternalSetNameSubset T a b) (hTS : InternalSetNameSubset T b a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V)) :
    InternalSetNameRel T (0 : V) a b := by
  apply InternalSetNameRel.of_context_rule ha hb (by simp)
  intro s t Γ hs ht hA hB
  exact InternalSetTaitProvable.eq_of_subsets_context hSeed hs ht
    (hST.of_instances hs ht hA hB) (hTS.of_instances ht hs hB hA)

/-- An actual negative subset diagram gives a signed inequality diagram. -/
theorem InternalSetNameNSubset.ne_of_not_subset {T a b : V}
    (hNST : InternalSetNameNSubset T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V)) :
    InternalSetNameNRel T (0 : V) a b := by
  apply InternalSetNameNRel.of_context_rule ha hb (by simp)
  intro s t Γ hs ht hA hB
  exact InternalSetTaitProvable.neq_of_not_subset_context hSeed hs ht
    (hNST.of_instances hs ht hA hB)

theorem internalSetZFNameSubset_emptyName_left {b : V}
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetEmptyName : V) b :=
  internalSetNameSubset_emptyName_left hb internalSetZFProvable_subsetProofSentence

theorem internalSetZFNameSubset_insertName {c b d : V}
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hMem : InternalSetNameRel (internalSetZFAxioms : V) (1 : V) c d)
    (hSub : InternalSetNameSubset (internalSetZFAxioms : V) b d) :
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetInsertName c b) d :=
  hSub.insertName hMem hc hb hd internalSetZFProvable_subsetProofSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

theorem internalSetZFNameNSubset_insert_head {c b d : V}
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hNMem : InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) c d) :
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetInsertName c b) d :=
  hNMem.not_subset_insert_head hc hb hd internalSetZFProvable_subsetProofSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

theorem internalSetZFNameNSubset_insert_tail {c b d : V}
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hNSub : InternalSetNameNSubset (internalSetZFAxioms : V) b d) :
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetInsertName c b) d :=
  hNSub.insertName hc hb hd internalSetZFProvable_subsetProofSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

theorem internalSetZFNameRel_eq_of_subsets {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hST : InternalSetNameSubset (internalSetZFAxioms : V) a b)
    (hTS : InternalSetNameSubset (internalSetZFAxioms : V) b a) :
    InternalSetNameRel (internalSetZFAxioms : V) (0 : V) a b :=
  hST.eq_of_mutual hTS ha hb internalSetZFProvable_subsetProofSentence

theorem internalSetZFNameNRel_ne_of_not_subset {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hNST : InternalSetNameNSubset (internalSetZFAxioms : V) a b) :
    InternalSetNameNRel (internalSetZFAxioms : V) (0 : V) a b :=
  hNST.ne_of_not_subset ha hb internalSetZFProvable_subsetProofSentence

end LO.FirstOrder.SetTheory
