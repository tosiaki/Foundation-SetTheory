module

public import Foundation.FirstOrder.SetTheory.InternalSetCarrierTranslation
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The fixed negative atomic replacement has no distinguished carrier
name in its target grammar. -/
theorem internalCarrierNAtom_formula {X k n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    IsInternalSetFormula X n (internalCarrierNAtom k r t u) := by
  rw [internalCarrierNAtom_eq_neg]
  exact (internalCarrierAtom_formula hr ht hu).neg

/-- Exact negative atomic semantics, with a raw source free graph. -/
theorem internalCarrierNAtom_eval {A X k n ε η v r t u : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    InternalSetEval A X ε v (internalCarrierNAtom k r t u) ↔
      ¬ InternalSetAtomicTruth η v r t u := by
  rw [internalCarrierNAtom_eq_neg,
    internalSetEval_neg hv (internalCarrierAtom_formula hr ht hu)]
  exact not_congr (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem translation_term_without_carrier {X k n t : V}
    (ht : IsInternalSetTerm (insert k X) n t) (hk : t ≠ internalSetFvar k) :
    IsInternalSetTerm X n t := by
  refine ⟨ht.1,?_⟩
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  · rcases (show i = k ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hk rfl).elim
    · exact Or.inr ⟨i,hi,rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem translation_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem translation_term_value_subset {A X k n ε η v t : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (ht : IsInternalSetTerm (insert k X) n t) :
    internalSetTermValue η v t ⊆ A := by
  by_cases htk : t = internalSetFvar k
  · subst t
    rw [internalSetTermValue_fvar,hCarrier]
  · have ht' := translation_term_without_carrier ht htk
    rw [ht'.value_eq_of_free_agree hAgree]
    exact hA.transitive _ (ht'.value_mem hε hv)

private theorem translation_ball_formula {X k n t p : V}
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    IsInternalSetFormula X n
      (internalSetCarrierTranslation k (internalSetMembershipBall t p)) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierNAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBall,internalSetCarrierTranslation_all,
    internalSetCarrierTranslation_or,internalSetCarrierTranslation_nrel]
  exact isInternalSetFormula_all_iff.mpr
    ⟨ht.1,isInternalSetFormula_or_iff.mpr ⟨hg,hp⟩⟩

private theorem translation_bex_formula {X k n t p : V}
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    IsInternalSetFormula X n
      (internalSetCarrierTranslation k (internalSetMembershipBex t p)) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBex,internalSetCarrierTranslation_exs,
    internalSetCarrierTranslation_and,internalSetCarrierTranslation_rel]
  exact isInternalSetFormula_exs_iff.mpr
    ⟨ht.1,isInternalSetFormula_and_iff.mpr ⟨hg,hp⟩⟩

private theorem translation_ball_eval {A X k n ε η v t p : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    InternalSetEval A X ε v
        (internalSetCarrierTranslation k (internalSetMembershipBall t p)) ↔
      ∀ x ∈ A, x ∈ internalSetTermValue η v t →
        InternalSetEval A X ε (assignmentPrepend A n x v)
          (internalSetCarrierTranslation k p) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierNAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBall,internalSetCarrierTranslation_all,
    internalSetCarrierTranslation_or,internalSetCarrierTranslation_nrel,
    internalSetEval_all hv (isInternalSetFormula_or_iff.mpr ⟨hg,hp⟩)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [internalSetEval_or (hv.prepend hx) hg hp,
    internalCarrierNAtom_eval hA (hv.prepend hx) hε hCarrier hAgree (by simp) hz ht.shift,
    internalSetAtomicTruth_mem,internalSetTermValue_bvar,assignmentPrepend_zero hv hx,
    internalSetTermValue_shift ht hv hx]
  simp only [← imp_iff_not_or]

private theorem translation_bex_eval {A X k n ε η v t p : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    InternalSetEval A X ε v
        (internalSetCarrierTranslation k (internalSetMembershipBex t p)) ↔
      ∃ x ∈ A, x ∈ internalSetTermValue η v t ∧
        InternalSetEval A X ε (assignmentPrepend A n x v)
          (internalSetCarrierTranslation k p) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBex,internalSetCarrierTranslation_exs,
    internalSetCarrierTranslation_and,internalSetCarrierTranslation_rel,
    internalSetEval_exs hv (isInternalSetFormula_and_iff.mpr ⟨hg,hp⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [internalSetEval_and (hv.prepend hx) hg hp,
    internalCarrierAtom_eval hA (hv.prepend hx) hε hCarrier hAgree (by simp) hz ht.shift,
    internalSetAtomicTruth_mem,internalSetTermValue_bvar,assignmentPrepend_zero hv hx,
    internalSetTermValue_shift ht hv hx]

/-- Deterministic carrier translation removes the distinguished free name
from every native formula, not only from the membership-bounded fragment.
Only the syntactic assertion is made here for unrestricted quantifiers. -/
theorem IsInternalSetFormula.carrierTranslation_formula {X k n p : V}
    (hp : IsInternalSetFormula (insert k X) n p) :
    IsInternalSetFormula X n (internalSetCarrierTranslation k p) := by
  apply hp.induction
    (fun n p ↦ IsInternalSetFormula X n (internalSetCarrierTranslation k p))
    (by
      exact Language.DefinableRel₃.comp (P := IsInternalSetFormula)
        (.const X) (.projection 0)
        (Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation)
          (.const k) (.projection 1)))
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_rel]
    exact internalCarrierAtom_formula hr ht hu
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_nrel]
    exact internalCarrierNAtom_formula hr ht hu
  · intro n hn
    rw [internalSetCarrierTranslation_verum]
    exact isInternalSetFormula_verum_iff.mpr hn
  · intro n hn
    rw [internalSetCarrierTranslation_falsum]
    exact isInternalSetFormula_falsum_iff.mpr hn
  · intro n p q _hp _hq ihp ihq
    rw [internalSetCarrierTranslation_and]
    exact isInternalSetFormula_and_iff.mpr ⟨ihp,ihq⟩
  · intro n p q _hp _hq ihp ihq
    rw [internalSetCarrierTranslation_or]
    exact isInternalSetFormula_or_iff.mpr ⟨ihp,ihq⟩
  · intro n p hn _hp ih
    rw [internalSetCarrierTranslation_all]
    exact isInternalSetFormula_all_iff.mpr ⟨hn,ih⟩
  · intro n p hn _hp ih
    rw [internalSetCarrierTranslation_exs]
    exact isInternalSetFormula_exs_iff.mpr ⟨hn,ih⟩

/-- The translated syntax is hereditarily finite whenever its remaining
free names are. The removed carrier name itself need not be hereditarily
finite, and no external standardness of the source context is assumed. -/
theorem IsInternalSetFormula.carrierTranslation_mem_cumulativeHierarchy_omega
    {X k n p : V} (hp : IsInternalSetFormula (insert k X) n p)
    (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetCarrierTranslation k p ∈ cumulativeHierarchy (ω : V) :=
  hp.carrierTranslation_formula.mem_cumulativeHierarchy_omega_of_free_codes hX

/-- The deterministic raw translation is a genuine carrier-elimination
certificate on every native membership-bounded formula. The proof is native
bounded-formula induction, including internally nonstandard contexts and
depths. Raw quantifiers and their guards are preserved, not normalized by
testing semantic truth or by recognizing bounded syntax in the translator. -/
theorem IsInternalBoundedFormula.carrierTranslation {X k n p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p) :
    IsInternalCarrierElimination k X n p (internalSetCarrierTranslation k p) := by
  apply hp.induction
    (fun n p ↦ IsInternalCarrierElimination k X n p (internalSetCarrierTranslation k p))
    (by
      exact Language.DefinableRel₅.comp (P := IsInternalCarrierElimination)
        (.const k) (.const X) (.projection 0) (.projection 1)
        (Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation)
          (.const k) (.projection 1)))
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_rel]
    refine ⟨internalCarrierAtom_formula hr ht hu,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_rel (hv.mono_carrier hAM) hr ht hu]
    exact (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_nrel]
    refine ⟨internalCarrierNAtom_formula hr ht hu,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_nrel (hv.mono_carrier hAM) hr ht hu]
    exact (internalCarrierNAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n hn
    rw [internalSetCarrierTranslation_verum]
    refine ⟨isInternalSetFormula_verum_iff.mpr hn,?_⟩
    intro A M ε η v _hA hAM hv _hε _hCarrier _hAgree
    exact iff_of_true (internalSetEval_verum (hv.mono_carrier hAM))
      (internalSetEval_verum hv)
  · intro n hn
    rw [internalSetCarrierTranslation_falsum]
    refine ⟨isInternalSetFormula_falsum_iff.mpr hn,?_⟩
    intro A M ε η v _hA _hAM _hv _hε _hCarrier _hAgree
    exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
  · intro n p q hp hq ihp ihq
    rw [internalSetCarrierTranslation_and]
    refine ⟨isInternalSetFormula_and_iff.mpr ⟨ihp.1,ihq.1⟩,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_and (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_and hv ihp.1 ihq.1]
    exact and_congr (ihp.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (ihq.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n p q hp hq ihp ihq
    rw [internalSetCarrierTranslation_or]
    refine ⟨isInternalSetFormula_or_iff.mpr ⟨ihp.1,ihq.1⟩,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_or (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_or hv ihp.1 ihq.1]
    exact or_congr (ihp.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (ihq.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n t p ht hp ih
    refine ⟨translation_ball_formula ht ih.1,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_membershipBall (hv.mono_carrier hAM) ht hp.formula,
      translation_ball_eval hA hv hε hCarrier hAgree ht ih.1]
    constructor
    · intro h x hxA hxt
      have hx := h x (hAM _ hxA) hxt
      rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
      exact (ih.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mp hx
    · intro h x _hxM hxt
      have hxA := translation_term_value_subset hA hv hε hCarrier hAgree ht x hxt
      rw [assignmentPrepend_eq_of_subset hv hxA hAM]
      exact (ih.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr
        (h x hxA hxt)
  · intro n t p ht hp ih
    refine ⟨translation_bex_formula ht ih.1,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_membershipBex (hv.mono_carrier hAM) ht hp.formula,
      translation_bex_eval hA hv hε hCarrier hAgree ht ih.1]
    constructor
    · rintro ⟨x,_hxM,hxt,hx⟩
      have hxA := translation_term_value_subset hA hv hε hCarrier hAgree ht x hxt
      rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
      exact ⟨x,hxA,hxt,(ih.2 A M ε η _ hA hAM (hv.prepend hxA)
        hε hCarrier hAgree).mp hx⟩
    · rintro ⟨x,hxA,hxt,hx⟩
      refine ⟨x,hAM _ hxA,hxt,?_⟩
      rw [assignmentPrepend_eq_of_subset hv hxA hAM]
      exact (ih.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr hx

/-- Literal target grammar for deterministic carrier translation. -/
theorem IsInternalBoundedFormula.carrierTranslation_formula {X k n p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p) :
    IsInternalSetFormula X n (internalSetCarrierTranslation k p) :=
  hp.carrierTranslation.1

/-- Exact deterministic carrier translation between two set-sized
structures. Neither the larger structure nor the smaller one is required
to satisfy a set theory internally. -/
theorem internalSetEval_carrierTranslation {A M X k n ε η v p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p)
    (hA : IsTransitive A) (hAM : A ⊆ M)
    (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M (insert k X) η v p ↔
      InternalSetEval A X ε v (internalSetCarrierTranslation k p) :=
  hp.carrierTranslation.2 A M ε η v hA hAM hv hε hCarrier hAgree

end LO.FirstOrder.SetTheory
