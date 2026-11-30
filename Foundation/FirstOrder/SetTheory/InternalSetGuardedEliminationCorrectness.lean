module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedElimination
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem guardedCorrectness_term_without_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1,?_⟩
  rcases hz.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i,hi,rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem guardedCorrectness_shift_eq_hole_iff {X s n u : V}
    (hu : IsInternalSetTerm X n u) :
    internalSetTermShift u = internalSetFvar s ↔ u = internalSetFvar s := by
  rcases hu.2 with ⟨i,_hi,rfl⟩ | ⟨i,_hi,rfl⟩
  · rw [internalSetTermShift_bvar]
    simp [internalSetBvar,internalSetFvar]
  · rw [internalSetTermShift_fvar]

/-- Every internally finite binder lift preserves the actual operation
argument map. Initial n is explicitly natural: an empty-domain term map
alone would not imply this. -/
theorem internalSetGuardedEliminationTermsAt_mem_function
    {k s X n t d : V} (_hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d ∈
      internalSetTerms X
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) ^ k := by
  let q := internalSetGuardedEliminationSeed s X n t
  letI : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationTermsAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTermsAt)
      (.const q) (.projection 0)
  letI : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationContextAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
      (.const q) (.projection 0)
  have hAll : ∀ d ∈ (ω : V), internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k := by
    apply naturalNumber_induction (P := fun d ↦ internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k) (by definability)
    · simpa only [internalSetGuardedEliminationTermsAt_zero,
        internalSetGuardedEliminationContextAt_zero,q,internalSetGuardedEliminationSeed,
        kpair.π₁_kpair,kpair.π₂_kpair] using ht
    · intro i hi ih
      rw [internalSetGuardedEliminationTermsAt_succ q hi,
        internalSetGuardedEliminationContextAt_succ q hi]
      simpa only [q,internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair] using
        internalSetShiftMap_mem_function ih
  exact hAll d hd

variable {k : V} {F : V → V} {E : V → V → V → V → V}
variable [ℒₛₑₜ-function₄[V] E]

/-- Native bounded grammar at any native binder depth. This induction is
purely syntactic: it needs definability of E, not definability of F. -/
theorem internalSetGuardedElimination_boundedAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalSetGuardedEliminationAt E s X n t d p) := by
  let q := internalSetGuardedEliminationSeed s X n t
  letI : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationContextAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
      (.const q) (.projection 0)
  letI : ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationAt E s X n t) :=
    internalSetGuardedEliminationAt_parameter_definable E s X n t
  have hAll : ∀ a ∈ (ω : V),
      internalSetGuardedEliminationContextAt q d = internalSetGuardedEliminationContextAt q a →
      IsInternalBoundedFormula X (internalSetGuardedEliminationContextAt q d)
        (internalSetGuardedEliminationAt E s X n t a p) := by
    apply hp.induction (fun m p ↦ ∀ a ∈ (ω : V),
      m = internalSetGuardedEliminationContextAt q a →
      IsInternalBoundedFormula X m (internalSetGuardedEliminationAt E s X n t a p)) (by definability)
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_rel E ha]
      exact hE.atom_bounded hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_nrel E ha]
      exact hE.natom_bounded hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m hm a ha he
      subst m
      rw [internalSetGuardedEliminationAt_verum E ha]
      exact .verum hm
    · intro m hm a ha he
      subst m
      rw [internalSetGuardedEliminationAt_falsum E ha]
      exact .falsum hm
    · intro m p r _hp _hr ihp ihr a ha hm
      rw [internalSetGuardedEliminationAt_and E ha]
      exact (ihp a ha hm).and (ihr a ha hm)
    · intro m p r _hp _hr ihp ihr a ha hm
      rw [internalSetGuardedEliminationAt_or E ha]
      exact (ihp a ha hm).or (ihr a ha hm)
    · intro m u p hu _hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      rw [internalSetGuardedEliminationAt_membershipBall E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [if_pos hGuard]
        exact hE.ball_bounded (internalSetGuardedEliminationTermsAt_mem_function hn ht ha) hChild
      · rw [if_neg hGuard]
        exact hChild.ball (guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h)))
    · intro m u p hu _hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      rw [internalSetGuardedEliminationAt_membershipBex E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [if_pos hGuard]
        exact hE.bounded (internalSetGuardedEliminationTermsAt_mem_function hn ht ha) hChild
      · rw [if_neg hGuard]
        exact hChild.bex (guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h)))
  exact hAll d hd rfl

/-- The requested depth-zero output preserves native bounded grammar,
without any definability hypothesis on the semantic operation F. -/
theorem internalSetGuardedElimination_bounded
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetGuardedElimination E s X n t p) := by
  have hp' : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) 0) p := by
    simpa only [internalSetGuardedEliminationContextAt_zero,internalSetGuardedEliminationSeed,
      kpair.π₁_kpair,kpair.π₂_kpair] using hp
  simpa only [internalSetGuardedElimination,internalSetGuardedEliminationContextAt_zero,
    internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair] using
      internalSetGuardedElimination_boundedAt hE hp.context_mem_omega ht zero_mem_ω hp'

/-- Actual output-code HF at every native depth requires only pointwise
HF ordinary names. It does not assert that the full depth table or a
finite production certificate is HF. -/
theorem internalSetGuardedElimination_mem_cumulativeHierarchy_omegaAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetGuardedElimination_boundedAt hE hn ht hd hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

theorem internalSetGuardedElimination_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetGuardedElimination E s X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetGuardedElimination_bounded hE hp ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

variable [ℒₛₑₜ-function₁[V] F]

/-- Exact free-hole semantics at arbitrary native binder depth. The
semantic induction predicate uses definability of F; the raw program and
the preceding grammar/HF theorems do not. -/
theorem internalSetGuardedElimination_eliminatesAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalSetOperationElimination F s X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d) p
      (internalSetGuardedEliminationAt E s X n t d p) := by
  let q := internalSetGuardedEliminationSeed s X n t
  letI : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationContextAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
      (.const q) (.projection 0)
  letI : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationTermsAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTermsAt)
      (.const q) (.projection 0)
  letI : ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationAt E s X n t) :=
    internalSetGuardedEliminationAt_parameter_definable E s X n t
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin 3 → V ↦
      IsInternalSetOperationElimination F s X (w 1)
        (internalSetGuardedEliminationTermsAt q (w 0)) (w 2)
        (internalSetGuardedEliminationAt E s X n t (w 0) (w 2))) := by
    apply Language.Definable.substitution
      (f := ![(fun _ : Fin 3 → V ↦ s),(fun _ ↦ X),(fun w ↦ w 1),
        (fun w ↦ internalSetGuardedEliminationTermsAt q (w 0)),(fun w ↦ w 2),
        (fun w ↦ internalSetGuardedEliminationAt E s X n t (w 0) (w 2))])
      (IsInternalSetOperationElimination.definable F)
    intro i
    fin_cases i
    · exact .const s
    · exact .const X
    · exact .projection 1
    · exact Language.DefinableFunction₁.comp
        (F := internalSetGuardedEliminationTermsAt q) (.projection 0)
    · exact .projection 2
    · exact Language.DefinableFunction₂.comp
        (F := internalSetGuardedEliminationAt E s X n t) (.projection 0) (.projection 2)
  have hNat : Language.Definable ℒₛₑₜ (fun w : Fin 3 → V ↦ w 0 ∈ (ω : V)) := by
    definability
  have hCtx : Language.Definable ℒₛₑₜ (fun w : Fin 3 → V ↦
      w 1 = internalSetGuardedEliminationContextAt q (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 1)
      (Language.DefinableFunction₁.comp
        (F := internalSetGuardedEliminationContextAt q) (.projection 0))
  have hP : ℒₛₑₜ-relation[V] (fun m p ↦ ∀ a ∈ (ω : V),
      m = internalSetGuardedEliminationContextAt q a →
      IsInternalSetOperationElimination F s X m (internalSetGuardedEliminationTermsAt q a) p
        (internalSetGuardedEliminationAt E s X n t a p)) :=
    Language.Definable.all (hNat.imp (hCtx.imp hR))
  have hAll : ∀ a ∈ (ω : V),
      internalSetGuardedEliminationContextAt q d = internalSetGuardedEliminationContextAt q a →
      IsInternalSetOperationElimination F s X (internalSetGuardedEliminationContextAt q d)
        (internalSetGuardedEliminationTermsAt q a) p
        (internalSetGuardedEliminationAt E s X n t a p) := by
    apply hp.induction (fun m p ↦ ∀ a ∈ (ω : V),
      m = internalSetGuardedEliminationContextAt q a →
      IsInternalSetOperationElimination F s X m (internalSetGuardedEliminationTermsAt q a) p
        (internalSetGuardedEliminationAt E s X n t a p)) hP
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_rel E ha]
      exact hE.atom_eliminates hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_nrel E ha]
      exact hE.natom_eliminates hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m hm a ha he
      rw [internalSetGuardedEliminationAt_verum E ha]
      refine ⟨.verum hm,?_⟩
      intro M ε η v _hM _hC _hε hv _hHole _hAgree
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hv)
    · intro m hm a ha he
      rw [internalSetGuardedEliminationAt_falsum E ha]
      refine ⟨.falsum hm,?_⟩
      intro M ε η v _hM _hC _hε _hv _hHole _hAgree
      exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
    · intro m p r hp hr ihp ihr a ha hm
      have hLeft := ihp a ha hm
      have hRight := ihr a ha hm
      rw [internalSetGuardedEliminationAt_and E ha]
      refine ⟨hLeft.1.and hRight.1,?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_and hv hLeft.1.formula hRight.1.formula,
        internalSetEval_and hv hp.formula hr.formula]
      exact and_congr (hLeft.2 M ε η v hM hC hε hv hHole hAgree)
        (hRight.2 M ε η v hM hC hε hv hHole hAgree)
    · intro m p r hp hr ihp ihr a ha hm
      have hLeft := ihp a ha hm
      have hRight := ihr a ha hm
      rw [internalSetGuardedEliminationAt_or E ha]
      refine ⟨hLeft.1.or hRight.1,?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_or hv hLeft.1.formula hRight.1.formula,
        internalSetEval_or hv hp.formula hr.formula]
      exact or_congr (hLeft.2 M ε η v hM hC hε hv hHole hAgree)
        (hRight.2 M ε η v hM hC hε hv hHole hAgree)
    · intro m u p hu hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      have hTerms : internalSetGuardedEliminationTermsAt q (succ a) =
          internalSetShiftMap X (internalSetGuardedEliminationContextAt q a)
            (internalSetGuardedEliminationTermsAt q a) := by
        simpa only [q,internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair] using
          internalSetGuardedEliminationTermsAt_succ q ha
      rw [hTerms] at hChild
      have htA := internalSetGuardedEliminationTermsAt_mem_function (s := s) hn ht ha
      rw [internalSetGuardedEliminationAt_membershipBall E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [if_pos hGuard]
        refine ⟨hE.ball_bounded htA hChild.1,?_⟩
        have huS := (guardedCorrectness_shift_eq_hole_iff hu).mp hGuard
        subst u
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hE.ball_eval htA hChild.1 hM hC hε hv,
          internalSetEval_membershipBall hv hu hp.formula,internalSetTermValue_fvar,hHole]
        apply forall_congr'
        intro x
        apply imp_congr_right
        intro hx
        apply imp_congr_right
        intro _hF
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
      · rw [if_neg hGuard]
        have hu' := guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h))
        refine ⟨hChild.1.ball hu',?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBall hv hu' hChild.1.formula,
          internalSetEval_membershipBall hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply forall_congr'
        intro x
        apply imp_congr_right
        intro hx
        apply imp_congr_right
        intro _hU
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
    · intro m u p hu hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      have hTerms : internalSetGuardedEliminationTermsAt q (succ a) =
          internalSetShiftMap X (internalSetGuardedEliminationContextAt q a)
            (internalSetGuardedEliminationTermsAt q a) := by
        simpa only [q,internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair] using
          internalSetGuardedEliminationTermsAt_succ q ha
      rw [hTerms] at hChild
      have htA := internalSetGuardedEliminationTermsAt_mem_function (s := s) hn ht ha
      rw [internalSetGuardedEliminationAt_membershipBex E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [if_pos hGuard]
        refine ⟨hE.bounded htA hChild.1,?_⟩
        have huS := (guardedCorrectness_shift_eq_hole_iff hu).mp hGuard
        subst u
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hE.eval htA hChild.1 hM hC hε hv,
          internalSetEval_membershipBex hv hu hp.formula,internalSetTermValue_fvar,hHole]
        apply exists_congr
        intro x
        apply and_congr_right
        intro hx
        apply and_congr_right
        intro _hF
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
      · rw [if_neg hGuard]
        have hu' := guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h))
        refine ⟨hChild.1.bex hu',?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBex hv hu' hChild.1.formula,
          internalSetEval_membershipBex hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply exists_congr
        intro x
        apply and_congr_right
        intro hx
        apply and_congr_right
        intro _hU
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
  exact hAll d hd rfl

/-- Depth-zero correctness is the existing exact native elimination
contract, now for the specified deterministic output. -/
theorem internalSetGuardedElimination_eliminates
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t p
      (internalSetGuardedElimination E s X n t p) := by
  have hp' : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) 0) p := by
    simpa only [internalSetGuardedEliminationContextAt_zero,internalSetGuardedEliminationSeed,
      kpair.π₁_kpair,kpair.π₂_kpair] using hp
  simpa only [internalSetGuardedElimination,internalSetGuardedEliminationContextAt_zero,
    internalSetGuardedEliminationTermsAt_zero,internalSetGuardedEliminationSeed,
    kpair.π₁_kpair,kpair.π₂_kpair] using
      internalSetGuardedElimination_eliminatesAt hE hp.context_mem_omega ht zero_mem_ω hp'

theorem internalSetGuardedElimination_eval
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p M ε η v : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (hHole : η ‘ s = F (internalSetSubstitutionValues M ε v t))
    (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M X ε v (internalSetGuardedElimination E s X n t p) ↔
      InternalSetEval M (insert s X) η v p :=
  (internalSetGuardedElimination_eliminates hE hp ht).2 M ε η v hM hC hε hv hHole hAgree

end LO.FirstOrder.SetTheory
