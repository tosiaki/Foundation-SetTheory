module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaRelativization
public import Foundation.FirstOrder.SetTheory.InternalSetSmallReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_bound_prefix {X n m t ε v w : V} (ht : IsInternalSetTerm X n t)
    (hm : m ∈ (ω : V)) (hle : n ⊆ m) (hAgree : ∀ i ∈ n, v ‘ i = w ‘ i) :
    IsInternalSetTerm X m t ∧ internalSetTermValue ε v t = internalSetTermValue ε w t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact ⟨⟨hm,Or.inl ⟨i,hle i hi,rfl⟩⟩,by simp only [internalSetTermValue_bvar,hAgree i hi]⟩
  · exact ⟨⟨hm,Or.inr ⟨i,hi,rfl⟩⟩,by simp only [internalSetTermValue_fvar]⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem assignment_lift_inclusion {n m : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hle : n ⊆ m) :
    succ n ⊆ succ m := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat hm
  rcases IsOrdinal.subset_iff.mp hle with rfl | h
  · exact subset_refl _
  · exact subset_trans (IsOrdinal.succ_subset_of_mem h) (fun _ hi ↦ mem_succ_iff.mpr (.inr hi))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem assignment_prepend_agree {A n m v w a : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w)
    (hle : n ⊆ m) (hAgree : ∀ i ∈ n, v ‘ i = w ‘ i) (ha : a ∈ A) :
    ∀ i ∈ succ n, (assignmentPrepend A n a v) ‘ i = (assignmentPrepend A m a w) ‘ i := by
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
  · rw [assignmentPrepend_zero hv ha,assignmentPrepend_zero hw ha]
  · rw [assignmentPrepend_succ hv ha hj,assignmentPrepend_succ hw ha (hle _ hj),hAgree j hj]

/-- Adding unused slots to a native bound assignment preserves evaluation,
even if the original context and formula have nonstandard internal length. -/
theorem internalSetEval_of_bound_prefix {A X ε n m p v w : V} (hp : IsInternalSetFormula X n p)
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w)
    (hle : n ⊆ m) (hAgree : ∀ i ∈ n, v ‘ i = w ‘ i) :
    InternalSetEval A X ε v p ↔ InternalSetEval A X ε w p := by
  suffices ∀ m v w : V, IsInternalAssignment A n v → IsInternalAssignment A m w →
      n ⊆ m → (∀ i ∈ n, v ‘ i = w ‘ i) →
        (InternalSetEval A X ε v p ↔ InternalSetEval A X ε w p) from
    this m v w hv hw hle hAgree
  refine IsInternalSetFormula.induction (fun n p ↦ ∀ m v w : V,
    IsInternalAssignment A n v → IsInternalAssignment A m w → n ⊆ m →
      (∀ i ∈ n, v ‘ i = w ‘ i) → (InternalSetEval A X ε v p ↔ InternalSetEval A X ε w p))
    (by
      iterate 3 apply Language.Definable.all
      iterate 4 (apply Language.Definable.imp; · definability)
      apply Language.Definable.biconditional
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 1) (.projection 4)
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 0) (.projection 4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu m v w hv hw hle h
    obtain ⟨ht',het⟩ := term_bound_prefix (ε := ε) ht hw.1 hle h
    obtain ⟨hu',heu⟩ := term_bound_prefix (ε := ε) hu hw.1 hle h
    rw [internalSetEval_rel hv hr ht hu,internalSetEval_rel hw hr ht' hu']
    unfold InternalSetAtomicTruth
    rw [het,heu]
  · intro n r t u _ hr ht hu m v w hv hw hle h
    obtain ⟨ht',het⟩ := term_bound_prefix (ε := ε) ht hw.1 hle h
    obtain ⟨hu',heu⟩ := term_bound_prefix (ε := ε) hu hw.1 hle h
    rw [internalSetEval_nrel hv hr ht hu,internalSetEval_nrel hw hr ht' hu']
    unfold InternalSetAtomicTruth
    rw [het,heu]
  · intro n _ m v w hv hw _ _
    exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hw)
  · intro n _ m v w _ _ _ _
    simp only [internalSetEval_falsum]
  · intro n p q hp hq ih jh m v w hv hw hle h
    rw [internalSetEval_and hv hp hq, internalSetEval_and hw (hp.mono_bound hw.1 hle) (hq.mono_bound hw.1 hle),
      ih _ _ _ hv hw hle h,jh _ _ _ hv hw hle h]
  · intro n p q hp hq ih jh m v w hv hw hle h
    rw [internalSetEval_or hv hp hq, internalSetEval_or hw (hp.mono_bound hw.1 hle) (hq.mono_bound hw.1 hle),
      ih _ _ _ hv hw hle h,jh _ _ _ hv hw hle h]
  · intro n p hn hp ih m v w hv hw hle h
    have hle' := assignment_lift_inclusion hn hw.1 hle
    rw [internalSetEval_all hv hp,internalSetEval_all hw (hp.mono_bound (ω_succ_closed hw.1) hle')]
    exact forall_congr' (fun a ↦ forall_congr' (fun ha ↦ ih _ _ _ (hv.prepend ha)
      (hw.prepend ha) hle' (assignment_prepend_agree hv hw hle h ha)))
  · intro n p hn hp ih m v w hv hw hle h
    have hle' := assignment_lift_inclusion hn hw.1 hle
    rw [internalSetEval_exs hv hp,internalSetEval_exs hw (hp.mono_bound (ω_succ_closed hw.1) hle')]
    exact exists_congr (fun a ↦ and_congr_right (fun ha ↦ ih _ _ _ (hv.prepend ha)
      (hw.prepend ha) hle' (assignment_prepend_agree hv hw hle h ha)))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem unary_bound_inclusion {n : V} (hn : n ∈ (ω : V)) : (1 : V) ⊆ succ n := by
  letI := IsOrdinal.nat hn
  intro a ha
  have h0 : a = (∅ : V) := by simpa only [one_def,mem_singleton_iff] using ha
  exact h0 ▸ IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩

/-- A unary guard at an arbitrary binder depends on the new value, not on
the other slots of the current assignment. -/
theorem internalSetEval_unaryGuard_iff {A X ε n G v a : V}
    (hG : IsInternalSetFormula X (1 : V) G) (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    InternalSetEval A X ε (assignmentPrepend A n a v) G ↔ InternalSetUnaryTruth A X ε G a := by
  let v0 := IsInternalAssignment.empty A
  symm
  apply internalSetEval_of_bound_prefix hG (v0.prepend ha) (hv.prepend ha) (unary_bound_inclusion hv.1)
  intro i hi
  have h0 : i = (0 : V) := by simpa only [zero_def,one_def,mem_singleton_iff] using hi
  rw [h0,assignmentPrepend_zero v0 ha,assignmentPrepend_zero hv ha]

/-- Native semantic correctness of the guarded translation. The carrier
on the right is the actual set cut out by the guard in A. Both the
formula and the guard may be nonstandard; no uniform predicate for
truth in a proper class is used. -/
theorem internalSetEval_relativize_iff {A X ε n p G v : V}
    (hp : IsInternalSetFormula X n p) (hG : IsInternalSetFormula X (1 : V) G)
    (hv : IsInternalAssignment (internalSetDefinedSubset A X ε G) n v) :
    InternalSetEval A X ε v (internalSetRelativize G p) ↔
      InternalSetEval (internalSetDefinedSubset A X ε G) X ε v p := by
  classical
  let B := internalSetDefinedSubset A X ε G
  have hBA : B ⊆ A := internalSetDefinedSubset_subset _ _ _ _
  have up {n v : V} (h : IsInternalAssignment B n v) : IsInternalAssignment A n v :=
    ⟨h.1,mem_function_of_mem_function_of_subset h.2 hBA⟩
  have guard {n v a : V} (h : IsInternalAssignment A n v) (ha : a ∈ A) :
      InternalSetEval A X ε (assignmentPrepend A n a v) G ↔ a ∈ B := by
    rw [internalSetEval_unaryGuard_iff hG h ha]
    exact ⟨fun h ↦ mem_internalSetDefinedSubset.mpr ⟨ha,h⟩,fun h ↦ (mem_internalSetDefinedSubset.mp h).2⟩
  have gh {n : V} (hn : n ∈ (ω : V)) : IsInternalSetFormula X (succ n) G :=
    hG.mono_bound (ω_succ_closed hn) (unary_bound_inclusion hn)
  suffices ∀ v : V, IsInternalAssignment B n v → (InternalSetEval A X ε v (internalSetRelativize G p) ↔
      InternalSetEval B X ε v p) from this v hv
  refine IsInternalSetFormula.induction (fun n p ↦ ∀ v : V, IsInternalAssignment B n v →
    (InternalSetEval A X ε v (internalSetRelativize G p) ↔ InternalSetEval B X ε v p))
    (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · definability
      apply Language.Definable.biconditional
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 0) (Language.DefinableFunction₂.comp (F := internalSetRelativize) (.const G) (.projection 2))
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const B) (.const X) (.const ε)
          (.projection 0) (.projection 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu v hv
    rw [internalSetRelativize_rel, internalSetEval_rel (up hv) hr ht hu, internalSetEval_rel hv hr ht hu]
  · intro n r t u _ hr ht hu v hv
    rw [internalSetRelativize_nrel, internalSetEval_nrel (up hv) hr ht hu, internalSetEval_nrel hv hr ht hu]
  · intro _ _ v hv
    rw [internalSetRelativize_verum]
    exact iff_of_true (internalSetEval_verum (up hv)) (internalSetEval_verum hv)
  · intro _ _ _ _
    simp only [internalSetRelativize_falsum,internalSetEval_falsum]
  · intro n p q hp hq ih jh v hv
    rw [internalSetRelativize_and,internalSetEval_and (up hv) (hp.relativize hG) (hq.relativize hG),
      internalSetEval_and hv hp hq,ih v hv,jh v hv]
  · intro n p q hp hq ih jh v hv
    rw [internalSetRelativize_or,internalSetEval_or (up hv) (hp.relativize hG) (hq.relativize hG),
      internalSetEval_or hv hp hq,ih v hv,jh v hv]
  · intro n p hn hp ih v hv
    have hR := hp.relativize hG
    have hGU := gh hn
    rw [internalSetRelativize_all, internalSetEval_all (up hv) (isInternalSetFormula_or_iff.mpr ⟨hGU.neg,hR⟩),
      internalSetEval_all hv hp]
    constructor
    · intro h a ha
      have haA := hBA a ha
      have hres := h a haA
      rw [internalSetEval_or ((up hv).prepend haA) hGU.neg hR,
        internalSetEval_neg ((up hv).prepend haA) hGU,guard (up hv) haA] at hres
      apply (ih _ (hv.prepend ha)).mp
      rw [assignmentPrepend_eq_of_carrier_subset hBA hv ha]
      exact hres.resolve_left (not_not_intro ha)
    · intro h a ha
      rw [internalSetEval_or ((up hv).prepend ha) hGU.neg hR,
        internalSetEval_neg ((up hv).prepend ha) hGU,guard (up hv) ha]
      by_cases hB : a ∈ B
      · right
        rw [← assignmentPrepend_eq_of_carrier_subset hBA hv hB]
        exact (ih _ (hv.prepend hB)).mpr (h a hB)
      · exact Or.inl hB
  · intro n p hn hp ih v hv
    have hR := hp.relativize hG
    have hGU := gh hn
    rw [internalSetRelativize_exs,internalSetEval_exs (up hv) (isInternalSetFormula_and_iff.mpr ⟨hGU,hR⟩),
      internalSetEval_exs hv hp]
    constructor
    · rintro ⟨a,ha,h⟩
      rw [internalSetEval_and ((up hv).prepend ha) hGU hR,guard (up hv) ha] at h
      obtain ⟨hB,hbody⟩ := h
      refine ⟨a,hB,(ih _ (hv.prepend hB)).mp ?_⟩
      rwa [assignmentPrepend_eq_of_carrier_subset hBA hv hB]
    · rintro ⟨a,hB,hbody⟩
      have ha := hBA a hB
      refine ⟨a,ha,?_⟩
      rw [internalSetEval_and ((up hv).prepend ha) hGU hR,guard (up hv) ha,
        ← assignmentPrepend_eq_of_carrier_subset hBA hv hB]
      exact ⟨hB,(ih _ (hv.prepend hB)).mpr hbody⟩

/-- Sentence-level form, including when the interpreted domain is empty. -/
theorem internalSetSatisfies_relativize_iff {A p G : V} (hp : IsInternalSetSentence p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetSatisfies A (internalSetRelativize G p) ↔
      internalSetSatisfies (internalSetDefinedSubset A ∅ ∅ G) p :=
  internalSetEval_relativize_iff hp hG (IsInternalAssignment.empty _)

end LO.FirstOrder.SetTheory
