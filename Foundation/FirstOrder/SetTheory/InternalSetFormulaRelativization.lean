module

public import Foundation.FirstOrder.SetTheory.InternalSetNegationSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem relativize_if {k : ℕ} {P : (Fin k → V) → Prop}
    {f g : (Fin k → V) → V} (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f) (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ (fun w ↦ if P w then f w else g w) := by
  have h := ((Language.Definable.retraction hP Fin.succ).and hf).or
    ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply h.of_iff
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases hp : P (w ·.succ) <;> simp [hp]

/-- The parameter is the code of the guard on bound variable zero. Under a
new binder this is always the newest variable, independently of nesting depth. -/
noncomputable def internalSetRelativizeStep (G p h : V) : V :=
  if kpair.π₁ p = (4 : V) then
    internalSetAnd (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (6 : V) then
    internalSetAll (internalSetOr (internalSetNeg G) (h ‘ (kpair.π₂ p))) else
  if kpair.π₁ p = (7 : V) then
    internalSetExs (internalSetAnd G (h ‘ (kpair.π₂ p))) else p

instance internalSetRelativizeStep.definable : ℒₛₑₜ-function₃[V] internalSetRelativizeStep := by
  unfold internalSetRelativizeStep
  apply relativize_if (by definability) (by definability)
  apply relativize_if (by definability) (by definability)
  apply relativize_if (by definability) (by definability)
  apply relativize_if (by definability) (by definability) (by definability)

/-- Relativization of arbitrary native NNF formula codes to a unary predicate.
The recursion is internal to ZF, including for nonstandard formula depths. -/
noncomputable def internalSetRelativize (G p : V) : V :=
  rankRecursion (internalSetRelativizeStep G) (by definability) p

instance internalSetRelativize.definable : ℒₛₑₜ-function₂[V] internalSetRelativize :=
  rankRecursion_parameter_definable internalSetRelativizeStep internalSetRelativizeStep.definable

private noncomputable def relativizeHistory (G p : V) : V :=
  classFunctionRestriction (internalSetRelativize G) (by definability) (cumulativeHierarchy (rank p))

private theorem relativize_eq (G p : V) :
    internalSetRelativize G p = internalSetRelativizeStep G p (relativizeHistory G p) :=
  rankRecursion_eq (internalSetRelativizeStep G) (by definability) p

private theorem relativizeHistory_value {G p c : V} (hc : rank c ∈ rank p) :
    (relativizeHistory G p) ‘ c = internalSetRelativize G c :=
  rankRecursion_history_value (internalSetRelativizeStep G) (by definability) hc

@[simp] theorem internalSetRelativize_rel (G r t u : V) :
    internalSetRelativize G (internalSetRel r t u) = internalSetRel r t u := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetRel]

@[simp] theorem internalSetRelativize_nrel (G r t u : V) :
    internalSetRelativize G (internalSetNRel r t u) = internalSetNRel r t u := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetNRel]

@[simp] theorem internalSetRelativize_verum (G : V) :
    internalSetRelativize G internalSetVerum = internalSetVerum := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetVerum]

@[simp] theorem internalSetRelativize_falsum (G : V) :
    internalSetRelativize G internalSetFalsum = internalSetFalsum := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetFalsum]

@[simp] theorem internalSetRelativize_and (G p q : V) :
    internalSetRelativize G (internalSetAnd p q) =
      internalSetAnd (internalSetRelativize G p) (internalSetRelativize G q) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetAnd p q) h = internalSetAnd (h ‘ p) (h ‘ q) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetAnd]
  rw [h, relativizeHistory_value (rank_lt_internalSetAnd_left p q),
    relativizeHistory_value (rank_lt_internalSetAnd_right p q)]

@[simp] theorem internalSetRelativize_or (G p q : V) :
    internalSetRelativize G (internalSetOr p q) =
      internalSetOr (internalSetRelativize G p) (internalSetRelativize G q) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetOr p q) h = internalSetOr (h ‘ p) (h ‘ q) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetOr]
  rw [h, relativizeHistory_value (rank_lt_internalSetOr_left p q),
    relativizeHistory_value (rank_lt_internalSetOr_right p q)]

@[simp] theorem internalSetRelativize_all (G p : V) :
    internalSetRelativize G (internalSetAll p) =
      internalSetAll (internalSetOr (internalSetNeg G) (internalSetRelativize G p)) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetAll p) h =
    internalSetAll (internalSetOr (internalSetNeg G) (h ‘ p)) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetAll]
  rw [h, relativizeHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem internalSetRelativize_exs (G p : V) :
    internalSetRelativize G (internalSetExs p) =
      internalSetExs (internalSetAnd G (internalSetRelativize G p)) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetExs p) h =
    internalSetExs (internalSetAnd G (h ‘ p)) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetExs]
  rw [h, relativizeHistory_value (rank_lt_internalSetExs p)]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_context_weaken {X n m t : V} (ht : IsInternalSetTerm X n t)
    (hm : m ∈ (ω : V)) (hle : n ⊆ m) : IsInternalSetTerm X m t := by
  refine ⟨hm, ?_⟩
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hle _ hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

/-- Adding unused slots after the bound variables does not change the raw
code. In particular a unary guard on variable zero can be reused under
arbitrarily many enclosing quantifiers without shifting that variable. -/
theorem IsInternalSetFormula.mono_bound {X n m p : V} (hp : IsInternalSetFormula X n p)
    (hm : m ∈ (ω : V)) (hle : n ⊆ m) : IsInternalSetFormula X m p := by
  have hLift {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hab : a ⊆ b) :
      succ a ⊆ succ b := by
    letI := IsOrdinal.nat ha
    letI := IsOrdinal.nat hb
    rcases IsOrdinal.subset_iff.mp hab with rfl | h
    · exact subset_refl _
    · exact subset_trans (IsOrdinal.succ_subset_of_mem h) (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx))
  suffices ∀ m ∈ (ω : V), n ⊆ m → IsInternalSetFormula X m p from this m hm hle
  refine IsInternalSetFormula.induction
    (fun n p ↦ ∀ m ∈ (ω : V), n ⊆ m → IsInternalSetFormula X m p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _ _ _ _ _ hr ht hu _ hm h
    exact isInternalSetFormula_rel_iff.mpr ⟨hm, hr, term_context_weaken ht hm h, term_context_weaken hu hm h⟩
  · intro _ _ _ _ _ hr ht hu _ hm h
    exact isInternalSetFormula_nrel_iff.mpr ⟨hm, hr, term_context_weaken ht hm h, term_context_weaken hu hm h⟩
  · intro _ _ _ hm _
    exact isInternalSetFormula_verum_iff.mpr hm
  · intro _ _ _ hm _
    exact isInternalSetFormula_falsum_iff.mpr hm
  · intro _ _ _ _ _ ha hb m hm h
    exact isInternalSetFormula_and_iff.mpr ⟨ha m hm h, hb m hm h⟩
  · intro _ _ _ _ _ ha hb m hm h
    exact isInternalSetFormula_or_iff.mpr ⟨ha m hm h, hb m hm h⟩
  · intro _ _ hn _ ih m hm h
    exact isInternalSetFormula_all_iff.mpr ⟨hm, ih (succ m) (ω_succ_closed hm) (hLift hn hm h)⟩
  · intro _ _ hn _ ih m hm h
    exact isInternalSetFormula_exs_iff.mpr ⟨hm, ih (succ m) (ω_succ_closed hm) (hLift hn hm h)⟩

/-- The relativizer preserves the native grammar in every context. -/
theorem IsInternalSetFormula.relativize {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula X (1 : V) G) : IsInternalSetFormula X n (internalSetRelativize G p) := by
  have hG' {k : V} (hk : k ∈ (ω : V)) : IsInternalSetFormula X (succ k) G := by
    letI := IsOrdinal.nat hk
    apply hG.mono_bound (ω_succ_closed hk)
    intro a ha
    have ha0 : a = (∅ : V) := by simpa only [one_def, mem_singleton_iff] using ha
    exact ha0 ▸ IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩
  refine IsInternalSetFormula.induction
    (fun n p ↦ IsInternalSetFormula X n (internalSetRelativize G p)) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _ _ _ _ hn hr ht hu
    rw [internalSetRelativize_rel, isInternalSetFormula_rel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro _ _ _ _ hn hr ht hu
    rw [internalSetRelativize_nrel, isInternalSetFormula_nrel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro _ hn
    simpa only [internalSetRelativize_verum, isInternalSetFormula_verum_iff] using hn
  · intro _ hn
    simpa only [internalSetRelativize_falsum, isInternalSetFormula_falsum_iff] using hn
  · intro _ _ _ _ _ ih jh
    simpa only [internalSetRelativize_and, isInternalSetFormula_and_iff] using And.intro ih jh
  · intro _ _ _ _ _ ih jh
    simpa only [internalSetRelativize_or, isInternalSetFormula_or_iff] using And.intro ih jh
  · intro _ _ hn _ ih
    rw [internalSetRelativize_all, isInternalSetFormula_all_iff, isInternalSetFormula_or_iff]
    exact ⟨hn, (hG' hn).neg, ih⟩
  · intro _ _ hn _ ih
    rw [internalSetRelativize_exs, isInternalSetFormula_exs_iff, isInternalSetFormula_and_iff]
    exact ⟨hn, hG' hn, ih⟩

/-- Relativization respects the syntactic dual used in the Tait rules. -/
theorem internalSetRelativize_neg {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula X (1 : V) G) :
    internalSetRelativize G (internalSetNeg p) = internalSetNeg (internalSetRelativize G p) := by
  refine IsInternalSetFormula.induction
    (fun _ p ↦ internalSetRelativize G (internalSetNeg p) = internalSetNeg (internalSetRelativize G p))
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intro _ _ _ _ _ ih jh; simp only [internalSetNeg_and, internalSetRelativize_or, internalSetRelativize_and, ih, jh]
  · intro _ _ _ _ _ ih jh; simp only [internalSetNeg_or, internalSetRelativize_and, internalSetRelativize_or, ih, jh]
  · intro _ _ _ _ ih; simp only [internalSetNeg_all, internalSetRelativize_all, internalSetRelativize_exs,
      internalSetNeg_or, internalSetNeg_neg hG, ih]
  · intro _ _ _ _ ih; simp only [internalSetNeg_exs, internalSetRelativize_exs, internalSetRelativize_all,
      internalSetNeg_and, ih]

end LO.FirstOrder.SetTheory
