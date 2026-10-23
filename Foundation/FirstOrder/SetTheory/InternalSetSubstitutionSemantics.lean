module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private instance substContextAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance substBoundAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstBoundAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance substFreeAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstFreeAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance substValues_parameter_definable (A ε : V) :
    ℒₛₑₜ-function₂[V] (internalSetSubstitutionValues A ε) :=
  Language.DefinableFunction₄.comp (F := internalSetSubstitutionValues)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.const ε)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)

variable [V ⊧ₘ* 𝗭𝗙]

private instance truthAssignments_carrier_definable (A : V) :
    ℒₛₑₜ-function₃[V] (internalSetTruthAssignments A) :=
  Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)

/-- Capture-avoiding substitution preserves the native formula grammar.
The statement covers every native binder depth, not only standard depths
or quotations of external syntax. -/
theorem IsInternalSetFormula.substAt {X n p Y m b f k : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) :
    IsInternalSetFormula Y (internalSetSubstContextAt Y m b f k)
      (internalSetSubstAt Y m b f k p) := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstContextAt Y m b f k ∈ (ω : V) →
      internalSetSubstBoundAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
      internalSetSubstFreeAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
      IsInternalSetFormula Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstAt Y m b f k p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ k ∈ (ω : V),
        internalSetSubstContextAt Y m b f k ∈ (ω : V) →
        internalSetSubstBoundAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
        internalSetSubstFreeAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
        IsInternalSetFormula Y (internalSetSubstContextAt Y m b f k)
          (internalSetSubstAt Y m b f k p)) (by definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_rel hk, isInternalSetFormula_rel_iff]
      exact ⟨hm, hr, ht.subst hb hf, hu.subst hb hf⟩
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_nrel hk, isInternalSetFormula_nrel_iff]
      exact ⟨hm, hr, ht.subst hb hf, hu.subst hb hf⟩
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_verum hk, isInternalSetFormula_verum_iff]
      exact hm
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_falsum hk, isInternalSetFormula_falsum_iff]
      exact hm
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_and hk, isInternalSetFormula_and_iff]
      exact ⟨ihp k hk hm hb hf, ihq k hk hm hb hf⟩
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_or hk, isInternalSetFormula_or_iff]
      exact ⟨ihp k hk hm hb hf, ihq k hk hm hb hf⟩
    · intro n p hn _hp ih k hk hm hb hf
      rw [internalSetSubstAt_all hk, isInternalSetFormula_all_iff]
      refine ⟨hm, ?_⟩
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function hn hm hb)
        (internalSetShiftMap_mem_function hf)
    · intro n p hn _hp ih k hk hm hb hf
      rw [internalSetSubstAt_exs hk, isInternalSetFormula_exs_iff]
      refine ⟨hm, ?_⟩
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function hn hm hb)
        (internalSetShiftMap_mem_function hf)
  exact hAll k hk hm hb hf

/-- The usual zero-depth substitution preserves grammar for arbitrary
native source and target contexts. -/
theorem IsInternalSetFormula.subst {X n p Y m b f : V}
    (hp : IsInternalSetFormula X n p) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    IsInternalSetFormula Y m (internalSetSubst Y m b f p) := by
  have h := hp.substAt (Y := Y) (m := m) (b := b) (f := f) (k := 0)
    (zero_mem_ω : (0 : V) ∈ ω)
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] at h
  simpa only [internalSetSubst] using h hm hb hf

/-- The native capture-avoiding substitution lemma. Evaluation after
substitution equals evaluation under the assignments obtained by evaluating
the substitution maps. All contexts, depths, maps and codes are native. -/
theorem internalSetEval_substAt {A X n p Y m b f k ε v : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X)
    (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A (internalSetSubstContextAt Y m b f k) v) :
    InternalSetEval A Y ε v (internalSetSubstAt Y m b f k p) ↔
      InternalSetEval A X
        (internalSetSubstitutionValues A ε v (internalSetSubstFreeAt Y m b f k))
        (internalSetSubstitutionValues A ε v (internalSetSubstBoundAt Y m b f k)) p := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstContextAt Y m b f k ∈ (ω : V) →
      internalSetSubstBoundAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
      internalSetSubstFreeAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
      ∀ v, IsInternalAssignment A (internalSetSubstContextAt Y m b f k) v →
      (InternalSetEval A Y ε v (internalSetSubstAt Y m b f k p) ↔
        InternalSetEval A X
          (internalSetSubstitutionValues A ε v (internalSetSubstFreeAt Y m b f k))
          (internalSetSubstitutionValues A ε v (internalSetSubstBoundAt Y m b f k)) p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ k ∈ (ω : V),
        internalSetSubstContextAt Y m b f k ∈ (ω : V) →
        internalSetSubstBoundAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
        internalSetSubstFreeAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
        ∀ v, IsInternalAssignment A (internalSetSubstContextAt Y m b f k) v →
        (InternalSetEval A Y ε v (internalSetSubstAt Y m b f k p) ↔
          InternalSetEval A X
            (internalSetSubstitutionValues A ε v (internalSetSubstFreeAt Y m b f k))
            (internalSetSubstitutionValues A ε v (internalSetSubstBoundAt Y m b f k)) p))
      (by unfold InternalSetEval; definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u hn hr ht hu k hk _hm hb hf v hv
      rw [internalSetSubstAt_rel hk,
        internalSetEval_rel hv hr (ht.subst hb hf) (hu.subst hb hf),
        internalSetEval_rel (internalSetSubstitutionValues_assignment hn hb hε hv) hr ht hu]
      unfold InternalSetAtomicTruth
      rw [internalSetTermValue_subst ht hb hf hε hv,
        internalSetTermValue_subst hu hb hf hε hv]
    · intro n r t u hn hr ht hu k hk _hm hb hf v hv
      rw [internalSetSubstAt_nrel hk,
        internalSetEval_nrel hv hr (ht.subst hb hf) (hu.subst hb hf),
        internalSetEval_nrel (internalSetSubstitutionValues_assignment hn hb hε hv) hr ht hu]
      unfold InternalSetAtomicTruth
      rw [internalSetTermValue_subst ht hb hf hε hv,
        internalSetTermValue_subst hu hb hf hε hv]
    · intro n hn k hk _hm hb _hf v hv
      rw [internalSetSubstAt_verum hk]
      exact iff_of_true (internalSetEval_verum hv)
        (internalSetEval_verum (internalSetSubstitutionValues_assignment hn hb hε hv))
    · intro n _hn k hk _hm _hb _hf v _hv
      simp only [internalSetSubstAt_falsum hk, internalSetEval_falsum]
    · intro n p q hp hq ihp ihq k hk hm hb hf v hv
      rw [internalSetSubstAt_and hk,
        internalSetEval_and hv (hp.substAt hk hm hb hf) (hq.substAt hk hm hb hf),
        internalSetEval_and
          (internalSetSubstitutionValues_assignment hp.context_mem_omega hb hε hv) hp hq,
        ihp k hk hm hb hf v hv, ihq k hk hm hb hf v hv]
    · intro n p q hp hq ihp ihq k hk hm hb hf v hv
      rw [internalSetSubstAt_or hk,
        internalSetEval_or hv (hp.substAt hk hm hb hf) (hq.substAt hk hm hb hf),
        internalSetEval_or
          (internalSetSubstitutionValues_assignment hp.context_mem_omega hb hε hv) hp hq,
        ihp k hk hm hb hf v hv, ihq k hk hm hb hf v hv]
    · intro n p hn hp ih k hk hm hb hf v hv
      have hks := ω_succ_closed hk
      have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact ω_succ_closed hm
      have hbs : internalSetSubstBoundAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ succ n := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstBoundAt_succ Y m b f hk]
        exact internalSetBoundLift_mem_function hn hm hb
      have hfs : internalSetSubstFreeAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ X := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstFreeAt_succ Y m b f hk]
        exact internalSetShiftMap_mem_function hf
      have hForm := hp.substAt hks hms hbs hfs
      rw [internalSetSubstContextAt_succ Y m b f hk] at hForm
      rw [internalSetSubstAt_all hk, internalSetEval_all hv hForm,
        internalSetEval_all (internalSetSubstitutionValues_assignment hn hb hε hv) hp]
      apply forall_congr'
      intro a
      apply forall_congr'
      intro ha
      have hvs : IsInternalAssignment A
          (internalSetSubstContextAt Y m b f (succ k))
          (assignmentPrepend A (internalSetSubstContextAt Y m b f k) a v) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact hv.prepend ha
      have hChild := ih (succ k) hks hms hbs hfs _ hvs
      simpa only [internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk,
        internalSetSubstitutionValues_shiftMap hf hε hv ha,
        internalSetSubstitutionValues_boundLift hn hb hε hv ha] using hChild
    · intro n p hn hp ih k hk hm hb hf v hv
      have hks := ω_succ_closed hk
      have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact ω_succ_closed hm
      have hbs : internalSetSubstBoundAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ succ n := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstBoundAt_succ Y m b f hk]
        exact internalSetBoundLift_mem_function hn hm hb
      have hfs : internalSetSubstFreeAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ X := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstFreeAt_succ Y m b f hk]
        exact internalSetShiftMap_mem_function hf
      have hForm := hp.substAt hks hms hbs hfs
      rw [internalSetSubstContextAt_succ Y m b f hk] at hForm
      rw [internalSetSubstAt_exs hk, internalSetEval_exs hv hForm,
        internalSetEval_exs (internalSetSubstitutionValues_assignment hn hb hε hv) hp]
      apply exists_congr
      intro a
      apply and_congr_right
      intro ha
      have hvs : IsInternalAssignment A
          (internalSetSubstContextAt Y m b f (succ k))
          (assignmentPrepend A (internalSetSubstContextAt Y m b f k) a v) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact hv.prepend ha
      have hChild := ih (succ k) hks hms hbs hfs _ hvs
      simpa only [internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk,
        internalSetSubstitutionValues_shiftMap hf hε hv ha,
        internalSetSubstitutionValues_boundLift hn hb hε hv ha] using hChild
  exact hAll k hk hm hb hf v hv

/-- Zero-depth native substitution semantics. The two pullback assignments
are genuine bounded graphs; no external assignment is implicitly lifted. -/
theorem internalSetEval_subst {A X n p Y m b f ε v : V}
    (hp : IsInternalSetFormula X n p) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) :
    InternalSetEval A Y ε v (internalSetSubst Y m b f p) ↔
      InternalSetEval A X (internalSetSubstitutionValues A ε v f)
        (internalSetSubstitutionValues A ε v b) p := by
  have h := internalSetEval_substAt (A := A) (ε := ε) (v := v)
    (Y := Y) (m := m) (b := b) (f := f) (k := 0)
    hp (zero_mem_ω : (0 : V) ∈ ω)
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] at h
  simpa only [internalSetSubst] using h hm hb hf hε hv

end LO.FirstOrder.SetTheory
