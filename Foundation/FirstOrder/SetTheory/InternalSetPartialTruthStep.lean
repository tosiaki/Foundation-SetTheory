module

public import Foundation.FirstOrder.SetTheory.InternalSetTarskiFragmentComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- One positive truth step on syntax trees, for an arbitrary quantifier
domain C. Unlike a satisfaction relation this is defined only in terms
of a *previous* candidate, with no recursion on a proper class. -/
def nativePartialTruthStep (C : V → Prop) (ε : V) (R : V → V → Prop) (v p : V) : Prop :=
  (∃ r t u, p = internalSetRel r t u ∧ InternalSetAtomicTruth ε v r t u) ∨
  (∃ r t u, p = internalSetNRel r t u ∧ ¬ InternalSetAtomicTruth ε v r t u) ∨
  p = internalSetVerum ∨
  (∃ a b, p = internalSetAnd a b ∧ R v a ∧ R v b) ∨
  (∃ a b, p = internalSetOr a b ∧ (R v a ∨ R v b)) ∨
  (∃ a, p = internalSetAll a ∧ ∀ w : V, C w → R (internalSetIntrinsicPrepend w v) a) ∨
  (∃ a, p = internalSetExs a ∧ ∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) a)

variable (C : V → Prop) (ε : V) (R : V → V → Prop)

@[simp] theorem nativePartialTruthStep_rel (v r t u : V) :
    nativePartialTruthStep C ε R v (internalSetRel r t u) ↔ InternalSetAtomicTruth ε v r t u := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_nrel (v r t u : V) :
    nativePartialTruthStep C ε R v (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth ε v r t u := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_verum (v : V) :
    nativePartialTruthStep C ε R v internalSetVerum := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_falsum (v : V) :
    ¬ nativePartialTruthStep C ε R v internalSetFalsum := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,internalSetFalsum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_and (v p q : V) :
    nativePartialTruthStep C ε R v (internalSetAnd p q) ↔ R v p ∧ R v q := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_or (v p q : V) :
    nativePartialTruthStep C ε R v (internalSetOr p q) ↔ R v p ∨ R v q := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_all (v p : V) :
    nativePartialTruthStep C ε R v (internalSetAll p) ↔ ∀ w : V, C w → R (internalSetIntrinsicPrepend w v) p := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

@[simp] theorem nativePartialTruthStep_exs (v p : V) :
    nativePartialTruthStep C ε R v (internalSetExs p) ↔ ∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) p := by
  simp [nativePartialTruthStep,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Only agreement at *strictly smaller* formula ranks is needed for one
truth step. No condition is required for codes outside that initial segment. -/
theorem nativePartialTruthStep_mono_below {R S : V → V → Prop} {v p : V}
    (h : ∀ u q, rank q ∈ rank p → R u q → S u q) :
    nativePartialTruthStep C ε R v p → nativePartialTruthStep C ε S v p := by
  rintro (h₀ | h₁ | h₂ | ⟨a,b,rfl,ha,hb⟩ | ⟨a,b,rfl,hab⟩ | ⟨a,rfl,ha⟩ | ⟨a,rfl,w,hw,ha⟩)
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₁)
  · exact Or.inr (Or.inr (Or.inl h₂))
  · exact (nativePartialTruthStep_and ..).mpr
      ⟨h _ a (rank_lt_internalSetAnd_left a b) ha,h _ b (rank_lt_internalSetAnd_right a b) hb⟩
  · exact (nativePartialTruthStep_or ..).mpr
      (hab.imp (h _ a (rank_lt_internalSetOr_left a b)) (h _ b (rank_lt_internalSetOr_right a b)))
  · exact (nativePartialTruthStep_all ..).mpr (fun w hw ↦ h _ a (rank_lt_internalSetAll a) (ha w hw))
  · exact (nativePartialTruthStep_exs ..).mpr ⟨w,hw,h _ a (rank_lt_internalSetExs a) ha⟩

def NativePartialTruthCoherent (C : V → Prop) (ε : V) (R : V → V → Prop) (α : V) : Prop :=
  ∀ v p : V, rank p ∈ α → (R v p ↔ nativePartialTruthStep C ε R v p)

/-- Extending the test by one layer preserves all earlier answers and
adds a rank. This is uniform in the ordinal and in the candidate itself. -/
theorem NativePartialTruthCoherent.succ {C : V → Prop} {ε : V} {R : V → V → Prop} {α : V}
    (h : NativePartialTruthCoherent C ε R α) (hα : IsOrdinal α) :
    NativePartialTruthCoherent C ε (nativePartialTruthStep C ε R) (succ α) := by
  intro v p hp
  have hsmall (u q : V) (hq : rank q ∈ rank p) : R u q ↔ nativePartialTruthStep C ε R u q := by
    rcases mem_succ_iff.mp hp with he | hi
    · exact h u q (he ▸ hq)
    · exact h u q (hα.transitive _ hi _ hq)
  exact ⟨nativePartialTruthStep_mono_below C ε (fun u q hq ↦ (hsmall u q hq).mp),
    nativePartialTruthStep_mono_below C ε (fun u q hq ↦ (hsmall u q hq).mpr)⟩

/-- Rank coherence suffices for the typed laws on the whole rank fragment.
The tuple and the free-name domain are arbitrary. -/
theorem NativePartialTruthCoherent.clauses {C : V → Prop} {ε : V} {R : V → V → Prop} {α : V}
    (h : NativePartialTruthCoherent C ε R α) (hα : IsOrdinal α) (X n v : V) :
    NativeFragmentClausesAt C R (cumulativeHierarchy α) X ε n v := by
  have he (p : V) (hp : p ∈ cumulativeHierarchy α) := h v p (rank_mem_of_mem_cumulativeHierarchy hα hp)
  exact {
    rel := fun r _ t u _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_rel ..)
    nrel := fun r _ t u _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_nrel ..)
    verum := fun hd ↦ (he _ hd).mpr (nativePartialTruthStep_verum ..)
    falsum := fun hd hR ↦ nativePartialTruthStep_falsum C ε R v ((he _ hd).mp hR)
    conj := fun p q _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_and ..)
    disj := fun p q _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_or ..)
    all := fun p _ hd ↦ (he _ hd).trans (nativePartialTruthStep_all ..)
    exs := fun p _ hd ↦ (he _ hd).trans (nativePartialTruthStep_exs ..) }

end LO.FirstOrder.SetTheory
