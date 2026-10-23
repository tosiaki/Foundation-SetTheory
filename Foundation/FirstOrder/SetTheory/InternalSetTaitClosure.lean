module

public import Foundation.FirstOrder.SetTheory.InternalSetProofSnoc
public import Foundation.FirstOrder.SetTheory.InternalSetTaitMonotonicity
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Merge two native derivations while retaining every line of both.
The construction uses definable native omega induction, not an external
list or an assumption that their internally finite lengths are standard. -/
theorem IsInternalSetTaitDerivation.merge {T d₁ d₂ : V}
    (h₁ : IsInternalSetTaitDerivation T d₁)
    (h₂ : IsInternalSetTaitDerivation T d₂) :
    ∃ e, IsInternalSetTaitDerivation T e ∧ range d₁ ⊆ range e ∧ range d₂ ⊆ range e := by
  have hAll : ∀ n ∈ (ω : V), n ⊆ domain d₂ →
      ∃ e, IsInternalSetTaitDerivation T e ∧
        range d₁ ⊆ range e ∧ range (d₂ ↾ n) ⊆ range e := by
    apply naturalNumber_induction
      (P := fun n ↦ n ⊆ domain d₂ → ∃ e, IsInternalSetTaitDerivation T e ∧
        range d₁ ⊆ range e ∧ range (d₂ ↾ n) ⊆ range e) (by definability)
    · intro _
      refine ⟨d₁, h₁, subset_refl _, ?_⟩
      intro Γ hΓ
      obtain ⟨i, hi⟩ := mem_range_iff.mp hΓ
      have hiZero := (kpair_mem_restrict_iff.mp hi).2
      exact (not_mem_empty (by simpa only [zero_def] using hiZero)).elim
    · intro n _hn ih hBound
      have hnD : n ∈ domain d₂ := hBound n (mem_succ_self n)
      obtain ⟨e, he, h₁e, h₂e⟩ := ih (subset_trans (mem_subset_refl n) hBound)
      have hStep : IsInternalSetTaitRule T (range e) (d₂ ‘ n) :=
        (h₂.step hnD).mono (subset_refl _) h₂e
      refine ⟨internalSetProofSnoc e (d₂ ‘ n), he.snoc hStep,
        subset_trans h₁e (internalSetProofSnoc_range_subset e (d₂ ‘ n)), ?_⟩
      intro Γ hΓ
      obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
      obtain ⟨hiD, hiSucc⟩ := kpair_mem_restrict_iff.mp hiΓ
      rcases mem_succ_iff.mp hiSucc with hiEq | hiN
      · subst i
        have hValue := value_eq_of_kpair_mem h₂.1.mem_function hiD
        exact hValue ▸ internalSetProofSnoc_mem_range_last e (d₂ ‘ n)
      · apply internalSetProofSnoc_range_subset e (d₂ ‘ n)
        exact h₂e Γ (mem_range_iff.mpr ⟨i, kpair_mem_restrict_iff.mpr ⟨hiD, hiN⟩⟩)
  letI := h₂.isFunction
  obtain ⟨e, he, h₁e, h₂e⟩ := hAll (domain d₂) h₂.domain_mem_omega (subset_refl _)
  exact ⟨e, he, h₁e, by simpa only [IsFunction.restrict_eq_self d₂ (domain d₂) (subset_refl _)] using h₂e⟩

/-- Every internally finite family of provable sequents is contained in
one native derivation. Finite-set induction only uses witnesses locally;
no family of chosen proofs and no choice axiom are required. -/
theorem exists_internalSetTaitDerivation_cover {T H : V}
    (hH : IsFinite H) (hProof : ∀ Γ ∈ H, InternalSetTaitProvable T Γ) :
    ∃ d, IsInternalSetTaitDerivation T d ∧ H ⊆ range d := by
  have h := finiteSet_induction
    (P := fun H ↦ (∀ Γ ∈ H, InternalSetTaitProvable T Γ) →
      ∃ d, IsInternalSetTaitDerivation T d ∧ H ⊆ range d) (by definability) ?_ ?_ hH
  · exact h hProof
  · intro _
    exact ⟨∅, isInternalSetTaitDerivation_empty T, by simp⟩
  · intro Γ H ih hProof
    obtain ⟨d, hd, hHd⟩ := ih (fun Δ hΔ ↦ hProof Δ (mem_insert.mpr (Or.inr hΔ)))
    obtain ⟨e, he, hΓe⟩ := hProof Γ (mem_insert.mpr (Or.inl rfl))
    obtain ⟨f, hf, hdf, hef⟩ := hd.merge he
    refine ⟨f, hf, ?_⟩
    intro Δ hΔ
    rcases mem_insert.mp hΔ with hEq | hΔ
    · subst Δ
      exact hef Γ hΓe
    · exact hdf Δ (hHd Δ hΔ)

/-- Closure under any concrete Tait rule whose internally finite premise
set consists of provable sequents. -/
theorem InternalSetTaitProvable.of_rule {T H Γ : V}
    (hRule : IsInternalSetTaitRule T H Γ) (hH : IsFinite H)
    (hProof : ∀ Δ ∈ H, InternalSetTaitProvable T Δ) : InternalSetTaitProvable T Γ := by
  obtain ⟨d, hd, hHd⟩ := exists_internalSetTaitDerivation_cover hH hProof
  exact ⟨internalSetProofSnoc d Γ, hd.snoc (hRule.mono (subset_refl _) hHd),
    internalSetProofSnoc_mem_range_last d Γ⟩

theorem InternalSetTaitProvable.of_rule_empty {T Γ : V}
    (hRule : IsInternalSetTaitRule T (∅ : V) Γ) : InternalSetTaitProvable T Γ := by
  apply InternalSetTaitProvable.of_rule hRule (IsFinite.of_mem_ω zero_mem_ω)
  intro Δ hΔ
  exact (not_mem_empty hΔ).elim

theorem InternalSetTaitProvable.of_rule_one {T Δ Γ : V}
    (h : InternalSetTaitProvable T Δ) (hRule : IsInternalSetTaitRule T {Δ} Γ) :
    InternalSetTaitProvable T Γ := by
  apply InternalSetTaitProvable.of_rule hRule (IsFinite.singleton Δ)
  intro Λ hΛ
  exact (mem_singleton_iff.mp hΛ) ▸ h

theorem InternalSetTaitProvable.of_rule_two {T Δ Λ Γ : V}
    (hΔ : InternalSetTaitProvable T Δ) (hΛ : InternalSetTaitProvable T Λ)
    (hRule : IsInternalSetTaitRule T {Δ, Λ} Γ) : InternalSetTaitProvable T Γ := by
  have hFinite : IsFinite ({Δ, Λ} : V) := by
    have hEq : ({Δ, Λ} : V) = {Δ} ∪ {Λ} := by ext x; simp
    rw [hEq]
    exact (IsFinite.singleton Δ).union (IsFinite.singleton Λ)
  apply InternalSetTaitProvable.of_rule hRule hFinite
  intro Θ hΘ
  rcases (show Θ = Δ ∨ Θ = Λ by simpa using hΘ) with rfl | rfl
  · exact hΔ
  · exact hΛ

theorem internalSetTaitProvable_closed {T Γ p : V}
    (hΓ : IsInternalSetSequent Γ) (hp : p ∈ Γ) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T Γ :=
  .of_rule_empty ⟨hΓ, Or.inl ⟨p, hp, hn⟩⟩

theorem internalSetTaitProvable_axiom {T Γ p : V}
    (hΓ : IsInternalSetSequent Γ) (hp : p ∈ Γ) (hpT : p ∈ T) :
    InternalSetTaitProvable T Γ :=
  .of_rule_empty ⟨hΓ, Or.inr (Or.inl ⟨p, hp, hpT⟩)⟩

theorem internalSetTaitProvable_verum {T Γ : V}
    (hΓ : IsInternalSetSequent Γ) (hTop : (internalSetVerum : V) ∈ Γ) :
    InternalSetTaitProvable T Γ :=
  .of_rule_empty ⟨hΓ, Or.inr (Or.inr (Or.inl hTop))⟩

theorem InternalSetTaitProvable.and_rule {T Γ p q : V}
    (hp : InternalSetTaitProvable T (insert p Γ))
    (hq : InternalSetTaitProvable T (insert q Γ))
    (hΓ : IsInternalSetSequent Γ) (hpq : internalSetAnd p q ∈ Γ) :
    InternalSetTaitProvable T Γ := by
  apply hp.of_rule_two hq
  refine ⟨hΓ, ?_⟩
  right; right; right; left
  exact ⟨p, q, hpq, by simp, by simp⟩

theorem InternalSetTaitProvable.or_rule {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert p (insert q Γ)))
    (hΓ : IsInternalSetSequent Γ) (hpq : internalSetOr p q ∈ Γ) :
    InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; left
  exact ⟨p, q, hpq, by simp⟩

theorem InternalSetTaitProvable.all_rule {T Γ p : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)))
    (hΓ : IsInternalSetSequent Γ) (hp : internalSetAll p ∈ Γ) :
    InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; left
  exact ⟨p, hp, by simp⟩

theorem InternalSetTaitProvable.exs_rule {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ))
    (hΓ : IsInternalSetSequent Γ) (hp : internalSetExs p ∈ Γ)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) : InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; right; left
  exact ⟨p, t, hp, ht, by simp⟩

theorem InternalSetTaitProvable.weaken {T Δ Γ : V}
    (h : InternalSetTaitProvable T Δ) (hΓ : IsInternalSetSequent Γ) (hΔΓ : Δ ⊆ Γ) :
    InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; right; right; left
  exact ⟨Δ, by simp, hΔΓ⟩

theorem InternalSetTaitProvable.shift {T Δ : V} (h : InternalSetTaitProvable T Δ) :
    InternalSetTaitProvable T (internalSetShiftSequent Δ) := by
  apply h.of_rule_one
  refine ⟨h.sequent.shift, ?_⟩
  right; right; right; right; right; right; right; right; left
  exact ⟨Δ, by simp, h.sequent, rfl⟩

theorem InternalSetTaitProvable.cut {T Γ p : V}
    (hp : InternalSetTaitProvable T (insert p Γ))
    (hn : InternalSetTaitProvable T (insert (internalSetNeg p) Γ))
    (hΓ : IsInternalSetSequent Γ) (hOpen : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T Γ := by
  apply hp.of_rule_two hn
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; right; right; right; right
  exact ⟨p, hOpen, by simp, by simp⟩

end LO.FirstOrder.SetTheory
