module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A definable property preserved by the native rules holds at every line of a
native proof.  The induction is over the model's own natural numbers. -/
theorem IsInternalSetTaitDerivation.induction_at {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hRule : ∀ {H Γ : V}, IsInternalSetTaitRule T H Γ → (∀ Δ ∈ H, P Δ) → P Γ) :
    ∀ i ∈ domain d, P (d ‘ i) := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ domain d, i ∈ n → P (d ‘ i) := by
    apply naturalNumber_induction (P := fun n ↦ ∀ i ∈ domain d, i ∈ n → P (d ‘ i))
      (by definability)
    · intro i _ hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n _ ih i hi hiSucc
      rcases mem_succ_iff.mp hiSucc with rfl | hiN
      · apply hRule (hd.step hi)
        intro Δ hΔ
        obtain ⟨j, hj⟩ := mem_range_iff.mp hΔ
        obtain ⟨hjD, hjN⟩ := kpair_mem_restrict_iff.mp hj
        exact (value_eq_of_kpair_mem hd.isFunction.mem_function hjD) ▸
          ih j (mem_domain_of_kpair_mem hjD) hjN
      · exact ih i hi hiN
  intro i hi
  exact hAll (domain d) hd.domain_mem_omega i hi hi

/-- To transfer a native proof it suffices to simulate each rule, allowing a
proof (not necessarily a single rule) in the target for its translated conclusion. -/
theorem InternalSetTaitProvable.translate {T U Γ : V} (h : InternalSetTaitProvable T Γ)
    (τ : V → V) (hτ : ℒₛₑₜ-function₁[V] τ)
    (hRule : ∀ {H Δ : V}, IsInternalSetTaitRule T H Δ →
      (∀ Ψ ∈ H, InternalSetTaitProvable U (τ Ψ)) → InternalSetTaitProvable U (τ Δ)) :
    InternalSetTaitProvable U (τ Γ) := by
  obtain ⟨d, hd, hΓ⟩ := h
  obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
  exact (value_eq_of_kpair_mem hd.isFunction.mem_function hiΓ) ▸
    hd.induction_at (fun Δ ↦ InternalSetTaitProvable U (τ Δ)) (by definability)
      hRule i (mem_domain_of_kpair_mem hiΓ)

/-- An interpretation that sends the empty sequent to the empty sequent
transfers consistency in the reverse direction. -/
theorem InternalSetTaitConsistent.of_translation {T U : V} (h : InternalSetTaitConsistent U)
    (τ : V → V) (hτ : ℒₛₑₜ-function₁[V] τ) (hEmpty : τ ∅ = ∅)
    (hRule : ∀ {H Δ : V}, IsInternalSetTaitRule T H Δ →
      (∀ Ψ ∈ H, InternalSetTaitProvable U (τ Ψ)) → InternalSetTaitProvable U (τ Δ)) :
    InternalSetTaitConsistent T := by
  intro hp
  exact h (hEmpty ▸ hp.translate τ hτ hRule)

/-- A proof of each usable source axiom suffices to replay a source rule in the
target theory. Malformed codes in a theory cannot occur in an axiom leaf. -/
theorem IsInternalSetTaitRule.provable_of_axioms_provable {T U H Γ : V}
    (h : IsInternalSetTaitRule T H Γ)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({p} : V))
    (ih : ∀ Δ ∈ H, InternalSetTaitProvable U Δ) : InternalSetTaitProvable U Γ := by
  obtain ⟨hΓ, h⟩ := h
  rcases h with ⟨p, hp, hn⟩ | ⟨p, hp, hpT⟩ | hTop | ⟨p, q, hpq, hp, hq⟩ |
    ⟨p, q, hpq, h⟩ | ⟨p, hp, h⟩ | ⟨p, t, hp, ht, h⟩ | ⟨Δ, hΔ, hSub⟩ |
    ⟨Δ, hΔ, _, rfl⟩ | ⟨p, hp, h, hn⟩
  · exact internalSetTaitProvable_closed hΓ hp hn
  · exact (hAx p hpT (hΓ.2 p hp)).weaken hΓ (fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hp)
  · exact internalSetTaitProvable_verum hΓ hTop
  · exact (ih _ hp).and_rule (ih _ hq) hΓ hpq
  · exact (ih _ h).or_rule hΓ hpq
  · exact (ih _ h).all_rule hΓ hp
  · exact (ih _ h).exs_rule hΓ hp ht
  · exact (ih _ hΔ).weaken hΓ hSub
  · exact (ih _ hΔ).shift
  · exact (ih _ h).cut (ih _ hn) hΓ hp

/-- Native substitution of proofs for axioms, including nonstandard proof
lengths and nonstandard instances of any axiom schemas in the source. -/
theorem InternalSetTaitProvable.of_axioms_provable {T U Γ : V} (h : InternalSetTaitProvable T Γ)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({p} : V)) :
    InternalSetTaitProvable U Γ :=
  h.translate (fun Δ ↦ Δ) (by definability) (fun hr ih ↦ hr.provable_of_axioms_provable hAx ih)

theorem InternalSetTaitConsistent.of_axioms_provable {T U : V} (h : InternalSetTaitConsistent U)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({p} : V)) :
    InternalSetTaitConsistent T :=
  fun hp ↦ h (hp.of_axioms_provable hAx)

end LO.FirstOrder.SetTheory
