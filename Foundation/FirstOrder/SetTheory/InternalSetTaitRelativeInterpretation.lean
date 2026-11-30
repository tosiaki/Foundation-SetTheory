module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofInterpretation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitRelativizedQuantifiers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Uniform simulation of each native rule, interpreting free variables as
ranging over the guard. Only axiom leaves require a theory-specific argument. -/
theorem IsInternalSetTaitRule.relativelyProvable {T U G H Γ : V} (h : IsInternalSetTaitRule T H Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({internalSetRelativize G p} : V))
    (ih : ∀ Δ ∈ H, InternalSetRelativelyProvable U G Δ) : InternalSetRelativelyProvable U G Γ := by
  obtain ⟨hΓ,h⟩ := h
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hRΓ := hΓ.relativize hG'
  have hMem {p : V} (hp : p ∈ Γ) : internalSetRelativize G p ∈ internalSetRelativizeSequent G Γ :=
    mem_internalSetRelativizeSequent.mpr ⟨p,hp,rfl⟩
  rcases h with ⟨p, hp, hn⟩ | ⟨p, hp, hpT⟩ | hTop | ⟨p, q, hpq, hp, hq⟩ |
    ⟨p, q, hpq, h⟩ | ⟨p, hp, h⟩ | ⟨p, t, hp, ht, h⟩ | ⟨Δ, hΔ, hSub⟩ |
    ⟨Δ, hΔ, hS, rfl⟩ | ⟨p, hp, h, hn⟩
  · apply InternalSetRelativelyProvable.of_provable
    apply internalSetTaitProvable_closed hRΓ (hMem hp)
    simpa only [internalSetRelativize_neg (hΓ.2 p hp) hG'] using hMem hn
  · exact .of_provable ((hAx p hpT (hΓ.2 p hp)).weaken hRΓ
      (fun _ hq ↦ (mem_singleton_iff.mp hq) ▸ hMem hp))
  · exact .of_provable (internalSetTaitProvable_verum hRΓ
      (by simpa only [internalSetRelativize_verum] using hMem hTop))
  · obtain ⟨n,hn,hp',hq'⟩ := (ih _ hp).common_prefix (ih _ hq) hG
    rw [internalSetRelativizeSequent_insert_union] at hp' hq'
    refine ⟨n,hn,hp'.and_rule hq' (hRΓ.union (internalSetGuardPrefix_sequent hG hn))
      (mem_union_iff.mpr (Or.inl ?_))⟩
    simpa only [internalSetRelativize_and] using hMem hpq
  · obtain ⟨n,hn,h'⟩ := ih _ h
    rw [internalSetRelativizeSequent_insert_union, internalSetRelativizeSequent_insert_union] at h'
    refine ⟨n,hn,h'.or_rule (hRΓ.union (internalSetGuardPrefix_sequent hG hn))
      (mem_union_iff.mpr (Or.inl ?_))⟩
    simpa only [internalSetRelativize_or] using hMem hpq
  · exact (ih _ h).all_rule hG hΓ hp
  · exact (ih _ h).exs_rule hG hΓ hp ht
  · exact (ih _ hΔ).weaken hG hΓ hSub
  · exact (ih _ hΔ).shift hG hS
  · obtain ⟨n,hn,hp',hn'⟩ := (ih _ h).common_prefix (ih _ hn) hG
    rw [internalSetRelativizeSequent_insert_union] at hp' hn'
    exact ⟨n,hn,InternalSetTaitProvable.relativized_cut hG' hΓ
      (internalSetGuardPrefix_sequent hG hn) hp hp' hn'⟩

/-- Translation of every native derivation, without assuming its length or
the formula codes appearing in it are externally standard. -/
theorem InternalSetTaitProvable.relativelyProvable {T U G Γ : V} (h : InternalSetTaitProvable T Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({internalSetRelativize G p} : V)) :
    InternalSetRelativelyProvable U G Γ := by
  obtain ⟨d,hd,hΓ⟩ := h
  obtain ⟨i,hi⟩ := mem_range_iff.mp hΓ
  exact (value_eq_of_kpair_mem hd.isFunction.mem_function hi) ▸
    hd.induction_at (InternalSetRelativelyProvable U G) (by definability)
      (fun hr ih ↦ hr.relativelyProvable hG hAx ih) i (mem_domain_of_kpair_mem hi)

/-- Relative consistency for a definable one-domain interpretation of native
set syntax: prove that the interpreted domain is nonempty and that each
native axiom has a provable translation. -/
theorem InternalSetTaitConsistent.of_relativization {T U G : V} (h : InternalSetTaitConsistent U)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hne : InternalSetTaitProvable U ({internalSetExs G} : V))
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({internalSetRelativize G p} : V)) :
    InternalSetTaitConsistent T := by
  intro hp
  obtain ⟨n,hn,hp⟩ := hp.relativelyProvable hG hAx
  exact h (InternalSetTaitProvable.discharge_guardPrefix hG hne hn (by simpa using hp))

end LO.FirstOrder.SetTheory
