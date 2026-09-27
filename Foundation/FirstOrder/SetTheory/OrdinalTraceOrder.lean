module

public import Foundation.FirstOrder.SetTheory.KurepaObjects

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem trace_inter_eq_self {a α : V} (h : a ⊆ α) : a ∩ α = a := by
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_inter_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, h x hx⟩⟩

theorem trace_inter_restrict {A α β : V} (h : α ⊆ β) : (A ∩ β) ∩ α = A ∩ α := by
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_inter_iff]
  exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, h x hh.2⟩, hh.2⟩⟩

noncomputable def ordinalTraceNodes (F θ : V) : V :=
  {p ∈ θ ×ˢ ℘ θ; kpair.π₂ p ∈ ordinalTraces F (kpair.π₁ p)}

theorem kpair_mem_ordinalTraceNodes {F θ α a : V} (hθ : IsOrdinal θ) :
    ⟨α,a⟩ₖ ∈ ordinalTraceNodes F θ ↔ α ∈ θ ∧ a ∈ ordinalTraces F α := by
  constructor
  · intro h
    obtain ⟨hp, ht⟩ := mem_sep_iff.mp h
    exact ⟨(kpair_mem_iff.mp hp).1, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ht⟩
  · rintro ⟨hα, ha⟩
    exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hα,
      mem_power_iff.mpr (subset_trans (ordinalTraces_subset ha) (hθ.transitive _ hα))⟩,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ha⟩

theorem ordinalTraceNode_components {F θ p : V} (hp : p ∈ ordinalTraceNodes F θ) :
    ∃ α ∈ θ, ∃ a ∈ ordinalTraces F α, p = ⟨α,a⟩ₖ := by
  obtain ⟨hp, ht⟩ := mem_sep_iff.mp hp
  obtain ⟨α, hα, a, _, rfl⟩ := mem_prod_iff.mp hp
  exact ⟨α, hα, a, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ht, rfl⟩

instance ordinalTraceNodes.definable : ℒₛₑₜ-function₂[V] ordinalTraceNodes := by
  have hd : ℒₛₑₜ-relation₃[V] (fun T F θ ↦ ∀ p, p ∈ T ↔
    p ∈ θ ×ˢ ℘ θ ∧ kpair.π₂ p ∈ ordinalTraces F (kpair.π₁ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraceNodes (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, ordinalTraceNodes, mem_sep_iff]

noncomputable def ordinalTraceOrder (F θ : V) : V :=
  {p ∈ ordinalTraceNodes F θ ×ˢ ordinalTraceNodes F θ;
    kpair.π₁ (kpair.π₁ p) ⊆ kpair.π₁ (kpair.π₂ p) ∧
    kpair.π₂ (kpair.π₁ p) = kpair.π₂ (kpair.π₂ p) ∩ kpair.π₁ (kpair.π₁ p)}

@[simp] theorem kpair_mem_ordinalTraceOrder {F θ p q : V} :
    ⟨p,q⟩ₖ ∈ ordinalTraceOrder F θ ↔ p ∈ ordinalTraceNodes F θ ∧ q ∈ ordinalTraceNodes F θ ∧
      kpair.π₁ p ⊆ kpair.π₁ q ∧ kpair.π₂ p = kpair.π₂ q ∩ kpair.π₁ p := by
  simp only [ordinalTraceOrder, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]

instance ordinalTraceOrder.definable : ℒₛₑₜ-function₂[V] ordinalTraceOrder := by
  have hd : ℒₛₑₜ-relation₃[V] (fun R F θ ↦ ∀ p, p ∈ R ↔
    p ∈ ordinalTraceNodes F θ ×ˢ ordinalTraceNodes F θ ∧
    kpair.π₁ (kpair.π₁ p) ⊆ kpair.π₁ (kpair.π₂ p) ∧
    kpair.π₂ (kpair.π₁ p) = kpair.π₂ (kpair.π₂ p) ∩ kpair.π₁ (kpair.π₁ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraceOrder (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, ordinalTraceOrder, mem_sep_iff]

theorem ordinalTraceOrder_isPartialOrderOn (F θ : V) :
    IsPartialOrderOn (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨α, _, a, ha, rfl⟩ := ordinalTraceNode_components hp
    apply kpair_mem_ordinalTraceOrder.mpr
    refine ⟨hp, hp, subset_refl _, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      (trace_inter_eq_self (ordinalTraces_subset ha)).symm
  · intro p hp q hq hpq hqp
    obtain ⟨α, _, a, ha, rfl⟩ := ordinalTraceNode_components hp
    obtain ⟨β, _, b, hb, rfl⟩ := ordinalTraceNode_components hq
    have h1 := (kpair_mem_ordinalTraceOrder.mp hpq).2.2
    have h2 := (kpair_mem_ordinalTraceOrder.mp hqp).2.2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h1 h2
    have he := subset_antisymm h1.1 h2.1
    subst β
    have hab := h1.2.trans (trace_inter_eq_self (ordinalTraces_subset hb))
    rw [hab]
  · intro p hp q hq r hr hpq hqr
    have h1 := (kpair_mem_ordinalTraceOrder.mp hpq).2.2
    have h2 := (kpair_mem_ordinalTraceOrder.mp hqr).2.2
    exact kpair_mem_ordinalTraceOrder.mpr ⟨hp, hr, subset_trans h1.1 h2.1,
      h1.2.trans ((congrArg (fun a : V ↦ a ∩ kpair.π₁ p) h2.2).trans (trace_inter_restrict h1.1))⟩

/-- Distinct comparable nodes cannot have the same ordinal tag. -/
theorem ordinalTraceOrder_eq_of_same_height {F θ p q : V}
    (hpq : ⟨p,q⟩ₖ ∈ ordinalTraceOrder F θ) (he : kpair.π₁ p = kpair.π₁ q) : p = q := by
  obtain ⟨hp, hq, hsub, hres⟩ := kpair_mem_ordinalTraceOrder.mp hpq
  obtain ⟨α, _, a, ha, rfl⟩ := ordinalTraceNode_components hp
  obtain ⟨β, _, b, hb, rfl⟩ := ordinalTraceNode_components hq
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at he hres
  subst β
  rw [hres, trace_inter_eq_self (ordinalTraces_subset hb)]

end LO.FirstOrder.SetTheory
