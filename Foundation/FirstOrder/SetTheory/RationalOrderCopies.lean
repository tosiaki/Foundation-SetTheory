module

public import Foundation.FirstOrder.SetTheory.OrderTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def HasNoOrderEndpoints (S A : V) : Prop := ∀ x ∈ A,
  (∃ y ∈ A, ⟨y,x⟩ₖ ∈ S) ∧ (∃ y ∈ A, ⟨x,y⟩ₖ ∈ S)

instance HasNoOrderEndpoints.definable : ℒₛₑₜ-relation[V] HasNoOrderEndpoints := by
  unfold HasNoOrderEndpoints
  definability

/-- Pull back the rational order along a set-coded labeling function. -/
noncomputable def rationalOrderCopy (e A : V) : V :=
  {p ∈ A ×ˢ A; rationalLT (e ‘ (kpair.π₁ p)) (e ‘ (kpair.π₂ p))}

instance rationalOrderCopy.definable : ℒₛₑₜ-function₂[V] rationalOrderCopy := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S e A ↦ ∀ p, p ∈ S ↔
    p ∈ A ×ˢ A ∧ rationalLT (e ‘ (kpair.π₁ p)) (e ‘ (kpair.π₂ p))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = rationalOrderCopy (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, rationalOrderCopy, mem_sep_iff]

@[simp] theorem kpair_mem_rationalOrderCopy {e A x y : V} :
    ⟨x,y⟩ₖ ∈ rationalOrderCopy e A ↔ x ∈ A ∧ y ∈ A ∧ rationalLT (e ‘ x) (e ‘ y) := by
  simp only [rationalOrderCopy, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem Bijective.exists_value {e A Q : V} (h : Bijective e A Q) {q : V} (hq : q ∈ Q) :
    ∃ x ∈ A, e ‘ x = q := by
  obtain ⟨x, hxq⟩ := mem_range_iff.mp (h.range_eq.symm ▸ hq)
  exact ⟨x, (mem_of_mem_functions h.mem_function hxq).1, value_eq_of_kpair_mem h.mem_function hxq⟩

theorem Bijective.eq_of_value_eq {e A Q x y : V} (h : Bijective e A Q)
    (hx : x ∈ A) (hy : y ∈ A) (he : e ‘ x = e ‘ y) : x = y := by
  obtain ⟨u, _hu, hxu⟩ := exists_of_mem_function h.mem_function x hx
  obtain ⟨v, _hv, hyv⟩ := exists_of_mem_function h.mem_function y hy
  have huv := (value_eq_of_kpair_mem h.mem_function hxu).symm.trans
    (he.trans (value_eq_of_kpair_mem h.mem_function hyv))
  exact h.injective x y u hxu (huv.symm ▸ hyv)

theorem Bijective.rationalOrderCopy_dense {e A : V} (h : Bijective e A (rationals : V)) :
    IsDenselyOrderedOn (rationalOrderCopy e A) A := by
  have hVal x (hx : x ∈ A) : e ‘ x ∈ (rationals : V) :=
    range_subset_of_mem_function h.mem_function _ (value_mem_range h.mem_function hx)
  refine ⟨⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x _hx hxx
    have hh := (kpair_mem_rationalOrderCopy.mp hxx).2.2
    exact rationalLT_asymm hh hh
  · intro x hx y _hy z hz hxy hyz
    exact kpair_mem_rationalOrderCopy.mpr ⟨hx, hz,
      rationalLT_trans (kpair_mem_rationalOrderCopy.mp hxy).2.2
        (kpair_mem_rationalOrderCopy.mp hyz).2.2⟩
  · intro x hx y hy
    rcases rationalLT_trichotomy (hVal x hx) (hVal y hy) with he | hxy | hyx
    · exact Or.inr (Or.inl (h.eq_of_value_eq hx hy he))
    · exact Or.inl (kpair_mem_rationalOrderCopy.mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inr (kpair_mem_rationalOrderCopy.mpr ⟨hy, hx, hyx⟩))
  · intro x hx y hy hxy
    obtain ⟨q, hq, hxq, hqy⟩ := exists_rational_between (kpair_mem_rationalOrderCopy.mp hxy).2.2
    obtain ⟨z, hz, hzq⟩ := h.exists_value hq
    exact ⟨z, hz, kpair_mem_rationalOrderCopy.mpr ⟨hx, hz, hzq.symm ▸ hxq⟩,
      kpair_mem_rationalOrderCopy.mpr ⟨hz, hy, hzq.symm ▸ hqy⟩⟩

theorem Bijective.rationalOrderCopy_noEndpoints {e A : V}
    (h : Bijective e A (rationals : V)) : HasNoOrderEndpoints (rationalOrderCopy e A) A := by
  intro x hx
  have hxQ := range_subset_of_mem_function h.mem_function _ (value_mem_range h.mem_function hx)
  obtain ⟨p, hp, hpx⟩ := exists_rational_lt hxQ
  obtain ⟨n, hn, hxn⟩ := exists_nat_gt_rational hxQ
  obtain ⟨y, hy, hyp⟩ := h.exists_value hp
  obtain ⟨z, hz, hzn⟩ := h.exists_value (rationalOfNat_mem_rationals hn)
  exact ⟨⟨y, hy, kpair_mem_rationalOrderCopy.mpr ⟨hy, hx, hyp.symm ▸ hpx⟩⟩,
    ⟨z, hz, kpair_mem_rationalOrderCopy.mpr ⟨hx, hz, hzn.symm ▸ hxn⟩⟩⟩

end LO.FirstOrder.SetTheory
