module

public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward
public import Foundation.FirstOrder.SetTheory.Konig

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A failed intersection indexed by an ordinal produces a map with no large fiber.
Outside the intersection, use the least set in the family which omits the point.
On the intersection itself use a fixed index; that exceptional set is U-null. -/
theorem IsUltrafilterOn.small_fiber_map {U X ν e : V}
    (hU : IsUltrafilterOn U X) (hν : IsOrdinal ν) (hne : IsNonempty ν)
    (he : e ∈ U ^ ν) (hbad : intersectionWithin X (range e) ∉ U) :
    ∃ f ∈ ν ^ X, ∀ i ∈ ν, filterPreimage f X {i} ∉ U := by
  obtain ⟨i₀, hi₀⟩ := hne
  let I := intersectionWithin X (range e)
  let R : V → V → Prop := fun x i ↦ i ∈ ν ∧
    ((x ∈ I ∧ i = i₀) ∨ (x ∉ I ∧ x ∉ e ‘ i ∧ ∀ j ∈ i, x ∈ e ‘ j))
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hfun : ∀ x ∈ X, ∃! i, R x i := by
    intro x hxX
    by_cases hxI : x ∈ I
    · refine ⟨i₀, ⟨hi₀, Or.inl ⟨hxI, rfl⟩⟩, ?_⟩
      intro i hi
      exact (hi.2.resolve_right (fun hh ↦ hh.1 hxI)).2
    have hex : ∃ i ∈ ν, x ∉ e ‘ i := by
      by_contra hh
      push_neg at hh
      apply hxI
      refine mem_intersectionWithin.mpr ⟨hxX, ?_⟩
      intro C hC
      obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
      have hi := (mem_of_mem_functions he hiC).1
      exact (value_eq_of_kpair_mem he hiC) ▸ hh i hi
    obtain ⟨k, hk, hxk⟩ := hex
    obtain ⟨i, hiOrd, ⟨hi, hxi⟩, hleast⟩ := exists_least_ordinal_of_exists
      (fun i ↦ i ∈ ν ∧ x ∉ e ‘ i) (by definability)
      ⟨k, hν.of_mem hk, hk, hxk⟩
    have hprev : ∀ j ∈ i, x ∈ e ‘ j := by
      intro j hji
      by_contra hxj
      have hj := hν.transitive _ hi _ hji
      exact mem_irrefl j (hleast j (hν.of_mem hj) ⟨hj, hxj⟩ j hji)
    refine ⟨i, ⟨hi, Or.inr ⟨hxI, hxi, hprev⟩⟩, ?_⟩
    intro j hj
    obtain ⟨_, hxj, hjprev⟩ := hj.2.resolve_left (fun hh ↦ hxI hh.1)
    letI := hiOrd
    letI := hν.of_mem hj.1
    rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | hij | hji
    · exact (hxi (hjprev i hij)).elim
    · exact hij.symm
    · exact (hxj (hprev j hji)).elim
  let f : V := {p ∈ X ×ˢ ν; R (kpair.π₁ p) (kpair.π₂ p)}
  have hpair (x i : V) : ⟨x, i⟩ₖ ∈ f ↔ x ∈ X ∧ R x i := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, hh.2.1⟩, hh.2⟩⟩
  have hf : f ∈ ν ^ X := by
    apply mem_function.intro
    · intro p hp; exact (mem_sep_iff.mp hp).1
    · intro x hx
      obtain ⟨i, hi, hu⟩ := hfun x hx
      exact ⟨i, (hpair x i).mpr ⟨hx, hi⟩, fun j hj ↦ hu j ((hpair x j).mp hj).2⟩
  have hA : X \ I ∈ U := (hU.complement_mem_iff
    (fun x hx ↦ (mem_intersectionWithin.mp hx).1)).mpr hbad
  refine ⟨f, hf, ?_⟩
  intro i hi hfi
  have hei : e ‘ i ∈ U := range_subset_of_mem_function he _ (value_mem_range he hi)
  have hmeet := hU.1.inter_mem _ (hU.1.inter_mem _ hfi _ hA) _ hei
  have hempty : (filterPreimage f X {i} ∩ (X \ I)) ∩ (e ‘ i) = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨⟨hxf, hxA⟩, hxe⟩ := (mem_inter_iff.mp hx).imp mem_inter_iff.mp id
    obtain ⟨hxX, hval⟩ := mem_filterPreimage.mp hxf
    have hfx : f ‘ x = i := mem_singleton_iff.mp hval
    obtain ⟨j, _, hxj⟩ := exists_of_mem_function hf x hxX
    have hji := (value_eq_of_kpair_mem hf hxj).symm.trans hfx
    have hr := ((hpair x j).mp hxj).2
    rw [hji] at hr
    have hnI := (mem_sdiff_iff.mp hxA).2
    exact (hr.2.resolve_left (fun hh ↦ hnI hh.1)).2.1 hxe
  exact hU.1.empty_not_mem (hempty ▸ hmeet)

/-- Failure of kappa-completeness transfers a sigma-complete ultrafilter to a
strictly smaller cardinal, with every singleton omitted. -/
theorem IsUltrafilterOn.smaller_sigmaComplete_of_failure {U κ H : V}
    (hκ : IsCardinal κ) (hU : IsUltrafilterOn U κ)
    (hσ : IsSigmaCompleteFilterOn U κ) (hH : H ⊆ U) (hsmall : H <# κ)
    (hbad : intersectionWithin κ H ∉ U) :
    ∃ ν ∈ κ, IsCardinal ν ∧ ∃ W, IsUltrafilterOn W ν ∧
      IsSigmaCompleteFilterOn W ν ∧ ¬ IsPrincipalFilterOn W ν := by
  obtain ⟨S, hS⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨ν, hν, hνH⟩ := exists_isCardinal_cardEQ_of_wellOrderOn hS
  have hνκ : ν ∈ κ := (cardLT_iff_mem_of_isCardinal hν hκ).mp
    ⟨hνH.le.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hνH.le)⟩
  have hHne : IsNonempty H := by
    apply ne_empty_iff_isNonempty.mp
    intro hh
    exact hbad (by simpa [hh] using hU.1.space_mem)
  obtain ⟨e, he⟩ := hνH.exists_bijective
  have hνne : IsNonempty ν := by
    obtain ⟨C, hC⟩ := hHne
    obtain ⟨i, hiC⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hC)
    exact ⟨i, (mem_of_mem_functions he.mem_function hiC).1⟩
  have heU := mem_function_of_mem_function_of_subset he.mem_function hH
  obtain ⟨f, hf, hfib⟩ := hU.small_fiber_map hν.1 hνne heU (by simpa only [he.range_eq] using hbad)
  exact ⟨ν, hνκ, hν, filterPushforward U f κ ν, hU.pushforward hf,
    hU.pushforward_sigmaComplete hσ hf, hU.pushforward_nonprincipal hf hfib⟩

end LO.FirstOrder.SetTheory
