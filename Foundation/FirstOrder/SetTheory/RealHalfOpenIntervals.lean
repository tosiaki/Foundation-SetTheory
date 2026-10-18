module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverCosts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Bounded half-open real intervals, allowing degenerate endpoints. -/
noncomputable def realHalfOpenInterval (a b : V) : V :=
  {x ∈ (reals : V); realLE a x ∧ realLT x b}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realHalfOpenInterval {a b x : V} :
    x ∈ realHalfOpenInterval a b ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLT x b := mem_sep_iff

instance realHalfOpenInterval.definable : ℒₛₑₜ-function₂[V] realHalfOpenInterval := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I a b ↦ ∀ x,
    x ∈ I ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLT x b) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realHalfOpenInterval (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realHalfOpenInterval]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realLT_not_reverse_realLE {x y : V} (h : realLT x y) : ¬ realLE y x := by
  intro hr
  exact ((ssubset_def).mp h.2.2).2 (realLE_antisymm (realLE_of_realLT h) hr)

theorem realLT_of_not_reverse_realLE {x y : V} (hx : x ∈ (reals : V))
    (hy : y ∈ (reals : V)) (h : ¬ realLE y x) : realLT x y := by
  have hxy := (realLE_total hx hy).resolve_right h
  exact realLT_of_realLE_of_ne hxy (fun he ↦ h (he ▸ realLE_refl hx))

theorem realLE_of_not_reverse_realLT {x y : V} (hx : x ∈ (reals : V))
    (hy : y ∈ (reals : V)) (h : ¬ realLT y x) : realLE x y := by
  rcases realLT_trichotomy hx hy with he | hlt | hlt
  · subst x; exact realLE_refl hy
  · exact realLE_of_realLT hlt
  · exact False.elim (h hlt)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realHalfOpenInterval_eq_empty_of_not_lt {a b : V} (h : ¬ realLT a b) :
    realHalfOpenInterval a b = ∅ := by
  ext x
  constructor
  · intro hx
    have hx' := mem_realHalfOpenInterval.mp hx
    exact False.elim (h (realLT_of_realLE_of_realLT hx'.2.1 hx'.2.2))
  · intro hx; exact False.elim (not_mem_empty hx)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realHalfOpenInterval_nonempty_iff {a b : V} :
    IsNonempty (realHalfOpenInterval a b) ↔ realLT a b := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' := mem_realHalfOpenInterval.mp hx
    exact realLT_of_realLE_of_realLT hx'.2.1 hx'.2.2
  · intro h
    exact ⟨a, mem_realHalfOpenInterval.mpr ⟨h.1, realLE_refl h.1, h⟩⟩

theorem real_union_mem_reals {a b : V} (ha : a ∈ (reals : V))
    (hb : b ∈ (reals : V)) : a ∪ b ∈ (reals : V) := by
  rcases realLE_total ha hb with hab | hba
  · have he : a ∪ b = b := by ext x; simp only [mem_union_iff]; exact ⟨fun h ↦ h.elim (hab.2.2 x) id, Or.inr⟩
    rw [he]; exact hb
  · have he : a ∪ b = a := by ext x; simp only [mem_union_iff]; exact ⟨fun h ↦ h.elim id (hba.2.2 x), Or.inl⟩
    rw [he]; exact ha

theorem real_inter_mem_reals {a b : V} (ha : a ∈ (reals : V))
    (hb : b ∈ (reals : V)) : a ∩ b ∈ (reals : V) := by
  rcases realLE_total ha hb with hab | hba
  · have he : a ∩ b = a := by ext x; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hab.2.2 x h⟩⟩
    rw [he]; exact ha
  · have he : a ∩ b = b := by ext x; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hba.2.2 x h, h⟩⟩
    rw [he]; exact hb

theorem realHalfOpenInterval_inter {a b c d : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V))
    (hc : c ∈ (reals : V)) (hd : d ∈ (reals : V)) :
    realHalfOpenInterval a b ∩ realHalfOpenInterval c d =
      realHalfOpenInterval (a ∪ c) (b ∩ d) := by
  ext x
  simp only [mem_inter_iff, mem_realHalfOpenInterval]
  constructor
  · rintro ⟨⟨hx, hax, hxb⟩, ⟨_, hcx, hxd⟩⟩
    refine ⟨hx, ⟨real_union_mem_reals ha hc, hx, ?_⟩, ?_⟩
    · intro y hy; exact (mem_union_iff.mp hy).elim (hax.2.2 y) (hcx.2.2 y)
    · rcases realLE_total hb hd with hbd | hdb
      · have he : b ∩ d = b := by ext y; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbd.2.2 y h⟩⟩
        rw [he]; exact hxb
      · have he : b ∩ d = d := by ext y; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdb.2.2 y h, h⟩⟩
        rw [he]; exact hxd
  · rintro ⟨hx, hLower, hUpper⟩
    have habx : realLE x b := realLE_trans (realLE_of_realLT hUpper)
      ⟨real_inter_mem_reals hb hd, hb, fun y hy ↦ (mem_inter_iff.mp hy).1⟩
    have hadx : realLE x d := realLE_trans (realLE_of_realLT hUpper)
      ⟨real_inter_mem_reals hb hd, hd, fun y hy ↦ (mem_inter_iff.mp hy).2⟩
    have hxb : realLT x b := by
      apply realLT_of_realLE_of_ne habx
      intro he; subst x
      exact realLT_not_reverse_realLE hUpper
        ⟨real_inter_mem_reals hb hd, hb, fun y hy ↦ (mem_inter_iff.mp hy).1⟩
    have hxd : realLT x d := by
      apply realLT_of_realLE_of_ne hadx
      intro he; subst x
      exact realLT_not_reverse_realLE hUpper
        ⟨real_inter_mem_reals hb hd, hd, fun y hy ↦ (mem_inter_iff.mp hy).2⟩
    exact ⟨⟨hx, ⟨ha, hx, fun y hy ↦ hLower.2.2 y (mem_union_iff.mpr (Or.inl hy))⟩, hxb⟩,
      ⟨hx, ⟨hc, hx, fun y hy ↦ hLower.2.2 y (mem_union_iff.mpr (Or.inr hy))⟩, hxd⟩⟩

/-- The one-dimensional source family includes the empty interval. -/
noncomputable def realHalfOpenIntervals : V :=
  {I ∈ ℘ (reals : V); ∃ a ∈ (reals : V), ∃ b ∈ (reals : V), I = realHalfOpenInterval a b}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realHalfOpenIntervals {I : V} :
    I ∈ (realHalfOpenIntervals : V) ↔
      ∃ a ∈ (reals : V), ∃ b ∈ (reals : V), I = realHalfOpenInterval a b := by
  simp only [realHalfOpenIntervals, mem_sep_iff, mem_power_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1, a, ha, b, hb, rfl⟩

theorem realHalfOpenIntervals_empty_mem : (∅ : V) ∈ (realHalfOpenIntervals : V) := by
  apply mem_realHalfOpenIntervals.mpr
  refine ⟨realZero, realZero_mem_reals, realZero, realZero_mem_reals, ?_⟩
  symm
  apply realHalfOpenInterval_eq_empty_of_not_lt
  intro h
  exact realLT_not_reverse_realLE h (realLE_refl realZero_mem_reals)

theorem realHalfOpenIntervals_inter_mem {I J : V}
    (hI : I ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V)) :
    I ∩ J ∈ (realHalfOpenIntervals : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_realHalfOpenIntervals.mp hJ
  exact mem_realHalfOpenIntervals.mpr ⟨a ∪ c, real_union_mem_reals ha hc,
    b ∩ d, real_inter_mem_reals hb hd, realHalfOpenInterval_inter ha hb hc hd⟩

theorem realHalfOpenIntervals_difference_partition {I J : V}
    (hI : I ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V)) :
    ∃ H, H ⊆ (realHalfOpenIntervals : V) ∧ IsFinite H ∧ ⋃ˢ H = I \ J ∧
      ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_realHalfOpenIntervals.mp hJ
  by_cases hcd : realLT c d
  · let I := realHalfOpenInterval a b
    let J := realHalfOpenInterval c d
    let L := I ∩ realHalfOpenInterval a c
    let R := I ∩ realHalfOpenInterval d b
    have hIM : I ∈ (realHalfOpenIntervals : V) := mem_realHalfOpenIntervals.mpr ⟨a, ha, b, hb, rfl⟩
    have hLM : L ∈ (realHalfOpenIntervals : V) := realHalfOpenIntervals_inter_mem hIM
      (mem_realHalfOpenIntervals.mpr ⟨a, ha, c, hc, rfl⟩)
    have hRM : R ∈ (realHalfOpenIntervals : V) := realHalfOpenIntervals_inter_mem hIM
      (mem_realHalfOpenIntervals.mpr ⟨d, hd, b, hb, rfl⟩)
    have hDiff : I \ J = L ∪ R := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxI, hxJ⟩ := mem_sdiff_iff.mp hx
        obtain ⟨hxR, hax, hxb⟩ := mem_realHalfOpenInterval.mp hxI
        by_cases hcx : realLE c x
        · have hdx : realLE d x := realLE_of_not_reverse_realLT hd hxR
            (fun hxd ↦ hxJ (mem_realHalfOpenInterval.mpr ⟨hxR, hcx, hxd⟩))
          exact mem_union_iff.mpr (Or.inr (mem_inter_iff.mpr
            ⟨hxI, mem_realHalfOpenInterval.mpr ⟨hxR, hdx, hxb⟩⟩))
        · have hxc := realLT_of_not_reverse_realLE hxR hc hcx
          exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr
            ⟨hxI, mem_realHalfOpenInterval.mpr ⟨hxR, hax, hxc⟩⟩))
      · intro hx
        rcases mem_union_iff.mp hx with hx | hx
        · obtain ⟨hxI, hxL⟩ := mem_inter_iff.mp hx
          refine mem_sdiff_iff.mpr ⟨hxI, ?_⟩
          intro hxJ
          exact realLT_not_reverse_realLE (mem_realHalfOpenInterval.mp hxL).2.2
            (mem_realHalfOpenInterval.mp hxJ).2.1
        · obtain ⟨hxI, hxR⟩ := mem_inter_iff.mp hx
          refine mem_sdiff_iff.mpr ⟨hxI, ?_⟩
          intro hxJ
          exact realLT_not_reverse_realLE (mem_realHalfOpenInterval.mp hxJ).2.2
            (mem_realHalfOpenInterval.mp hxR).2.1
    have hDis : L ∩ R = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxL, hxR⟩ := mem_inter_iff.mp hx
        have hxc := (mem_realHalfOpenInterval.mp (mem_inter_iff.mp hxL).2).2.2
        have hdx := (mem_realHalfOpenInterval.mp (mem_inter_iff.mp hxR).2).2.1
        exact False.elim (realLT_not_reverse_realLE hxc (realLE_trans (realLE_of_realLT hcd) hdx))
      · intro hx; exact False.elim (not_mem_empty hx)
    refine ⟨{L, R}, ?_, ?_, ?_, ?_⟩
    · intro D hD
      have hCases : D = L ∨ D = R := by simpa using hD
      exact hCases.elim (fun he ↦ he.symm ▸ hLM) (fun he ↦ he.symm ▸ hRM)
    · have he : ({L, R} : V) = {L} ∪ {R} := by ext x; simp
      rw [he]; exact (IsFinite.singleton L).union (IsFinite.singleton R)
    · have he : ⋃ˢ ({L, R} : V) = L ∪ R := by ext x; simp
      exact he.trans hDiff.symm
    · intro D hD E hE hne
      have hDC : D = L ∨ D = R := by simpa using hD
      have hEC : E = L ∨ E = R := by simpa using hE
      rcases hDC with rfl | rfl <;> rcases hEC with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hDis
      · rw [inter_comm]; exact hDis
      · exact False.elim (hne rfl)
  · rw [realHalfOpenInterval_eq_empty_of_not_lt hcd, sdiff_empty]
    refine ⟨{realHalfOpenInterval a b}, ?_, IsFinite.singleton _, ?_, ?_⟩
    · intro D hD
      have he : D = realHalfOpenInterval a b := by simpa using hD
      rw [he]; exact mem_realHalfOpenIntervals.mpr ⟨a, ha, b, hb, rfl⟩
    · ext x; simp
    · intro D hD E hE hne
      have hD' : D = realHalfOpenInterval a b := by simpa using hD
      have hE' : E = realHalfOpenInterval a b := by simpa using hE
      have hDE : D = E := hD'.trans hE'.symm
      exact False.elim (hne hDE)

theorem realHalfOpenIntervals_isSemiring :
    IsSemiringOfSubsetsOn (realHalfOpenIntervals : V) (reals : V) := by
  refine ⟨?_, realHalfOpenIntervals_empty_mem, fun _ hI _ hJ ↦
    realHalfOpenIntervals_inter_mem hI hJ, fun _ hI _ hJ ↦
    realHalfOpenIntervals_difference_partition hI hJ⟩
  intro I hI
  obtain ⟨a, _, b, _, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  exact fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1

end LO.FirstOrder.SetTheory
