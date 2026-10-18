module

public import Foundation.FirstOrder.SetTheory.RealLineCoordinates
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The native two-coordinate function with first value x and second value y.
This is not the Kuratowski pair used to encode binary Cartesian products. -/
noncomputable def realPlanePoint (x y : V) : V :=
  functionAppend (realLinePoint x) (1 : V) y

instance realPlanePoint.definable : ℒₛₑₜ-function₂[V] realPlanePoint := by
  unfold realPlanePoint
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The same coordinate construction works over every carrier. -/
theorem realPlanePoint_mem_function {Y x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    realPlanePoint x y ∈ Y ^ (2 : V) := by
  have hEmpty : (∅ : V) ∈ Y ^ (0 : V) := by
    apply mem_function.intro (empty_subset _)
    intro i hi
    exact False.elim (not_mem_empty hi)
  have hFirst : functionAppend (∅ : V) (0 : V) x ∈ Y ^ (1 : V) :=
    functionAppend_mem_function hEmpty hx
  exact functionAppend_mem_function hFirst hy

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem realPlanePoint_value_zero (x y : V) :
    (realPlanePoint x y) ‘ (0 : V) = x := by
  have hEmpty : (∅ : V) ∈ ({x, y} : V) ^ (0 : V) := by
    apply mem_function.intro (empty_subset _)
    intro i hi
    exact False.elim (not_mem_empty hi)
  have hx : x ∈ ({x, y} : V) := by simp
  have hy : y ∈ ({x, y} : V) := by simp
  have hFirst : functionAppend (∅ : V) (0 : V) x ∈ ({x, y} : V) ^ (1 : V) :=
    functionAppend_mem_function hEmpty hx
  exact (functionAppend_value_old hFirst hy zero_mem_one).trans
    (functionAppend_value_last hEmpty hx)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem realPlanePoint_value_one (x y : V) :
    (realPlanePoint x y) ‘ (1 : V) = y := by
  have hEmpty : (∅ : V) ∈ ({x, y} : V) ^ (0 : V) := by
    apply mem_function.intro (empty_subset _)
    intro i hi
    exact False.elim (not_mem_empty hi)
  have hFirst : functionAppend (∅ : V) (0 : V) x ∈ ({x, y} : V) ^ (1 : V) :=
    functionAppend_mem_function hEmpty (by simp)
  exact functionAppend_value_last hFirst (by simp)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlanePoint_mem {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realPlanePoint x y ∈ realCoordinateSpace (2 : V) := realPlanePoint_mem_function hx hy

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem realPlanePoint_mem_iff {x y : V} :
    realPlanePoint x y ∈ realCoordinateSpace (2 : V) ↔
      x ∈ (reals : V) ∧ y ∈ (reals : V) := by
  constructor
  · intro h
    exact ⟨by simpa only [realPlanePoint_value_zero] using
      range_subset_of_mem_function h _ (value_mem_range h (by simp : (0 : V) ∈ (2 : V))),
      by simpa only [realPlanePoint_value_one] using
        range_subset_of_mem_function h _ (value_mem_range h (by simp : (1 : V) ∈ (2 : V)))⟩
  · exact fun h ↦ realPlanePoint_mem h.1 h.2

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem realPlanePoint_inj {x y u v : V} :
    realPlanePoint x y = realPlanePoint u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨by simpa only [realPlanePoint_value_zero] using congrArg (fun p ↦ p ‘ (0 : V)) h,
      by simpa only [realPlanePoint_value_one] using congrArg (fun p ↦ p ‘ (1 : V)) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Every native real plane point is reconstructed from its two coordinates. -/
theorem realPlanePoint_reconstruct {p : V} (hp : p ∈ realCoordinateSpace (2 : V)) :
    realPlanePoint (p ‘ (0 : V)) (p ‘ (1 : V)) = p := by
  have h0 : p ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp (by simp))
  have h1 : p ‘ (1 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp (by simp))
  have hPoint := realPlanePoint_mem h0 h1
  apply function_ext hPoint hp
  intro i hi z _ hiz
  have hValues : (realPlanePoint (p ‘ (0 : V)) (p ‘ (1 : V))) ‘ i = p ‘ i := by
    rcases (mem_two_iff i).mp hi with rfl | rfl <;> simp only
      [realPlanePoint_value_zero, realPlanePoint_value_one]
  obtain ⟨w, _, hiw⟩ := exists_of_mem_function hp i hi
  have hwz : w = z := (value_eq_of_kpair_mem hp hiw).symm.trans
    (hValues.symm.trans (value_eq_of_kpair_mem hPoint hiz))
  exact hwz ▸ hiw

/-- A vertical section is a scalar subset of the native real carrier. -/
noncomputable def realPlaneVerticalSection (A x : V) : V :=
  {y ∈ (reals : V); realPlanePoint x y ∈ A}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realPlaneVerticalSection {A x y : V} :
    y ∈ realPlaneVerticalSection A x ↔ y ∈ (reals : V) ∧ realPlanePoint x y ∈ A := mem_sep_iff

instance realPlaneVerticalSection.definable : ℒₛₑₜ-function₂[V] realPlaneVerticalSection := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D A x ↦ ∀ y,
    y ∈ D ↔ y ∈ (reals : V) ∧ realPlanePoint x y ∈ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realPlaneVerticalSection (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realPlaneVerticalSection]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_subset_reals (A x : V) :
    realPlaneVerticalSection A x ⊆ (reals : V) := sep_subset

omit [V ⊧ₘ* 𝗭𝗙] in
/-- For carrier-contained plane sets the section predicate is exactly
native point membership; that membership itself enforces scalar reality. -/
theorem mem_realPlaneVerticalSection_of_subset {A x y : V}
    (hA : A ⊆ realCoordinateSpace (2 : V)) :
    y ∈ realPlaneVerticalSection A x ↔ realPlanePoint x y ∈ A := by
  exact ⟨fun h ↦ (mem_realPlaneVerticalSection.mp h).2,
    fun h ↦ mem_realPlaneVerticalSection.mpr ⟨(realPlanePoint_mem_iff.mp (hA _ h)).2, h⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem realPlaneVerticalSection_empty (x : V) :
    realPlaneVerticalSection (∅ : V) x = ∅ := by
  ext y
  simp only [mem_realPlaneVerticalSection, not_mem_empty, and_false]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_union (A B x : V) :
    realPlaneVerticalSection (A ∪ B) x =
      realPlaneVerticalSection A x ∪ realPlaneVerticalSection B x := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_union_iff]
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_inter (A B x : V) :
    realPlaneVerticalSection (A ∩ B) x =
      realPlaneVerticalSection A x ∩ realPlaneVerticalSection B x := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_inter_iff]
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_diff (A B x : V) :
    realPlaneVerticalSection (A \ B) x =
      realPlaneVerticalSection A x \ realPlaneVerticalSection B x := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_sdiff_iff]
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_disjoint {A B x : V} (hAB : A ∩ B = ∅) :
    realPlaneVerticalSection A x ∩ realPlaneVerticalSection B x = ∅ := by
  rw [← realPlaneVerticalSection_inter, hAB, realPlaneVerticalSection_empty]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_mono {A B x : V} (hAB : A ⊆ B) :
    realPlaneVerticalSection A x ⊆ realPlaneVerticalSection B x :=
  fun _ hy ↦ mem_realPlaneVerticalSection.mpr
    ⟨(mem_realPlaneVerticalSection.mp hy).1, hAB _ (mem_realPlaneVerticalSection.mp hy).2⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_space {x : V} (hx : x ∈ (reals : V)) :
    realPlaneVerticalSection (realCoordinateSpace (2 : V)) x = reals := by
  ext y
  simp only [mem_realPlaneVerticalSection, realPlanePoint_mem_iff]
  tauto

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlaneVerticalSection_complement {x : V} (hx : x ∈ (reals : V)) (A : V) :
    realPlaneVerticalSection (realCoordinateSpace (2 : V) \ A) x =
      (reals : V) \ realPlaneVerticalSection A x := by
  rw [realPlaneVerticalSection_diff, realPlaneVerticalSection_space hx]

/-- The family of all vertical sections of members of H. It is bounded
inside the scalar power set even when H itself contains arbitrary sets. -/
noncomputable def realPlaneSectionFamily (H x : V) : V :=
  {D ∈ ℘ (reals : V); ∃ A ∈ H, D = realPlaneVerticalSection A x}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realPlaneSectionFamily {H x D : V} :
    D ∈ realPlaneSectionFamily H x ↔ ∃ A ∈ H, D = realPlaneVerticalSection A x := by
  constructor
  · exact fun h ↦ (mem_sep_iff.mp h).2
  · rintro ⟨A, hA, rfl⟩
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (realPlaneVerticalSection_subset_reals A x), A, hA, rfl⟩

instance realPlaneSectionFamily.definable : ℒₛₑₜ-function₂[V] realPlaneSectionFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun K H x ↦ ∀ D,
    D ∈ K ↔ ∃ A ∈ H, D = realPlaneVerticalSection A x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realPlaneSectionFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realPlaneSectionFamily]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Section commutes with arbitrary supplied family unions; no enumeration
or witness selection is hidden in this identity. -/
theorem realPlaneVerticalSection_sUnion (H x : V) :
    realPlaneVerticalSection (⋃ˢ H) x = ⋃ˢ (realPlaneSectionFamily H x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyR, hyUnion⟩ := mem_realPlaneVerticalSection.mp hy
    obtain ⟨A, hA, hyA⟩ := mem_sUnion_iff.mp hyUnion
    exact mem_sUnion_iff.mpr ⟨realPlaneVerticalSection A x,
      mem_realPlaneSectionFamily.mpr ⟨A, hA, rfl⟩, mem_realPlaneVerticalSection.mpr ⟨hyR, hyA⟩⟩
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hD
    obtain ⟨hyR, hyA⟩ := mem_realPlaneVerticalSection.mp hyD
    exact mem_realPlaneVerticalSection.mpr ⟨hyR, mem_sUnion_iff.mpr ⟨A, hA, hyA⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The family transformation is represented by an internal definable graph. -/
theorem exists_realPlaneVerticalSection_familyGraph (H x : V) :
    ∃ g ∈ (℘ (reals : V)) ^ H,
      (∀ A ∈ H, g ‘ A = realPlaneVerticalSection A x) ∧
      range g = realPlaneSectionFamily H x := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (℘ (reals : V)) (fun A ↦ realPlaneVerticalSection A x) (by definability)
    (fun A _ ↦ mem_power_iff.mpr (realPlaneVerticalSection_subset_reals A x))
  have hVal : ∀ A ∈ H, g ‘ A = realPlaneVerticalSection A x :=
    fun A hA ↦ value_eq_of_kpair_mem hg ((hGraph A hA _).mpr rfl)
  refine ⟨g, hg, hVal, ?_⟩
  ext D
  constructor
  · intro hD
    obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
    have hA := (mem_of_mem_functions hg hAD).1
    exact mem_realPlaneSectionFamily.mpr
      ⟨A, hA, (value_eq_of_kpair_mem hg hAD).symm.trans (hVal A hA)⟩
  · intro hD
    obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hD
    exact hVal A hA ▸ value_mem_range hg hA

theorem realPlaneSectionFamily_cardLE_omega {H : V} (hH : H ≤# (ω : V)) (x : V) :
    realPlaneSectionFamily H x ≤# (ω : V) := by
  obtain ⟨g, hg, _, hRange⟩ := exists_realPlaneVerticalSection_familyGraph H x
  exact hRange ▸ range_cardLE_omega_of_mem_function_of_cardLE_omega hH hg

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Supplied sequences (and arbitrary indexed families) of plane sets have
a definable section sequence with the corresponding union. No choice is used. -/
theorem exists_realPlaneVerticalSection_sequence {f I Y : V} (hf : f ∈ Y ^ I) (x : V) :
    ∃ g ∈ (℘ (reals : V)) ^ I,
      (∀ i ∈ I, g ‘ i = realPlaneVerticalSection (f ‘ i) x) ∧
      realPlaneVerticalSection (⋃ˢ (range f)) x = ⋃ˢ (range g) := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I (℘ (reals : V)) (fun i ↦ realPlaneVerticalSection (f ‘ i) x) (by definability)
    (fun i _ ↦ mem_power_iff.mpr (realPlaneVerticalSection_subset_reals (f ‘ i) x))
  have hVal : ∀ i ∈ I, g ‘ i = realPlaneVerticalSection (f ‘ i) x :=
    fun i hi ↦ value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  refine ⟨g, hg, hVal, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hyR, hyUnion⟩ := mem_realPlaneVerticalSection.mp hy
    obtain ⟨A, hA, hyA⟩ := mem_sUnion_iff.mp hyUnion
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    have hi := (mem_of_mem_functions hf hiA).1
    refine mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, ?_⟩
    rw [hVal i hi]
    exact mem_realPlaneVerticalSection.mpr
      ⟨hyR, (value_eq_of_kpair_mem hf hiA).symm ▸ hyA⟩
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
    have hi := (mem_of_mem_functions hg hiD).1
    have hDVal : D = realPlaneVerticalSection (f ‘ i) x :=
      (value_eq_of_kpair_mem hg hiD).symm.trans (hVal i hi)
    obtain ⟨hyR, hyA⟩ := mem_realPlaneVerticalSection.mp (hDVal ▸ hyD)
    exact mem_realPlaneVerticalSection.mpr
      ⟨hyR, mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hyA⟩⟩

/-- Membership in a source box splits into the two scalar intervals. -/
@[simp] theorem mem_realPlanePoint_realHalfOpenBox {a b x y : V} :
    realPlanePoint x y ∈ realHalfOpenBox (2 : V) a b ↔
      x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) ∧
      y ∈ realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) := by
  constructor
  · intro h
    have hValues := (mem_realHalfOpenBox.mp h).2
    exact ⟨by simpa only [realPlanePoint_value_zero] using hValues (0 : V) (by simp),
      by simpa only [realPlanePoint_value_one] using hValues (1 : V) (by simp)⟩
  · intro h
    refine mem_realHalfOpenBox.mpr
      ⟨realPlanePoint_mem (mem_realHalfOpenInterval.mp h.1).1 (mem_realHalfOpenInterval.mp h.2).1, ?_⟩
    intro i hi
    rcases (mem_two_iff i).mp hi with rfl | rfl
    · simpa only [realPlanePoint_value_zero] using h.1
    · simpa only [realPlanePoint_value_one] using h.2

theorem realPlaneVerticalSection_realHalfOpenBox_of_mem {a b x : V}
    (hx : x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))) :
    realPlaneVerticalSection (realHalfOpenBox (2 : V) a b) x =
      realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_realPlanePoint_realHalfOpenBox]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(mem_realHalfOpenInterval.mp h).1, hx, h⟩⟩

theorem realPlaneVerticalSection_realHalfOpenBox_of_not_mem {a b x : V}
    (hx : x ∉ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))) :
    realPlaneVerticalSection (realHalfOpenBox (2 : V) a b) x = ∅ := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_realPlanePoint_realHalfOpenBox]
  simp [hx]

/-- Every source plane-box section is a scalar source interval, including
the empty section. This holds for every fixed coordinate without choice. -/
theorem realPlaneVerticalSection_mem_realHalfOpenIntervals {A : V}
    (hA : A ∈ realHalfOpenBoxes (2 : V)) (x : V) :
    realPlaneVerticalSection A x ∈ (realHalfOpenIntervals : V) := by
  rcases mem_realHalfOpenBoxes.mp hA with rfl | ⟨a, ha, b, hb, rfl⟩
  · rw [realPlaneVerticalSection_empty]
    exact realHalfOpenIntervals_empty_mem
  · by_cases hx : x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_mem hx]
      exact mem_realHalfOpenIntervals.mpr ⟨a ‘ (1 : V),
        range_subset_of_mem_function ha _ (value_mem_range ha (by simp)), b ‘ (1 : V),
        range_subset_of_mem_function hb _ (value_mem_range hb (by simp)), rfl⟩
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_not_mem hx]
      exact realHalfOpenIntervals_empty_mem

end LO.FirstOrder.SetTheory
