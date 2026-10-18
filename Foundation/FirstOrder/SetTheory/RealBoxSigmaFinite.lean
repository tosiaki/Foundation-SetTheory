module

public import Foundation.FirstOrder.SetTheory.RealBoxVolumeFunction
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction
public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every internally finite family of real numbers has one natural-number
bound on all absolute values. Finite induction avoids witness choice. -/
theorem IsFinite.exists_natural_absolute_bound {H : V} (hH : IsFinite H)
    (hReal : H ⊆ (reals : V)) :
    ∃ m ∈ (ω : V), ∀ r ∈ H, realLT (realAbs r) (realOfNat m) := by
  have h := finiteSet_induction (P := fun H : V ↦ H ⊆ (reals : V) →
      ∃ m ∈ (ω : V), ∀ r ∈ H, realLT (realAbs r) (realOfNat m))
    (by definability) (by
      intro _
      exact ⟨0, zero_mem_ω, fun _ hr ↦ False.elim (not_mem_empty hr)⟩) (by
      intro r H ih hReal
      have hr := hReal r (mem_insert.mpr (Or.inl rfl))
      obtain ⟨m, hm, hBound⟩ := ih (fun x hx ↦ hReal x (mem_insert.mpr (Or.inr hx)))
      obtain ⟨k, hk, hrk⟩ := exists_nat_real_gt (realAbs_mem_reals hr)
      obtain ⟨L, hL, hmL, hkL⟩ := exists_omega_common_superset hm hk
      refine ⟨L, hL, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact realLT_of_realLT_of_realLE hrk (realOfNat_le_of_subset hk hL hkL)
      · exact realLT_of_realLT_of_realLE (hBound x hx) (realOfNat_le_of_subset hm hL hmL)) hH
  exact h hReal

/-- An absolute-value bound places a point inside the symmetric half-open
interval. The lower bound is strict as well, so no endpoint case is needed. -/
theorem mem_realHalfOpenInterval_of_absolute_bound {x r : V}
    (hx : x ∈ (reals : V)) (hBound : realLT (realAbs x) r) :
    x ∈ realHalfOpenInterval (realNeg r) r := by
  have hNeg : realLT (realNeg x) r :=
    realLT_of_realLE_of_realLT (realLE_neg_abs hx) hBound
  have hLo0 := realLT_add_right hNeg hx
  rw [realAdd_left_neg hx] at hLo0
  have hLo := realLT_add_right hLo0 (realNeg_mem_reals hBound.2.1)
  rw [realAdd_zero_left (realNeg_mem_reals hBound.2.1),
    realAdd_add_left_neg hBound.2.1 hx] at hLo
  exact mem_realHalfOpenInterval.mpr ⟨hx, realLE_of_realLT hLo,
    realLT_of_realLE_of_realLT (realLE_self_abs hx) hBound⟩

/-- Symmetric boxes with a natural-number radius. In the empty coordinate
power, the same definition gives the singleton empty tuple. -/
noncomputable def realNaturalBoundBox (n m : V) : V :=
  realHalfOpenBox n (n ×ˢ {realNeg (realOfNat m)}) (n ×ˢ {realOfNat m})

instance realNaturalBoundBox.definable : ℒₛₑₜ-function₂[V] realNaturalBoundBox := by
  unfold realNaturalBoundBox
  definability

theorem realNaturalBoundBox_mem {n m : V} (hm : m ∈ (ω : V)) :
    realNaturalBoundBox n m ∈ realHalfOpenBoxes n := by
  have hLower : n ×ˢ {realNeg (realOfNat m)} ∈ realCoordinateSpace n :=
    mem_function_of_mem_function_of_subset
      (constantSingletonFamily_mem_function (realNeg (realOfNat m)) n) (by
        intro r hr
        exact (mem_singleton_iff.mp hr).symm ▸ realNeg_mem_reals (realOfNat_mem_reals hm))
  have hUpper : n ×ˢ {realOfNat m} ∈ realCoordinateSpace n :=
    mem_function_of_mem_function_of_subset (constantSingletonFamily_mem_function (realOfNat m) n) (by
      intro r hr
      exact (mem_singleton_iff.mp hr).symm ▸ realOfNat_mem_reals hm)
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨_, hLower, _, hUpper, rfl⟩)

/-- Every tuple with an internally finite coordinate set lies in a box
with a natural-number radius, including the empty tuple. -/
theorem exists_realNaturalBoundBox_containing {n x : V} (hn : n ∈ (ω : V))
    (hx : x ∈ realCoordinateSpace n) :
    ∃ m ∈ (ω : V), x ∈ realNaturalBoundBox n m := by
  have hFinite : IsFinite (x “ n) :=
    (IsFinite.of_mem_ω hn).image_of_mem_function hx (subset_refl n)
  obtain ⟨m, hm, hBound⟩ := hFinite.exists_natural_absolute_bound (image_subset_of_mem_function hx)
  refine ⟨m, hm, mem_realHalfOpenBox.mpr ⟨hx, ?_⟩⟩
  intro i hi
  have hValue : x ‘ i ∈ x “ n := by
    obtain ⟨r, _, hir⟩ := exists_of_mem_function hx i hi
    exact (value_eq_of_kpair_mem hx hir).symm ▸ mem_image_iff.mpr ⟨i, hi, hir⟩
  rw [constantSingletonFamily_value _ _ _ hi, constantSingletonFamily_value _ _ _ hi]
  exact mem_realHalfOpenInterval_of_absolute_bound
    (range_subset_of_mem_function hx _ (value_mem_range hx hi)) (hBound _ hValue)

/-- Bounded half-open boxes form an explicit countable cover of the finite
real coordinate space. The construction uses no choice principle. -/
theorem exists_countable_realHalfOpenBox_cover {n : V} (hn : n ∈ (ω : V)) :
    ∃ f ∈ realHalfOpenBoxes n ^ (ω : V), realCoordinateSpace n = ⋃ˢ (range f) := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (realHalfOpenBoxes n) (realNaturalBoundBox n) (by definability)
    (fun _ hm ↦ realNaturalBoundBox_mem hm)
  have hfv : ∀ m ∈ (ω : V), f ‘ m = realNaturalBoundBox n m :=
    fun m hm ↦ value_eq_of_kpair_mem hf ((hGraph m hm _).mpr rfl)
  refine ⟨f, hf, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨m, hm, hxm⟩ := exists_realNaturalBoundBox_containing hn hx
    exact mem_sUnion_iff.mpr ⟨f ‘ m, value_mem_range hf hm, (hfv m hm).symm ▸ hxm⟩
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (realHalfOpenBoxes_isSemiring hn).1 A (range_subset_of_mem_function hf A hA) x hxA

/-- Any finite-valued assignment on the bounded-box semiring is sigma
finite on the finite real coordinate space, independently of additivity. -/
theorem realHalfOpenBoxes_sigmaFinite {n μ : V} (hn : n ∈ (ω : V))
    (hμ : μ ∈ (reals : V) ^ realHalfOpenBoxes n) :
    IsSigmaFiniteOn μ (realHalfOpenBoxes n) (realCoordinateSpace n) := by
  obtain ⟨f, hf, hCover⟩ := exists_countable_realHalfOpenBox_cover hn
  exact ⟨f, hf, hCover, fun m hm ↦ range_subset_of_mem_function hμ _
    (value_mem_range hμ (range_subset_of_mem_function hf _ (value_mem_range hf hm)))⟩

end LO.FirstOrder.SetTheory
