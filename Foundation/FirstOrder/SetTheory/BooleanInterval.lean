module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebraOrder
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The principal interval below p. The meet characterization makes this
carrier independent of the choice of a complement operation. -/
noncomputable def booleanInterval (B m p : V) : V :=
  {x ∈ B ; m ‘ ⟨x, p⟩ₖ = x}

@[simp] theorem mem_booleanInterval {B m p x : V} :
    x ∈ booleanInterval B m p ↔ x ∈ B ∧ m ‘ ⟨x, p⟩ₖ = x := mem_sep_iff

instance booleanInterval.definable : ℒₛₑₜ-function₃[V] booleanInterval := by
  have hd : ℒₛₑₜ-relation₄[V] (fun I B m p : V ↦
      ∀ x, x ∈ I ↔ x ∈ B ∧ m ‘ ⟨x, p⟩ₖ = x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanInterval (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_booleanInterval]

/-- Internal graph of relative complementation x ↦ p ∧ c(x). -/
noncomputable def booleanIntervalComplement (B m c p : V) : V :=
  sep (booleanInterval B m p ×ˢ booleanInterval B m p)
    (fun q ↦ kpair.π₂ q = booleanDifference m c p (kpair.π₁ q))
    (by unfold booleanDifference; definability)

@[simp] theorem mem_booleanIntervalComplement {B m c p x y : V} :
    ⟨x, y⟩ₖ ∈ booleanIntervalComplement B m c p ↔
      x ∈ booleanInterval B m p ∧ y ∈ booleanInterval B m p ∧ y = booleanDifference m c p x := by
  simp [booleanIntervalComplement, and_assoc]

instance booleanIntervalComplement.definable : ℒₛₑₜ-function₄[V] booleanIntervalComplement := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C B m c p : V ↦ ∀ q,
      q ∈ C ↔ q ∈ booleanInterval B m p ×ˢ booleanInterval B m p ∧
        kpair.π₂ q = booleanDifference m c p (kpair.π₁ q)) := by
    unfold booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanIntervalComplement (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanIntervalComplement, mem_sep_iff]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem mem_interval_iff_le {p x : V} (hp : p ∈ B) :
    x ∈ booleanInterval B m p ↔ x ∈ B ∧ ⟨x, p⟩ₖ ∈ booleanOrder B m c z := by
  rw [mem_booleanInterval]
  exact ⟨fun hx ↦ ⟨hx.1, (h.order_iff_meet_eq hx.1 hp).mpr hx.2⟩,
    fun hx ↦ ⟨hx.1, (h.order_iff_meet_eq hx.1 hp).mp hx.2⟩⟩

theorem interval_zero_mem {p : V} (hp : p ∈ B) : z ∈ booleanInterval B m p :=
  (h.mem_interval_iff_le hp).mpr ⟨h.zero_mem, h.zero_le hp⟩

theorem interval_top_mem {p : V} (hp : p ∈ B) : p ∈ booleanInterval B m p :=
  mem_booleanInterval.mpr ⟨hp, h.meet_self hp⟩

theorem interval_join_mem {p x y : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    j ‘ ⟨x, y⟩ₖ ∈ booleanInterval B m p := by
  obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
  obtain ⟨hyB, hyp⟩ := (h.mem_interval_iff_le hp).mp hy
  exact (h.mem_interval_iff_le hp).mpr ⟨h.join_mem hxB hyB, h.join_le hxB hyB hp hxp hyp⟩

theorem interval_meet_mem {p x y : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    m ‘ ⟨x, y⟩ₖ ∈ booleanInterval B m p := by
  obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
  have hyB := (mem_booleanInterval.mp hy).1
  exact (h.mem_interval_iff_le hp).mpr ⟨h.meet_mem hxB hyB,
    h.order_trans (h.meet_mem hxB hyB) hxB hp (h.meet_le_left hxB hyB) hxp⟩

theorem interval_relativeComplement_mem {p x : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) : booleanDifference m c p x ∈ booleanInterval B m p :=
  (h.mem_interval_iff_le hp).mpr
    ⟨h.meet_mem hp (h.compl_mem (mem_booleanInterval.mp hx).1),
      h.meet_le_left hp (h.compl_mem (mem_booleanInterval.mp hx).1)⟩

theorem intervalComplement_function {p : V} (hp : p ∈ B) :
    booleanIntervalComplement B m c p ∈ booleanInterval B m p ^ booleanInterval B m p := by
  apply mem_function.intro sep_subset
  intro x hx
  refine ⟨booleanDifference m c p x,
    mem_booleanIntervalComplement.mpr ⟨hx, h.interval_relativeComplement_mem hp hx, rfl⟩, ?_⟩
  exact fun _ hy ↦ (mem_booleanIntervalComplement.mp hy).2.2

theorem intervalComplement_value {p x : V} (hp : p ∈ B) (hx : x ∈ booleanInterval B m p) :
    (booleanIntervalComplement B m c p) ‘ x = booleanDifference m c p x :=
  value_eq_of_kpair_mem (h.intervalComplement_function hp)
    (mem_booleanIntervalComplement.mpr ⟨hx, h.interval_relativeComplement_mem hp hx, rfl⟩)

/-- The principal interval below a nonzero element is a Boolean algebra.
Join and meet are restricted ambient graphs; complement is relative to p.
In general this is not a subalgebra with the original top and complement. -/
theorem interval_isBooleanAlgebra {p : V} (hp : p ∈ B) (hpz : p ≠ z) :
    let I := booleanInterval B m p
    IsBooleanAlgebraOn I (j ↾ (I ×ˢ I)) (m ↾ (I ×ˢ I))
      (booleanIntervalComplement B m c p) z p := by
  let I := booleanInterval B m p
  change IsBooleanAlgebraOn I (j ↾ (I ×ˢ I)) (m ↾ (I ×ˢ I))
    (booleanIntervalComplement B m c p) z p
  have hSub : I ⊆ B := fun _ hx ↦ (mem_booleanInterval.mp hx).1
  have hProd : I ×ˢ I ⊆ B ×ˢ B := by
    intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hq
    exact kpair_mem_iff.mpr ⟨hSub x hx, hSub y hy⟩
  have hj := restrict_mem_function_of_mapsTo h.join_function hProd (D := I) (by
    intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hq
    exact h.interval_join_mem hp hx hy)
  have hm := restrict_mem_function_of_mapsTo h.meet_function hProd (D := I) (by
    intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hq
    exact h.interval_meet_mem hp hx hy)
  have hjv : ∀ x ∈ I, ∀ y ∈ I, (j ↾ (I ×ˢ I)) ‘ ⟨x, y⟩ₖ = j ‘ ⟨x, y⟩ₖ :=
    fun _ hx _ hy ↦ restrict_value_eq_on_domain h.join_function hj (kpair_mem_iff.mpr ⟨hx, hy⟩)
  have hmv : ∀ x ∈ I, ∀ y ∈ I, (m ↾ (I ×ˢ I)) ‘ ⟨x, y⟩ₖ = m ‘ ⟨x, y⟩ₖ :=
    fun _ hx _ hy ↦ restrict_value_eq_on_domain h.meet_function hm (kpair_mem_iff.mpr ⟨hx, hy⟩)
  have hJoin : ∀ x ∈ I, ∀ y ∈ I, j ‘ ⟨x, y⟩ₖ ∈ I := fun _ hx _ hy ↦ h.interval_join_mem hp hx hy
  have hMeet : ∀ x ∈ I, ∀ y ∈ I, m ‘ ⟨x, y⟩ₖ ∈ I := fun _ hx _ hy ↦ h.interval_meet_mem hp hx hy
  refine ⟨hj, hm, h.intervalComplement_function hp, h.interval_zero_mem hp,
    h.interval_top_mem hp, hpz.symm, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [hjv, hmv, hx, hy, hJoin, hMeet]
    exact ⟨h.join_comm (hSub x hx) (hSub y hy), h.meet_comm (hSub x hx) (hSub y hy),
      h.join_absorb (hSub x hx) (hSub y hy), h.meet_absorb (hSub x hx) (hSub y hy)⟩
  · intro x hx y hy d hd
    simp only [hjv, hmv, hx, hy, hd, hJoin, hMeet]
    exact ⟨h.join_assoc (hSub x hx) (hSub y hy) (hSub d hd),
      h.meet_assoc (hSub x hx) (hSub y hy) (hSub d hd),
      h.join_distrib (hSub x hx) (hSub y hy) (hSub d hd),
      h.meet_distrib (hSub x hx) (hSub y hy) (hSub d hd)⟩
  · intro x hx
    rw [h.intervalComplement_value hp hx,
      hjv x hx _ (h.interval_relativeComplement_mem hp hx),
      hmv x hx _ (h.interval_relativeComplement_mem hp hx)]
    have hxB := hSub x hx
    have hxp := ((h.mem_interval_iff_le hp).mp hx).2
    unfold booleanDifference
    constructor
    · rw [h.join_distrib hxB hp (h.compl_mem hxB), (h.order_iff_join_eq hxB hp).mp hxp,
        h.join_compl hxB, h.meet_one hp]
    · rw [h.meet_comm hp (h.compl_mem hxB), ← h.meet_assoc hxB (h.compl_mem hxB) hp,
        h.meet_compl hxB, h.meet_comm h.zero_mem hp, h.meet_zero hp]

theorem interval_one : booleanInterval B m o = B := by
  apply subset_antisymm
  · exact fun _ hx ↦ (mem_booleanInterval.mp hx).1
  · exact fun x hx ↦ (h.mem_interval_iff_le h.one_mem).mpr ⟨hx, h.le_one hx⟩

theorem interval_zero : booleanInterval B m z = {z} := by
  ext x
  rw [mem_booleanInterval]
  constructor
  · intro hx
    have he : x = z := hx.2.symm.trans (h.meet_zero hx.1)
    simpa using he
  · intro hx
    have he : x = z := by simpa using hx
    subst x
    exact ⟨h.zero_mem, h.meet_self h.zero_mem⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
