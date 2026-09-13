module

public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra
public import Foundation.FirstOrder.SetTheory.BooleanAlgebraOrder

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A set-coded homomorphism between the indicated Boolean algebra data.
The Boolean algebra axioms for the two sets of data are assumed separately. -/
def IsBooleanHomomorphism (f B D j m c z o J M C Z O : V) : Prop :=
  f ∈ D ^ B ∧ f ‘ z = Z ∧ f ‘ o = O ∧
  (∀ a ∈ B, ∀ b ∈ B, f ‘ (j ‘ ⟨a, b⟩ₖ) = J ‘ ⟨f ‘ a, f ‘ b⟩ₖ) ∧
  (∀ a ∈ B, ∀ b ∈ B, f ‘ (m ‘ ⟨a, b⟩ₖ) = M ‘ ⟨f ‘ a, f ‘ b⟩ₖ) ∧
  (∀ a ∈ B, f ‘ (c ‘ a) = C ‘ (f ‘ a))

/-- An embedding is an injective homomorphism, equivalently an isomorphism
onto its image subalgebra. It need not be onto the whole target. -/
def IsBooleanEmbedding (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanHomomorphism f B D j m c z o J M C Z O ∧ Injective f

/-- Isomorphisms are bijective homomorphisms between the specified carriers. -/
def IsBooleanIsomorphism (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanEmbedding f B D j m c z o J M C Z O ∧ range f = D

instance IsBooleanHomomorphism.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanHomomorphism (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanHomomorphism
  definability

instance IsBooleanEmbedding.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanEmbedding (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanEmbedding IsBooleanHomomorphism
  definability

instance IsBooleanIsomorphism.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanIsomorphism (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanIsomorphism IsBooleanEmbedding IsBooleanHomomorphism
  definability

theorem function_range_preimage {f B D y : V} (hf : f ∈ D ^ B) (hy : y ∈ range f) :
    ∃ x ∈ B, f ‘ x = y := by
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  exact ⟨x, (mem_of_mem_functions hf hxy).1, value_eq_of_kpair_mem hf hxy⟩

theorem function_injective_value {f B D x y : V} (hf : f ∈ D ^ B) (hi : Injective f)
    (hx : x ∈ B) (hy : y ∈ B) (he : f ‘ x = f ‘ y) : x = y := by
  obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function hf x hx
  obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function hf y hy
  have huv : u = v := (value_eq_of_kpair_mem hf hu).symm.trans
    (he.trans (value_eq_of_kpair_mem hf hv))
  subst v
  exact hi x y u hu hv

namespace IsBooleanHomomorphism

variable {f B D j m c z o J M C Z O : V}
variable (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
include hf

theorem mem_function : f ∈ D ^ B := hf.1
theorem map_zero : f ‘ z = Z := hf.2.1
theorem map_one : f ‘ o = O := hf.2.2.1
theorem map_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    f ‘ (j ‘ ⟨a, b⟩ₖ) = J ‘ ⟨f ‘ a, f ‘ b⟩ₖ := hf.2.2.2.1 a ha b hb
theorem map_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    f ‘ (m ‘ ⟨a, b⟩ₖ) = M ‘ ⟨f ‘ a, f ‘ b⟩ₖ := hf.2.2.2.2.1 a ha b hb
theorem map_compl {a : V} (ha : a ∈ B) : f ‘ (c ‘ a) = C ‘ (f ‘ a) := hf.2.2.2.2.2 a ha
theorem value_mem {a : V} (ha : a ∈ B) : f ‘ a ∈ D :=
  range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 ha)

theorem range_isSubalgebra (hB : IsBooleanAlgebraOn B j m c z o) :
    IsBooleanSubalgebraOn (range f) D J M C Z O := by
  refine ⟨range_subset_of_mem_function hf.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf.map_zero]
    exact value_mem_range hf.1 hB.zero_mem
  · rw [← hf.map_one]
    exact value_mem_range hf.1 hB.one_mem
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.1 hx
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.1 hy
    rw [← hf.map_join ha hb]
    exact value_mem_range hf.1 (hB.join_mem ha hb)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.1 hx
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.1 hy
    rw [← hf.map_meet ha hb]
    exact value_mem_range hf.1 (hB.meet_mem ha hb)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.1 hx
    rw [← hf.map_compl ha]
    exact value_mem_range hf.1 (hB.compl_mem ha)

theorem preserves_order (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanOrder B m c z) :
    ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z := by
  apply (hD.order_iff_meet_eq (hf.value_mem ha) (hf.value_mem hb)).mpr
  rw [← hf.map_meet ha hb, (hB.order_iff_meet_eq ha hb).mp hab]

theorem order_iff_of_injective (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) (hi : Injective f)
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro he
    apply (hB.order_iff_meet_eq ha hb).mpr
    apply function_injective_value hf.1 hi (hB.meet_mem ha hb) ha
    rw [hf.map_meet ha hb]
    exact (hD.order_iff_meet_eq (hf.value_mem ha) (hf.value_mem hb)).mp he
  · exact hf.preserves_order hB hD ha hb

/-- Corestrict to the actual image, with the target operation graphs restricted. -/
theorem to_range (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    let R := range f
    IsBooleanHomomorphism f B R j m c z o (J ↾ (R ×ˢ R)) (M ↾ (R ×ˢ R)) (C ↾ R) Z O := by
  let R := range f
  have hR := (hf.range_isSubalgebra hB).isBooleanAlgebra_restrict hD
  have hfr : f ∈ R ^ B := by
    letI : IsFunction f := IsFunction.of_mem hf.1
    simpa [domain_eq_of_mem_function hf.1] using IsFunction.mem_function f
  refine ⟨hfr, hf.map_zero, hf.map_one, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [restrict_value_eq_on_domain hD.join_function hR.join_function
      (kpair_mem_iff.mpr ⟨value_mem_range hf.1 ha, value_mem_range hf.1 hb⟩)]
    exact hf.map_join ha hb
  · intro a ha b hb
    rw [restrict_value_eq_on_domain hD.meet_function hR.meet_function
      (kpair_mem_iff.mpr ⟨value_mem_range hf.1 ha, value_mem_range hf.1 hb⟩)]
    exact hf.map_meet ha hb
  · intro a ha
    rw [restrict_value_eq_on_domain hD.compl_function hR.compl_function (value_mem_range hf.1 ha)]
    exact hf.map_compl ha

end IsBooleanHomomorphism

theorem IsBooleanEmbedding.isomorphism_to_range {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanEmbedding f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    let R := range f
    IsBooleanSubalgebraOn R D J M C Z O ∧
    IsBooleanIsomorphism f B R j m c z o (J ↾ (R ×ˢ R)) (M ↾ (R ×ˢ R)) (C ↾ R) Z O :=
  ⟨hf.1.range_isSubalgebra hB, ⟨hf.1.to_range hB hD, hf.2⟩, rfl⟩

end LO.FirstOrder.SetTheory
