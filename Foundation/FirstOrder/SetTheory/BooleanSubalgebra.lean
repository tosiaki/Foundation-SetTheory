module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebraLaws
public import Foundation.FirstOrder.SetTheory.GeneratedFilter

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A subalgebra carrier for the indicated ambient Boolean algebra. The
operations remain those of the ambient algebra; their restrictions give the
operations on the smaller carrier. Ambient Boolean algebra axioms are assumed
separately, so closure is itself a first-order predicate. -/
def IsBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  A ⊆ B ∧ z ∈ A ∧ o ∈ A ∧
  (∀ a ∈ A, ∀ b ∈ A, j ‘ ⟨a, b⟩ₖ ∈ A) ∧
  (∀ a ∈ A, ∀ b ∈ A, m ‘ ⟨a, b⟩ₖ ∈ A) ∧
  (∀ a ∈ A, c ‘ a ∈ A)

instance IsBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanSubalgebraOn
  definability

namespace IsBooleanSubalgebraOn

variable {A B j m c z o : V} (hA : IsBooleanSubalgebraOn A B j m c z o)
include hA

theorem subset_carrier : A ⊆ B := hA.1
theorem zero_mem : z ∈ A := hA.2.1
theorem one_mem : o ∈ A := hA.2.2.1
theorem join_mem {a b : V} (ha : a ∈ A) (hb : b ∈ A) : j ‘ ⟨a, b⟩ₖ ∈ A :=
  hA.2.2.2.1 a ha b hb
theorem meet_mem {a b : V} (ha : a ∈ A) (hb : b ∈ A) : m ‘ ⟨a, b⟩ₖ ∈ A :=
  hA.2.2.2.2.1 a ha b hb
theorem compl_mem {a : V} (ha : a ∈ A) : c ‘ a ∈ A := hA.2.2.2.2.2 a ha

end IsBooleanSubalgebraOn

/-- Restrict a set-coded function to a smaller domain and closed codomain. -/
theorem restrict_mem_function_of_mapsTo {f X Y A D : V} (hf : f ∈ Y ^ X)
    (hAX : A ⊆ X) (hMap : ∀ a ∈ A, f ‘ a ∈ D) : f ↾ A ∈ D ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨hp, a, ha, b, rfl⟩ := mem_restrict_iff.mp hp
    have he := value_eq_of_kpair_mem hf hp
    exact kpair_mem_iff.mpr ⟨ha, he ▸ hMap a ha⟩
  · intro a ha
    obtain ⟨b, hb, hUnique⟩ := exists_unique_of_mem_function hf a (hAX a ha)
    exact ⟨b, kpair_mem_restrict_iff.mpr ⟨hb, ha⟩,
      fun d hd ↦ hUnique d (kpair_mem_restrict_iff.mp hd).1⟩

theorem restrict_value_eq_on_domain {f X Y A D a : V} (hf : f ∈ Y ^ X)
    (hr : f ↾ A ∈ D ^ A) (ha : a ∈ A) : (f ↾ A) ‘ a = f ‘ a := by
  obtain ⟨b, hb, _⟩ := exists_unique_of_mem_function hr a ha
  exact (value_eq_of_kpair_mem hr hb).trans
    (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mp hb).1).symm

/-- A closed subcarrier inherits a Boolean algebra by restricting the actual
ambient operation graphs, not by selecting new operations. -/
theorem IsBooleanSubalgebraOn.isBooleanAlgebra_restrict {A B j m c z o : V}
    (hA : IsBooleanSubalgebraOn A B j m c z o) (h : IsBooleanAlgebraOn B j m c z o) :
    IsBooleanAlgebraOn A (j ↾ (A ×ˢ A)) (m ↾ (A ×ˢ A)) (c ↾ A) z o := by
  have hProd : A ×ˢ A ⊆ B ×ˢ B := by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hA.subset_carrier a ha, hA.subset_carrier b hb⟩
  have hj := restrict_mem_function_of_mapsTo h.join_function hProd (D := A) (by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    exact hA.join_mem ha hb)
  have hm := restrict_mem_function_of_mapsTo h.meet_function hProd (D := A) (by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    exact hA.meet_mem ha hb)
  have hc := restrict_mem_function_of_mapsTo h.compl_function hA.subset_carrier
    (fun _ ha ↦ hA.compl_mem ha)
  have hjv : ∀ a ∈ A, ∀ b ∈ A, (j ↾ (A ×ˢ A)) ‘ ⟨a, b⟩ₖ = j ‘ ⟨a, b⟩ₖ :=
    fun _ ha _ hb ↦ restrict_value_eq_on_domain h.join_function hj (kpair_mem_iff.mpr ⟨ha, hb⟩)
  have hmv : ∀ a ∈ A, ∀ b ∈ A, (m ↾ (A ×ˢ A)) ‘ ⟨a, b⟩ₖ = m ‘ ⟨a, b⟩ₖ :=
    fun _ ha _ hb ↦ restrict_value_eq_on_domain h.meet_function hm (kpair_mem_iff.mpr ⟨ha, hb⟩)
  have hcv : ∀ a ∈ A, (c ↾ A) ‘ a = c ‘ a :=
    fun _ ha ↦ restrict_value_eq_on_domain h.compl_function hc ha
  refine ⟨hj, hm, hc, hA.zero_mem, hA.one_mem, h.zero_ne_one, ?_, ?_, ?_⟩
  · intro a ha b hb
    simp only [hjv, hmv, ha, hb, hA.join_mem, hA.meet_mem]
    exact ⟨h.join_comm (hA.1 a ha) (hA.1 b hb), h.meet_comm (hA.1 a ha) (hA.1 b hb),
      h.join_absorb (hA.1 a ha) (hA.1 b hb), h.meet_absorb (hA.1 a ha) (hA.1 b hb)⟩
  · intro a ha b hb d hd
    simp only [hjv, hmv, ha, hb, hd, hA.join_mem, hA.meet_mem]
    exact ⟨h.join_assoc (hA.1 a ha) (hA.1 b hb) (hA.1 d hd),
      h.meet_assoc (hA.1 a ha) (hA.1 b hb) (hA.1 d hd),
      h.join_distrib (hA.1 a ha) (hA.1 b hb) (hA.1 d hd),
      h.meet_distrib (hA.1 a ha) (hA.1 b hb) (hA.1 d hd)⟩
  · intro a ha
    rw [hcv a ha, hjv a ha _ (hA.compl_mem ha), hmv a ha _ (hA.compl_mem ha)]
    exact ⟨h.join_compl (hA.1 a ha), h.meet_compl (hA.1 a ha)⟩

/-- The family being intersected is a set, obtained by Separation on the
power set of the ambient carrier. -/
noncomputable def booleanSubalgebrasContaining (S B j m c z o : V) : V :=
  sep (℘ B) (fun A ↦ IsBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A)
    (by unfold IsBooleanSubalgebraOn; definability)

@[simp] theorem mem_booleanSubalgebrasContaining {S B j m c z o A : V} :
    A ∈ booleanSubalgebrasContaining S B j m c z o ↔
      IsBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A := by
  simp only [booleanSubalgebrasContaining, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.subset_carrier, h⟩⟩

instance booleanSubalgebrasContaining.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ booleanSubalgebrasContaining (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ A,
      A ∈ v 0 ↔ IsBooleanSubalgebraOn A (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∧ v 1 ⊆ A) := by
    unfold IsBooleanSubalgebraOn
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanSubalgebrasContaining (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_booleanSubalgebrasContaining]

/-- Intersection within B, including the empty-family convention. -/
noncomputable def generatedBooleanSubalgebra (S B j m c z o : V) : V :=
  intersectionWithin B (booleanSubalgebrasContaining S B j m c z o)

@[simp] theorem mem_generatedBooleanSubalgebra {S B j m c z o a : V} :
    a ∈ generatedBooleanSubalgebra S B j m c z o ↔
      a ∈ B ∧ ∀ A : V, IsBooleanSubalgebraOn A B j m c z o → S ⊆ A → a ∈ A := by
  simp only [generatedBooleanSubalgebra, mem_intersectionWithin, mem_booleanSubalgebrasContaining]
  constructor
  · exact fun h ↦ ⟨h.1, fun A hA hS ↦ h.2 A ⟨hA, hS⟩⟩
  · exact fun h ↦ ⟨h.1, fun A hA ↦ h.2 A hA.1 hA.2⟩

instance generatedBooleanSubalgebra.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ generatedBooleanSubalgebra (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ a,
      a ∈ v 0 ↔ a ∈ v 2 ∧ ∀ A : V,
        IsBooleanSubalgebraOn A (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) → v 1 ⊆ A → a ∈ A) := by
    unfold IsBooleanSubalgebraOn
    definability
  apply hd.of_iff
  intro v
  change v 0 = generatedBooleanSubalgebra (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_generatedBooleanSubalgebra]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem self_subalgebra : IsBooleanSubalgebraOn B B j m c z o :=
  ⟨subset_refl B, h.zero_mem, h.one_mem, fun _ ha _ hb ↦ h.join_mem ha hb,
    fun _ ha _ hb ↦ h.meet_mem ha hb, fun _ ha ↦ h.compl_mem ha⟩

/-- Arbitrary intersections, including the empty family, relative to B. -/
theorem subalgebra_intersectionWithin {K : V}
    (hK : ∀ A ∈ K, IsBooleanSubalgebraOn A B j m c z o) :
    IsBooleanSubalgebraOn (intersectionWithin B K) B j m c z o := by
  refine ⟨fun a ha ↦ (mem_intersectionWithin.mp ha).1, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_intersectionWithin.mpr ⟨h.zero_mem, fun A hA ↦ (hK A hA).zero_mem⟩
  · exact mem_intersectionWithin.mpr ⟨h.one_mem, fun A hA ↦ (hK A hA).one_mem⟩
  · intro a ha b hb
    obtain ⟨haB, haK⟩ := mem_intersectionWithin.mp ha
    obtain ⟨hbB, hbK⟩ := mem_intersectionWithin.mp hb
    exact mem_intersectionWithin.mpr ⟨h.join_mem haB hbB,
      fun A hA ↦ (hK A hA).join_mem (haK A hA) (hbK A hA)⟩
  · intro a ha b hb
    obtain ⟨haB, haK⟩ := mem_intersectionWithin.mp ha
    obtain ⟨hbB, hbK⟩ := mem_intersectionWithin.mp hb
    exact mem_intersectionWithin.mpr ⟨h.meet_mem haB hbB,
      fun A hA ↦ (hK A hA).meet_mem (haK A hA) (hbK A hA)⟩
  · intro a ha
    obtain ⟨haB, haK⟩ := mem_intersectionWithin.mp ha
    exact mem_intersectionWithin.mpr ⟨h.compl_mem haB,
      fun A hA ↦ (hK A hA).compl_mem (haK A hA)⟩

theorem subalgebra_sInter {K : V} (hNe : IsNonempty K)
    (hK : ∀ A ∈ K, IsBooleanSubalgebraOn A B j m c z o) :
    IsBooleanSubalgebraOn (⋂ˢ K) B j m c z o := by
  have he := intersectionWithin_eq_sInter hNe (fun A hA ↦ (hK A hA).subset_carrier)
  rw [← he]
  exact h.subalgebra_intersectionWithin hK

theorem subalgebrasContaining_nonempty {S : V} (hS : S ⊆ B) :
    IsNonempty (booleanSubalgebrasContaining S B j m c z o) :=
  ⟨B, mem_booleanSubalgebrasContaining.mpr ⟨h.self_subalgebra, hS⟩⟩

theorem generated_isSubalgebra (S : V) :
    IsBooleanSubalgebraOn (generatedBooleanSubalgebra S B j m c z o) B j m c z o :=
  h.subalgebra_intersectionWithin (fun _ hA ↦ (mem_booleanSubalgebrasContaining.mp hA).1)

theorem subset_generated {S : V} (hS : S ⊆ B) :
    S ⊆ generatedBooleanSubalgebra S B j m c z o :=
  fun a ha ↦ mem_generatedBooleanSubalgebra.mpr ⟨hS a ha, fun _ _ hSA ↦ hSA a ha⟩

theorem generated_least {S A : V} (hA : IsBooleanSubalgebraOn A B j m c z o)
    (hSA : S ⊆ A) : generatedBooleanSubalgebra S B j m c z o ⊆ A :=
  fun a ha ↦ (mem_generatedBooleanSubalgebra.mp ha).2 A hA hSA

theorem generated_eq_sInter {S : V} (hS : S ⊆ B) :
    generatedBooleanSubalgebra S B j m c z o = ⋂ˢ (booleanSubalgebrasContaining S B j m c z o) :=
  intersectionWithin_eq_sInter (h.subalgebrasContaining_nonempty hS)
    (fun _ hA ↦ (mem_booleanSubalgebrasContaining.mp hA).1.subset_carrier)

theorem generated_unique {S A : V} (hS : S ⊆ B)
    (hA : IsBooleanSubalgebraOn A B j m c z o) (hSA : S ⊆ A)
    (hLeast : ∀ D : V, IsBooleanSubalgebraOn D B j m c z o → S ⊆ D → A ⊆ D) :
    A = generatedBooleanSubalgebra S B j m c z o :=
  subset_antisymm (hLeast _ (h.generated_isSubalgebra S) (h.subset_generated hS))
    (h.generated_least hA hSA)

theorem generated_mono {S T : V} (hST : S ⊆ T) (hT : T ⊆ B) :
    generatedBooleanSubalgebra S B j m c z o ⊆ generatedBooleanSubalgebra T B j m c z o :=
  h.generated_least (h.generated_isSubalgebra T) (subset_trans hST (h.subset_generated hT))

theorem generated_eq_of_subalgebra {A : V} (hA : IsBooleanSubalgebraOn A B j m c z o) :
    generatedBooleanSubalgebra A B j m c z o = A :=
  subset_antisymm (h.generated_least hA (subset_refl A)) (h.subset_generated hA.subset_carrier)

theorem generated_idempotent (S : V) :
    generatedBooleanSubalgebra (generatedBooleanSubalgebra S B j m c z o) B j m c z o =
      generatedBooleanSubalgebra S B j m c z o :=
  h.generated_eq_of_subalgebra (h.generated_isSubalgebra S)

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
