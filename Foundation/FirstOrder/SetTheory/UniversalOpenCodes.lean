module

public import Foundation.FirstOrder.SetTheory.BorelContinuousPreimage
public import Foundation.FirstOrder.SetTheory.TopologicalCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Decode successor codes for a countably injected basis; code zero is
reserved for the empty open set. Invalid codes also decode to the empty set. -/
noncomputable def basisCodeValue (e B n : V) : V :=
  ⋃ˢ {U ∈ B; succ (e ‘ U) = n}

instance basisCodeValue.definable : ℒₛₑₜ-function₃[V] basisCodeValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A e B n ↦ ∀ x, x ∈ A ↔
      ∃ U ∈ B, succ (e ‘ U) = n ∧ x ∈ U) := by definability
  apply hd.of_iff
  intro v
  change v 0 = basisCodeValue (v 1) (v 2) (v 3) ↔ _
  simp only [basisCodeValue, mem_ext_iff, mem_sUnion_iff, mem_sep_iff]
  simp only [and_assoc]

@[simp] theorem mem_basisCodeValue {e B n x : V} :
    x ∈ basisCodeValue e B n ↔ ∃ U ∈ B, succ (e ‘ U) = n ∧ x ∈ U := by
  simp only [basisCodeValue, mem_sUnion_iff, mem_sep_iff]
  tauto

@[simp] theorem basisCodeValue_zero (e B : V) : basisCodeValue e B ∅ = ∅ := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨U, _, he, _⟩ := mem_basisCodeValue.mp hx
    have hm : e ‘ U ∈ succ (e ‘ U) := by simp
    exact False.elim (not_mem_empty (he ▸ hm))
  · exact empty_subset _

theorem basisCodeValue_eq {e B U : V} (he : e ∈ (ω : V) ^ B)
    (hi : Injective e) (hU : U ∈ B) : basisCodeValue e B (succ (e ‘ U)) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨W, hW, hCode, hxW⟩ := mem_basisCodeValue.mp hx
    have hVal := succ_inj hCode
    obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function he W hW
    obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function he U hU
    have huv : u = v := (value_eq_of_kpair_mem he hu).symm.trans
      (hVal.trans (value_eq_of_kpair_mem he hv))
    subst v
    exact hi W U u hu hv ▸ hxW
  · intro hx
    exact mem_basisCodeValue.mpr ⟨U, hU, rfl, hx⟩

theorem IsBasisFor.basisCodeValue_open {T e B : V} (hT : IsTopologicalSpace T)
    (hB : IsBasisFor T B) (n : V) : basisCodeValue e B n ∈ Topology.topology T :=
  hT.sUnion_mem (fun _ hU ↦ hB.mem_topology (mem_sep_iff.mp hU).1)

/-- The relation is oriented as (point, parameter), so fixing the second
coordinate gives the represented open subset of the first space. -/
noncomputable def universalOpenCodeRelation (X e B : V) : V :=
  {p ∈ X ×ˢ ((ω : V) ^ (ω : V));
    ∃ n ∈ (ω : V), kpair.π₁ p ∈ basisCodeValue e B ((kpair.π₂ p) ‘ n)}

@[simp] theorem pair_mem_universalOpenCodeRelation {X e B x y : V} :
    ⟨x, y⟩ₖ ∈ universalOpenCodeRelation X e B ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ∃ n ∈ (ω : V), x ∈ basisCodeValue e B (y ‘ n) := by
  simp only [universalOpenCodeRelation, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

noncomputable def relationSection (R X y : V) : V := {x ∈ X; ⟨x, y⟩ₖ ∈ R}

@[simp] theorem mem_relationSection {R X y x : V} :
    x ∈ relationSection R X y ↔ x ∈ X ∧ ⟨x, y⟩ₖ ∈ R := mem_sep_iff

theorem IsBasisFor.universalOpenCode_section_open {T e B y : V}
    (hT : IsTopologicalSpace T) (hB : IsBasisFor T B)
    (hy : y ∈ (ω : V) ^ (ω : V)) :
    relationSection (universalOpenCodeRelation (Topology.space T) e B)
      (Topology.space T) y ∈ Topology.topology T := by
  let K := {U ∈ Topology.topology T; ∃ n ∈ (ω : V), U = basisCodeValue e B (y ‘ n)}
  have hEq : relationSection (universalOpenCodeRelation (Topology.space T) e B)
      (Topology.space T) y = ⋃ˢ K := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, _, n, hn, hxn⟩ :=
        pair_mem_universalOpenCodeRelation.mp (mem_relationSection.mp hx).2
      exact mem_sUnion_iff.mpr ⟨basisCodeValue e B (y ‘ n),
        mem_sep_iff.mpr ⟨hB.basisCodeValue_open hT _, n, hn, rfl⟩, hxn⟩
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
      obtain ⟨hOpen, n, hn, hEq⟩ := mem_sep_iff.mp hU
      have hxX := hT.member_subset_space hOpen x hxU
      exact mem_relationSection.mpr ⟨hxX,
        pair_mem_universalOpenCodeRelation.mpr ⟨hxX, hy, n, hn, hEq ▸ hxU⟩⟩
  rw [hEq]
  exact hT.sUnion_mem (fun _ hU ↦ (mem_sep_iff.mp hU).1)

/-- A canonical parameter for an open set: keep exactly those natural codes
whose decoded basic open lies inside U, and replace all other codes by zero. -/
noncomputable def openSetCodeValue (e B U n : V) : V := by
  classical
  exact if basisCodeValue e B n ⊆ U then n else ∅

instance openSetCodeValue_fixed_definable (e B U : V) :
    ℒₛₑₜ-function₁[V] (openSetCodeValue e B U) := by
  classical
  have hd : ℒₛₑₜ-relation[V] (fun z n ↦
      (basisCodeValue e B n ⊆ U ∧ z = n) ∨
      (¬ basisCodeValue e B n ⊆ U ∧ z = ∅)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = openSetCodeValue e B U (v 1) ↔ _
  dsimp [openSetCodeValue]
  split <;> simp_all

theorem IsBasisFor.exists_universalOpenCode_parameter {T e B U : V}
    (hT : IsTopologicalSpace T) (hB : IsBasisFor T B)
    (he : e ∈ (ω : V) ^ B) (hi : Injective e) (hU : U ∈ Topology.topology T) :
    ∃ y ∈ (ω : V) ^ (ω : V),
      relationSection (universalOpenCodeRelation (Topology.space T) e B)
        (Topology.space T) y = U := by
  classical
  obtain ⟨y, hy, hGraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (ω : V)
    (openSetCodeValue e B U) (openSetCodeValue_fixed_definable e B U) (by
      intro n hn
      dsimp [openSetCodeValue]
      split
      · exact hn
      · exact zero_mem_ω)
  have hv (n : V) (hn : n ∈ (ω : V)) : y ‘ n = openSetCodeValue e B U n :=
    value_eq_of_kpair_mem hy ((hGraph n hn _).mpr rfl)
  refine ⟨y, hy, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_, _, n, hn, hxn⟩ := pair_mem_universalOpenCodeRelation.mp (mem_relationSection.mp hx).2
    rw [hv n hn] at hxn
    dsimp [openSetCodeValue] at hxn
    split at hxn
    · rename_i hSub
      exact hSub x hxn
    · rw [basisCodeValue_zero] at hxn
      exact False.elim (not_mem_empty hxn)
  · intro hx
    obtain ⟨W, hW, hxW, hWU⟩ := hB.exists_subset_of_open hU hx
    have hn : succ (e ‘ W) ∈ (ω : V) :=
      ω_succ_closed (range_subset_of_mem_function he _ (value_mem_range he hW))
    have hDecode := basisCodeValue_eq he hi hW
    have hSub : basisCodeValue e B (succ (e ‘ W)) ⊆ U := hDecode.symm ▸ hWU
    have hCode : y ‘ (succ (e ‘ W)) = succ (e ‘ W) := by
      rw [hv _ hn]
      simp only [openSetCodeValue, hSub, ite_true]
    refine mem_relationSection.mpr ⟨hT.member_subset_space hU x hx,
      pair_mem_universalOpenCodeRelation.mpr ⟨hT.member_subset_space hU x hx, hy,
        succ (e ‘ W), hn, ?_⟩⟩
    rw [hCode, hDecode]
    exact hxW

/-- Uniform section coding of all opens of any second-countable space by
Baire-space parameters. This statement concerns sections, not joint openness. -/
theorem IsSecondCountable.exists_open_section_coding {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, R ⊆ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) ∧
      ∀ U ∈ Topology.topology T, ∃ y ∈ (ω : V) ^ (ω : V),
        relationSection R (Topology.space T) y = U := by
  obtain ⟨B, ⟨e, he, hi⟩, hB⟩ := hSecond.exists_countable_basis
  exact ⟨universalOpenCodeRelation (Topology.space T) e B, sep_subset,
    fun U hU ↦ hB.exists_universalOpenCode_parameter hT he hi hU⟩

/-- All open sets of Baire space are sections of one relation, in ZF. -/
theorem baireSpace_exists_open_section_coding :
    ∃ R : V, R ⊆ ((ω : V) ^ (ω : V)) ×ˢ ((ω : V) ^ (ω : V)) ∧
      ∀ U ∈ Topology.topology (baireSpace : V), ∃ y ∈ (ω : V) ^ (ω : V),
        relationSection R ((ω : V) ^ (ω : V)) y = U := by
  have hSecond : IsSecondCountable (baireSpace : V) := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using
      (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable
  simpa only [space_baireSpace, baireFamily, productSpace_constantDiscreteFamily_omega] using
    hSecond.exists_open_section_coding (baireSpace_isTopologicalSpace (V := V))

end LO.FirstOrder.SetTheory
