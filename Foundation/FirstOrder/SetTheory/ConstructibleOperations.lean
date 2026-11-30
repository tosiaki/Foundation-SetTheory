module

public import Foundation.FirstOrder.SetTheory.ConstructibleClass

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pairing is admitted by its fixed quantifier-free definition at a
stage containing the two parameters. No closure under arbitrary subsets
of that stage is used. -/
theorem IsConstructible.doubleton {x y : V}
    (hx : IsConstructible x) (hy : IsConstructible y) :
    IsConstructible (SetTheory.doubleton x y) := by
  obtain ⟨α,hα,h⟩ := exists_constructibleHierarchy_stage_of_finite ![x,y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  have hDef : SetTheory.doubleton x y ∈ definablePowerSet (constructibleHierarchy α) := by
    apply mem_definablePowerSet_of_evalInSet
      ((.rel Language.Eq.eq ![#0,#1]) ⋎ (.rel Language.Eq.eq ![#0,#2]) :
        Semisentence ℒₛₑₜ 3) ![x,y] h
    · intro z hz
      rcases mem_doubleton_iff.mp hz with rfl | rfl
      · exact h 0
      · exact h 1
    · intro z _hz
      rw [evalInSet_or_iff,evalInSet_rel_iff,evalInSet_rel_iff]
      exact mem_doubleton_iff
  refine ⟨succ α,hα.succ,?_⟩
  rwa [constructibleHierarchy_succ hα]

theorem IsConstructible.singleton {x : V} (hx : IsConstructible x) :
    IsConstructible (SetTheory.singleton x) := hx.doubleton hx

/-- Union is defined at any transitive stage containing its parameter;
every witness in that parameter already belongs to the stage. -/
theorem IsConstructible.sUnion {x : V} (hx : IsConstructible x) :
    IsConstructible (⋃ˢ x) := by
  obtain ⟨α,hα,hxα⟩ := hx
  have hTrans := constructibleHierarchy_isTransitive hα
  have hDef : ⋃ˢ x ∈ definablePowerSet (constructibleHierarchy α) := by
    apply mem_definablePowerSet_of_evalInSet
      (∃⁰ ((.rel Language.Set.Rel.mem ![#0,#2]) ⋏
        (.rel Language.Set.Rel.mem ![#1,#0])) : Semisentence ℒₛₑₜ 2)
      ![x] (fun i ↦ Fin.cases hxα (fun j ↦ Fin.elim0 j) i)
    · intro z hz
      obtain ⟨w,hw,hz⟩ := mem_sUnion_iff.mp hz
      exact hTrans.transitive w (hTrans.transitive x hxα w hw) z hz
    · intro z _hz
      simp only [evalInSet_exs_iff,evalInSet_and_iff,evalInSet_rel_iff]
      change z ∈ ⋃ˢ x ↔ ∃ w ∈ constructibleHierarchy α, w ∈ x ∧ z ∈ w
      constructor
      · intro hz
        obtain ⟨w,hw,hz⟩ := mem_sUnion_iff.mp hz
        exact ⟨w,hTrans.transitive x hxα w hw,hw,hz⟩
      · rintro ⟨w,_hwα,hw,hz⟩
        exact mem_sUnion_iff.mpr ⟨w,hw,hz⟩
  refine ⟨succ α,hα.succ,?_⟩
  rwa [constructibleHierarchy_succ hα]

end LO.FirstOrder.SetTheory
