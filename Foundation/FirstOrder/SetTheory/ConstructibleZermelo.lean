module

public import Foundation.FirstOrder.SetTheory.ConstructibleOperations
public import Foundation.FirstOrder.SetTheory.ConstructiblePowerSet
public import Foundation.FirstOrder.SetTheory.ConstructibleSeparation
public import Foundation.FirstOrder.SetTheory.FormulaParameterCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The full external Separation schema, including every assignment to
the free names of the formula. Only its finitely many occurring names
are captured; no native proper-class satisfaction predicate is used. -/
theorem constructible_modelsSeparation (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    (Constructible V) ⊧ₘ Axiom.separationSchema φ := by
  let M := Constructible V
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M,models_iff,Axiom.separationSchema,Matrix.constant_eq_singleton,P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass IsConstructible (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![z] ε
    have hClass := constructible_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons,Matrix.appendr_nil,Matrix.comp_vecCons'',p,P] using
      hCapture.symm.trans hClass
  obtain ⟨Y,hY,hMem⟩ := exists_constructible_separation
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y,hY⟩,?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

/-- All Zermelo axioms hold in the constructible class with its actual
induced membership structure. Its power-set witness is relative to L,
not the ambient power set. The ambient theory here is ZF, without AC. -/
theorem constructible_modelsZermelo : (Constructible V) ⊧ₘ* 𝗭 := by
  let M := Constructible V
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff constructibleClass_isTransitive x y
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M,models_iff,Axiom.empty] using this
    exact ⟨⟨∅,isConstructible_empty⟩,fun y hy ↦ not_mem_empty (x := y.val) hy⟩
  | axiom_of_extentionality =>
    suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
      simpa [M,models_iff,Axiom.extentionality] using this
    intro x y
    constructor
    · rintro rfl
      exact fun _ ↦ Iff.rfl
    · intro h
      apply Subtype.ext
      exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
        ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
  | axiom_of_pairing =>
    suffices ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y by
      simpa [M,models_iff,Axiom.pairing] using this
    intro x y
    refine ⟨⟨doubleton x.val y.val,x.property.doubleton y.property⟩,?_⟩
    intro w
    change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
    rw [mem_doubleton_iff]
    exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
  | axiom_of_union =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
      simpa [M,models_iff,Axiom.union] using this
    intro x
    refine ⟨⟨⋃ˢ x.val,x.property.sUnion⟩,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨w,hwx,hzw⟩ := mem_sUnion_iff.mp hz
      exact ⟨⟨w,x.property.mem hwx⟩,hwx,hzw⟩
    · rintro ⟨w,hwx,hzw⟩
      exact mem_sUnion_iff.mpr ⟨w.val,hwx,hzw⟩
  | axiom_of_power_set =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
      simpa [M,models_iff,Axiom.power,isSubsetOf,subset_def] using this
    intro x
    refine ⟨⟨constructiblePower x.val,x.property.constructiblePower⟩,?_⟩
    intro z
    exact (mem_constructiblePower_iff_of_constructible z.property).trans (hSub z x).symm
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M,models_iff,Axiom.infinity,val_isSucc_iff,IsEmpty] using this
    refine ⟨⟨ω,isConstructible_omega⟩,?_,?_⟩
    · intro e he
      have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
        intro z hz
        exact False.elim (he ⟨z,e.property.mem hz⟩ hz))
      change e.val ∈ (ω : V)
      simpa only [heZero,zero_def] using (zero_mem_ω (V := V))
    · intro x hx x' hSucc
      have hSuccVal : x'.val = succ x.val := by
        ext z
        constructor
        · intro hz
          rcases (hSucc ⟨z,x'.property.mem hz⟩).mp hz with he | hz
          · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
          · exact mem_succ_iff.mpr (Or.inr hz)
        · intro hz
          rcases mem_succ_iff.mp hz with he | hz
          · subst z
            exact (hSucc x).mpr (Or.inl rfl)
          · exact (hSucc ⟨z,x.property.mem hz⟩).mpr (Or.inr hz)
      change x'.val ∈ (ω : V)
      rw [hSuccVal]
      exact ω_succ_closed hx
  | axiom_of_foundation =>
    suffices ∀ x : M, (∃ z : M, z ∈ x) →
        ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
      simpa [M,models_iff,Axiom.foundation,isNonempty_def] using this
    intro x hx
    letI : IsNonempty x.val := ⟨by obtain ⟨z,hz⟩ := hx; exact ⟨z.val,hz⟩⟩
    obtain ⟨y,hyx,hMin⟩ := foundation x.val
    exact ⟨⟨y,x.property.mem hyx⟩,hyx,fun z hz ↦ hMin z.val hz⟩
  | axiom_of_separation φ => exact constructible_modelsSeparation φ

end LO.FirstOrder.SetTheory
