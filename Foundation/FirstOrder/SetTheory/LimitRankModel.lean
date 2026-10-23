module

public import Foundation.FirstOrder.SetTheory.SetModelSemantics
public import Foundation.FirstOrder.SetTheory.RankStageClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local instance rankModelElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A transitive internal set closed under the Zermelo operations satisfies
Zermelo set theory. Subset closure follows from transitivity and power-set
closure. Separation is checked
one fixed formula at a time. No Replacement or choice claim is made. -/
theorem setModelsZermelo_of_transitive_closure {A : V} (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A) (hPower : ∀ x ∈ A, ℘ x ∈ A)
    (hOmega : (ω : V) ∈ A) : setModelsTheory A 𝗭 := by
  have hSubset : ∀ x ∈ A, ∀ y : V, y ⊆ x → y ∈ A :=
    fun x hx y hy ↦ hA.transitive _ (hPower x hx) _ (mem_power_iff.mpr hy)
  let M := {x : V // x ∈ A}
  letI : Nonempty M := ⟨⟨∅, hEmpty⟩⟩
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val := by
    constructor
    · intro h z hz
      exact h ⟨z, hA.transitive _ x.property _ hz⟩ hz
    · intro h z hz
      exact h z.val hz
  apply (setModelsTheory_iff_subtype A 𝗭).mpr
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, Axiom.empty] using this
    exact ⟨⟨∅, hEmpty⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
  | axiom_of_extentionality =>
    suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
      simpa [M, models_iff, Axiom.extentionality] using this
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
      simpa [M, models_iff, Axiom.pairing] using this
    intro x y
    refine ⟨⟨doubleton x.val y.val, hPair _ x.property _ y.property⟩, ?_⟩
    intro w
    change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
    rw [mem_doubleton_iff]
    exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
  | axiom_of_union =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
      simpa [M, models_iff, Axiom.union] using this
    intro x
    refine ⟨⟨⋃ˢ x.val, hUnion _ x.property⟩, ?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
      exact ⟨⟨w, hA.transitive _ x.property _ hwx⟩, hwx, hzw⟩
    · rintro ⟨w, hwx, hzw⟩
      exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
  | axiom_of_power_set =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
      simpa [M, models_iff, Axiom.power, isSubsetOf, subset_def] using this
    intro x
    refine ⟨⟨℘ x.val, hPower _ x.property⟩, ?_⟩
    intro z
    change z.val ∈ ℘ x.val ↔ z ⊆ x
    rw [mem_power_iff, hSub z x]
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M, models_iff, Axiom.infinity, val_isSucc_iff, IsEmpty] using this
    refine ⟨⟨ω, hOmega⟩, ?_, ?_⟩
    · intro e he
      have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
        intro z hz
        exact False.elim (he ⟨z, hA.transitive _ e.property _ hz⟩ hz))
      change e.val ∈ (ω : V)
      simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
    · intro x hx x' hSucc
      have hSuccVal : x'.val = succ x.val := by
        ext z
        constructor
        · intro hz
          have hzA := hA.transitive _ x'.property _ hz
          rcases (hSucc ⟨z, hzA⟩).mp hz with he | hz
          · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
          · exact mem_succ_iff.mpr (Or.inr hz)
        · intro hz
          rcases mem_succ_iff.mp hz with he | hz
          · subst z
            exact (hSucc x).mpr (Or.inl rfl)
          · exact (hSucc ⟨z, hA.transitive _ x.property _ hz⟩).mpr (Or.inr hz)
      change x'.val ∈ (ω : V)
      rw [hSuccVal]
      exact ω_succ_closed hx
  | axiom_of_foundation =>
    suffices ∀ x : M, (∃ z : M, z ∈ x) → ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
      simpa [M, models_iff, Axiom.foundation, isNonempty_def] using this
    intro x hx
    letI : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
    obtain ⟨y, hyx, hMin⟩ := foundation x.val
    exact ⟨⟨y, hA.transitive _ x.property _ hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  | axiom_of_separation φ =>
    let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
    suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
        ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
      simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
    intro ε X
    obtain ⟨Y, hY⟩ := exists_setFormulaTruthSet A X.val (Subtype.val ∘ ε) φ
    have hYA : Y ∈ A := hSubset _ X.property Y (fun z hz ↦ (hY z).mp hz |>.1)
    refine ⟨⟨Y, hYA⟩, ?_⟩
    intro z
    change z.val ∈ Y ↔ z.val ∈ X.val ∧ Semiformula.Evalm M ![z] ε φ
    rw [hY z.val]
    apply and_congr Iff.rfl
    simpa only [Matrix.comp₁] using (evalInSet_iff_subtype A φ ![z] ε).symm

/-- Every limit rank stage strictly above omega is a model of Zermelo set
theory. The conclusion deliberately excludes Replacement, hence ZF. -/
theorem IsLimitOrdinal.setModelsZermelo_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭 := by
  apply setModelsZermelo_of_transitive_closure hκ.transitive_cumulativeHierarchy
    hκ.empty_mem_cumulativeHierarchy
  · exact fun x hx y hy ↦ hκ.doubleton_mem_cumulativeHierarchy hx hy
  · exact fun x hx ↦ hκ.sUnion_mem_cumulativeHierarchy hx
  · exact fun x hx ↦ hκ.power_mem_cumulativeHierarchy hx
  · exact hκ.omega_mem_cumulativeHierarchy hω

end LO.FirstOrder.SetTheory
