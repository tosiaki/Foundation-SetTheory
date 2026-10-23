module

public import Foundation.FirstOrder.SetTheory.LimitRankModel
public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

local instance choiceModelElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

/-- Ambient choice transfers to a transitive set closed under unions and
subsets of its members. The chosen set is clipped to the union of the
family, so no unbounded choice witness is required inside the set. This
also covers an empty carrier, using relativized sentence evaluation. -/
theorem setModelsChoice_of_transitive_closure (hAC : HasChoice V) {A : V}
    (hA : IsTransitive A) (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A)
    (hSubset : ∀ x ∈ A, ∀ y : V, y ⊆ x → y ∈ A) :
    setModelsSentence A Axiom.choice := by
  let M := {x : V // x ∈ A}
  have hEval : Semiformula.Evalm M ![] Empty.elim Axiom.choice := by
    suffices ∀ H : M,
        (∀ X : M, X ∈ H → ∃ z : M, z ∈ X) ∧
        (∀ X : M, X ∈ H → ∀ Y : M, Y ∈ H →
          (∃ z : M, z ∈ X ∧ z ∈ Y) → X = Y) →
        ∃ C : M, ∀ X : M, X ∈ H → ∃! z : M, z ∈ C ∧ z ∈ X by
      simpa [M, Axiom.choice, isNonempty_def] using this
    intro H hH
    have hNonempty : ∀ X ∈ H.val, IsNonempty X := by
      intro X hX
      obtain ⟨z, hz⟩ := hH.1 ⟨X, hA.transitive _ H.property _ hX⟩ hX
      exact ⟨z.val, hz⟩
    have hDisjoint : ∀ X ∈ H.val, ∀ Y ∈ H.val,
        (∃ z : V, z ∈ X ∧ z ∈ Y) → X = Y := by
      intro X hX Y hY hz
      obtain ⟨z, hzX, hzY⟩ := hz
      have hXA := hA.transitive _ H.property _ hX
      have hYA := hA.transitive _ H.property _ hY
      exact congrArg Subtype.val (hH.2 ⟨X, hXA⟩ hX ⟨Y, hYA⟩ hY
        ⟨⟨z, hA.transitive _ hXA _ hzX⟩, hzX, hzY⟩)
    obtain ⟨C, hC⟩ := hAC H.val ⟨hNonempty, hDisjoint⟩
    let C' := C ∩ ⋃ˢ H.val
    have hC'A : C' ∈ A := hSubset _ (hUnion _ H.property) C'
      (fun z hz ↦ (mem_inter_iff.mp hz).2)
    refine ⟨⟨C', hC'A⟩, ?_⟩
    intro X hX
    obtain ⟨z, hz, hUnique⟩ := hC X.val hX
    refine ⟨⟨z, hA.transitive _ X.property _ hz.2⟩, ?_, ?_⟩
    · exact ⟨mem_inter_iff.mpr ⟨hz.1, mem_sUnion_iff.mpr ⟨X.val, hX, hz.2⟩⟩, hz.2⟩
    · intro w hw
      apply Subtype.ext
      exact hUnique w.val ⟨(mem_inter_iff.mp hw.1).1, hw.2⟩
  simpa only [setModelsSentence, Matrix.empty_eq, Empty.eq_elim] using
    (evalInSet_iff_subtype A Axiom.choice ![] Empty.elim).mp hEval

/-- Theory form of the choice-transfer theorem, with no model instance
installed on the induced subtype. -/
theorem setModelsAC_of_transitive_closure (hAC : HasChoice V) {A : V}
    (hA : IsTransitive A) (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A)
    (hSubset : ∀ x ∈ A, ∀ y : V, y ⊆ x → y ∈ A) :
    setModelsTheory A 𝗔𝗖 := by
  intro σ hσ
  have hσ' : σ = Axiom.choice := by simpa only [AxiomOfChoice, Set.mem_singleton_iff] using hσ
  subst σ
  exact setModelsChoice_of_transitive_closure hAC hA hUnion hSubset

/-- Zermelo closure together with explicit ambient choice gives ZC, not
ZFC: no Replacement conclusion is asserted. -/
theorem setModelsZermeloChoice_of_transitive_closure (hAC : HasChoice V) {A : V}
    (hA : IsTransitive A) (hEmpty : (∅ : V) ∈ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A) (hPower : ∀ x ∈ A, ℘ x ∈ A)
    (hOmega : (ω : V) ∈ A) : setModelsTheory A 𝗭𝗖 := by
  have hZ := setModelsZermelo_of_transitive_closure hA hEmpty hPair hUnion hPower hOmega
  have hAC' := setModelsAC_of_transitive_closure hAC hA hUnion
    (fun x hx y hy ↦ hA.transitive _ (hPower x hx) _ (mem_power_iff.mpr hy))
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hZ σ hσ
  · exact hAC' σ hσ

variable [V ⊧ₘ* 𝗭𝗙]

/-- Explicit ambient choice transfers to every ordinal rank stage, since
union and subset closure do not require a limit ordinal. -/
theorem IsOrdinal.setModelsAC_cumulativeHierarchy {κ : V}
    (hκ : IsOrdinal κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗔𝗖 := by
  apply setModelsAC_of_transitive_closure hAC (cumulativeHierarchy_isTransitive hκ)
  · exact fun x hx ↦ hκ.sUnion_mem_cumulativeHierarchy hx
  · exact fun x hx y hy ↦ hκ.mem_cumulativeHierarchy_of_subset hx hy

/-- Limit-stage specialization of ordinal-stage choice transfer. -/
theorem IsLimitOrdinal.setModelsAC_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗔𝗖 := hκ.1.setModelsAC_cumulativeHierarchy hAC

/-- A limit rank stage above omega satisfies Zermelo set theory with
choice when ambient choice is supplied. No Replacement is claimed. -/
theorem IsLimitOrdinal.setModelsZermeloChoice_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗖 := by
  apply setModelsZermeloChoice_of_transitive_closure hAC hκ.transitive_cumulativeHierarchy
    hκ.empty_mem_cumulativeHierarchy
  · exact fun x hx y hy ↦ hκ.doubleton_mem_cumulativeHierarchy hx hy
  · exact fun x hx ↦ hκ.sUnion_mem_cumulativeHierarchy hx
  · exact fun x hx ↦ hκ.power_mem_cumulativeHierarchy hx
  · exact hκ.omega_mem_cumulativeHierarchy hω

end LO.FirstOrder.SetTheory
