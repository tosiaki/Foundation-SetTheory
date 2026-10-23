module

public import Foundation.FirstOrder.SetTheory.LimitRankModel
public import Foundation.FirstOrder.SetTheory.RegularCardinalBounding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local instance replacementModelElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

/-- Ambient Replacement applied to one fixed relativized formula supplies
its native graph. If native images of members stay in the transitive
carrier, that carrier satisfies the corresponding Replacement instance.
No uniform internal truth predicate or internal choice is used. -/
theorem setModelsReplacement_of_transitive_image_closure {A : V}
    (hA : IsTransitive A) (hNonempty : IsNonempty A)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A)
    (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    setModelsSentence A (Axiom.replacementSchema φ) := by
  let M := {x : V // x ∈ A}
  letI : Nonempty M := by
    obtain ⟨x, hx⟩ := hNonempty
    exact ⟨⟨x, hx⟩⟩
  apply (setModelsSentence_iff_subtype A _).mpr
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  have hBridge (x y : M) :
      P ε x y ↔ evalInSet A ![x.val, y.val] (Subtype.val ∘ ε) φ := by
    have hComp : Subtype.val ∘ (![x, y] : Fin 2 → M) = ![x.val, y.val] := by
      funext i
      exact Fin.cases rfl (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl) i
    simpa only [hComp] using (evalInSet_iff_subtype A φ ![x, y] ε)
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInSet A ![x, y] (Subtype.val ∘ ε) φ) := by
    apply (evalInSet_definable A (Subtype.val ∘ ε) φ).of_iff
    intro w
    have hVec : ![w 0, w 1] = w := by
      funext i
      exact Fin.cases rfl (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl) i
    change evalInSet A ![w 0, w 1] (Subtype.val ∘ ε) φ ↔
      evalInSet A w (Subtype.val ∘ ε) φ
    rw [hVec]
  let R (x y : V) : Prop := y ∈ A ∧ evalInSet A ![x, y] (Subtype.val ∘ ε) φ
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    apply Language.Definable.and
    · definability
    · exact hEval
  have hRUnique : ∀ x ∈ X.val, ∃! y : V, R x y := by
    intro x hx
    let xM : M := ⟨x, hA.transitive _ X.property _ hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hzA, hz⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hzA⟩ ((hBridge xM ⟨z, hzA⟩).mpr hz))
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X.val R hR hRUnique
  letI := hf
  have hRange : range f ⊆ A := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    have hx : x ∈ X.val := by
      rw [← hDomain]
      exact mem_domain_of_kpair_mem hxy
    exact ((hGraph x hx y).mp hxy).1
  have hfA : f ∈ A ^ X.val := by
    simpa only [hDomain] using
      mem_function_of_mem_function_of_subset (IsFunction.mem_function f) hRange
  refine ⟨⟨range f, hImage _ X.property f hfA⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    have hx : x ∈ X.val := by
      rw [← hDomain]
      exact mem_domain_of_kpair_mem hxy
    let xM : M := ⟨x, hA.transitive _ X.property _ hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr ((hGraph x hx y.val).mp hxy).2⟩
  · rintro ⟨x, hx, hP⟩
    exact mem_range_iff.mpr ⟨x.val,
      (hGraph x.val hx y.val).mpr ⟨y.property, (hBridge x y).mp hP⟩⟩

/-- A transitive Zermelo model closed under native images of its members
is a ZF model. Image closure is an explicit hypothesis, not inferred from
mere limit-stage closure or from a hidden choice principle. -/
theorem setModelsZF_of_transitive_image_closure {A : V}
    (hA : IsTransitive A) (hNonempty : IsNonempty A) (hZ : setModelsTheory A 𝗭)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A) : setModelsTheory A 𝗭𝗙 := by
  intro σ hσ
  cases hσ with
  | axiom_of_equality σ hσ => exact hZ σ (Zermelo.axiom_of_equality σ hσ)
  | axiom_of_empty_set => exact hZ _ Zermelo.axiom_of_empty_set
  | axiom_of_extentionality => exact hZ _ Zermelo.axiom_of_extentionality
  | axiom_of_pairing => exact hZ _ Zermelo.axiom_of_pairing
  | axiom_of_union => exact hZ _ Zermelo.axiom_of_union
  | axiom_of_power_set => exact hZ _ Zermelo.axiom_of_power_set
  | axiom_of_infinity => exact hZ _ Zermelo.axiom_of_infinity
  | axiom_of_foundation => exact hZ _ Zermelo.axiom_of_foundation
  | axiom_of_separation φ => exact hZ _ (Zermelo.axiom_of_separation φ)
  | axiom_of_replacement φ =>
    exact setModelsReplacement_of_transitive_image_closure hA hNonempty hImage φ

/-- A limit stage above omega is a ZF model provided native images of its
members remain in the stage. The missing bounded-rank hypothesis is
explicit, so this does not assert that arbitrary limit stages model ZF. -/
theorem IsLimitOrdinal.setModelsZF_cumulativeHierarchy_of_image_closure {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ)
    (hImage : ∀ X ∈ cumulativeHierarchy κ,
      ∀ f ∈ (cumulativeHierarchy κ) ^ X, range f ∈ cumulativeHierarchy κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 :=
  setModelsZF_of_transitive_image_closure hκ.transitive_cumulativeHierarchy
    hκ.nonempty_cumulativeHierarchy (hκ.setModelsZermelo_cumulativeHierarchy hω) hImage

/-- A small native family of members of a regular limit stage has its
range in that stage. Regularity bounds the ranks of the values; subset
closure then puts the range inside one earlier hierarchy stage. -/
theorem IsRegular.range_mem_cumulativeHierarchy_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ) (hX : X <# κ)
    (hf : f ∈ (cumulativeHierarchy κ) ^ X) :
    range f ∈ cumulativeHierarchy κ := by
  obtain ⟨r, hr, hGraph⟩ := graph_exists_mem_function_of_definableFunction X κ
    (fun x ↦ rank (f ‘ x)) (by definability) (by
      intro x hx
      exact rank_mem_of_mem_cumulativeHierarchy hκ.1
        (range_subset_of_mem_function hf _ (value_mem_range hf hx)))
  obtain ⟨α, hα, hBound⟩ := hreg.bounded_range_of_cardLT hκ hX hr
  apply hκ.mem_cumulativeHierarchy_of_subset (cumulativeHierarchy_mem_of_mem hκ.1 hα)
  intro y hy
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  have hx : x ∈ X := (mem_of_mem_functions hf hxy).1
  have hValue : f ‘ x = y := value_eq_of_kpair_mem hf hxy
  apply (mem_cumulativeHierarchy_iff_rank_lt (hκ.1.of_mem hα)).mpr
  exact hBound _ (mem_range_iff.mpr ⟨x, (hGraph x hx (rank y)).mpr (by rw [hValue])⟩)

/-- A regular limit rank stage above omega models ZF when every one of
its members is smaller than the cutoff. The smallness hypothesis is
explicit; neither inaccessibility nor choice is silently assumed. -/
theorem IsLimitOrdinal.setModelsZF_cumulativeHierarchy_of_regular_small_members {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) (hreg : IsRegular κ)
    (hSmall : ∀ X ∈ cumulativeHierarchy κ, X <# κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 := by
  apply hκ.setModelsZF_cumulativeHierarchy_of_image_closure hω
  intro X hX f hf
  exact hreg.range_mem_cumulativeHierarchy_of_cardLT hκ (hSmall X hX) hf

end LO.FirstOrder.SetTheory
