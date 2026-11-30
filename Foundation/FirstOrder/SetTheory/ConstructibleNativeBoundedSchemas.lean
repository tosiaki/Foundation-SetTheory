module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedStageReflection
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeSchemaWitnesses
public import Foundation.FirstOrder.SetTheory.ConstructibleClass
public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleGraphs
public import Foundation.FirstOrder.SetTheory.Collection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every definable, possibly partial relation with constructible outputs
and at most one output per input has a common constructible stage bounding
all outputs on a set. The relation itself need not be definable *in* L. -/
theorem exists_constructible_stage_of_functional_relation {X : V} (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (hL : ∀ x ∈ X, ∀ y, R x y → IsConstructible y)
    (hUnique : ∀ x ∈ X, ∀ y z, R x y → R x z → y = z) :
    ∃ α : V, IsOrdinal α ∧ ∀ x ∈ X, ∀ y, R x y → y ∈ constructibleHierarchy α := by
  obtain ⟨B,hB⟩ := collection_of_definable R hR X
  let S := sep B IsConstructible IsConstructible.definable
  obtain ⟨α,hα,hαS⟩ := exists_constructibleHierarchy_stage_of_subset (X := S)
    (fun _ hy ↦ (mem_sep_iff.mp hy).2)
  refine ⟨α,hα,fun x hx y hy ↦ ?_⟩
  obtain ⟨z,hz,hRz⟩ := hB x hx ⟨y,hy⟩
  obtain rfl := hUnique x hx z y hRz hy
  exact hαS z (mem_sep_iff.mpr ⟨hz,hL x hx z hRz⟩)

private theorem stage_for_parameters {X ε : V} (hX : IsConstructible X)
    (hεL : ∀ z ∈ range ε, IsConstructible z) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleHierarchy α ∧ range ε ⊆ constructibleHierarchy α := by
  obtain ⟨α,hα,h⟩ := exists_constructibleHierarchy_stage_of_subset (X := insert X (range ε)) (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzr
    · exact hX
    · exact hεL z hzr)
  exact ⟨α,hα,h X (mem_insert.mpr (.inl rfl)),fun z hz ↦ h z (mem_insert.mpr (.inr hz))⟩

/-- Separation in L for the uniform native bounded truth predicate. Only
the values of the free assignment have to belong to L, not its graph. -/
theorem exists_constructible_native_bounded_separation {X ε p : V}
    (hX : IsConstructible X) (hε : ε ∈ range ε ^ (ω : V))
    (hεL : ∀ z ∈ range ε, IsConstructible z) (hp : IsInternalBoundedFormula (ω : V) (1 : V) p) :
    ∃ Y : V, IsConstructible Y ∧ ∀ z : V, z ∈ Y ↔
      z ∈ X ∧ InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![z]) p := by
  obtain ⟨α,hα,hXA,hεA⟩ := stage_for_parameters hX hεL
  let A := constructibleHierarchy α
  have ht : IsTransitive A := constructibleHierarchy_isTransitive hα
  have hε' := mem_function_of_mem_function_of_subset hε hεA
  obtain ⟨Y,hY,hYspec⟩ := exists_constructibleHierarchy_succ_native_separation hα hXA hp.formula hε'
  refine ⟨Y,isConstructible_of_mem_constructibleHierarchy hα.succ hY,fun z ↦ ?_⟩
  rw [hYspec]
  apply and_congr_right
  intro hz
  have hs : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A :=
    Fin.forall_fin_succ.mpr ⟨ht.transitive X hXA z hz,fun i ↦ i.elim0⟩
  rw [hp.boundedTruth_iff_eval ht hε' (quoteNativeTuple_valid _ hs),
    quoteNativeTuple_eq_quoteInternalAssignment _ hs]

/-- Range/Replacement in L for native Δ₀ bodies of unrestricted depth.
Partial functions are allowed. Ambient Collection bounds actual constructible
outputs, before the separated range is formed in a successor L stage. -/
theorem exists_constructible_native_bounded_range {X ε p : V}
    (hX : IsConstructible X) (hε : ε ∈ range ε ^ (ω : V)) (hεL : ∀ z ∈ range ε, IsConstructible z)
    (hp : IsInternalBoundedFormula (ω : V) (2 : V) p)
    (hUnique : ∀ x ∈ X, ∀ y z : V, IsConstructible y → IsConstructible z →
      InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x,y]) p →
      InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x,z]) p → y = z) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V, y ∈ Y ↔ IsConstructible y ∧
      ∃ x ∈ X, InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x,y]) p := by
  let R (x y : V) : Prop := IsConstructible y ∧
    InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x,y]) p
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    apply Language.Definable.and
    · exact Language.DefinablePred.comp (Language.DefinableFunction.projection 1)
    · refine Language.DefinableRel₄.comp (P := InternalSetBoundedTruth) (.const (ω : V)) (.const ε)
        ?_ (.const p)
      exact quoteNativeTuple_function_definable _ (fun i ↦ Fin.cases (.projection 0)
        (fun j ↦ Fin.cases (.projection 1) (fun k ↦ k.elim0) j) i)
  obtain ⟨β,hβ,hOut⟩ := exists_constructible_stage_of_functional_relation R hR
    (fun _ _ _ hy ↦ hy.1) (fun x hx y z hy hz ↦ hUnique x hx y z hy.1 hz.1 hy.2 hz.2)
  obtain ⟨α,hα,hXA,hεA⟩ := stage_for_parameters hX hεL
  let δ := ordinalMax α β
  let A := constructibleHierarchy δ
  have hδ : IsOrdinal δ := ordinalMax_isOrdinal hα hβ
  have hαδ := constructibleHierarchy_mono hα hδ (subset_union_left α β)
  have hβδ := constructibleHierarchy_mono hβ hδ (subset_union_right α β)
  have hXδ := hαδ X hXA
  have ht : IsTransitive A := constructibleHierarchy_isTransitive hδ
  have hε' := mem_function_of_mem_function_of_subset hε (subset_trans hεA hαδ)
  obtain ⟨Y,hY,hYspec⟩ := exists_constructibleHierarchy_succ_native_range hδ hXδ hp.formula hε'
  have heq {x y : V} (hx : x ∈ X) (hy : y ∈ A) :
      InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x,y]) p ↔
        InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p := by
    have hs : ∀ i : Fin 2, (![x,y] : Fin 2 → V) i ∈ A :=
      Fin.forall_fin_succ.mpr ⟨ht.transitive X hXδ x hx,Fin.forall_fin_succ.mpr ⟨hy,fun i ↦ i.elim0⟩⟩
    rw [hp.boundedTruth_iff_eval ht hε' (quoteNativeTuple_valid _ hs),
      quoteNativeTuple_eq_quoteInternalAssignment _ hs]
  refine ⟨Y,isConstructible_of_mem_constructibleHierarchy hδ.succ hY,fun y ↦ ?_⟩
  rw [hYspec]
  constructor
  · rintro ⟨hy,x,hx,h⟩
    exact ⟨isConstructible_of_mem_constructibleHierarchy hδ hy,x,hx,(heq hx hy).mpr h⟩
  · rintro ⟨hy,x,hx,h⟩
    have hyA := hβδ y (hOut x hx y ⟨hy,h⟩)
    exact ⟨hyA,x,hx,(heq hx hyA).mp h⟩

end LO.FirstOrder.SetTheory
