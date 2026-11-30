module

public import Foundation.FirstOrder.SetTheory.ConstructibleSeparation
public import Foundation.FirstOrder.SetTheory.ClassEvaluationSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Fixed-formula Replacement in L with an arbitrary actual finite
tuple of constructible parameters. Ambient Replacement first collects
the native graph; stage bounding and constructible Separation then put
its image into L. Uniqueness is needed only on the specified domain X. -/
theorem exists_constructible_replacement {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsConstructible (e i)) {X : V} (hX : IsConstructible X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsConstructible y ∧
      evalInClass IsConstructible (x :> y :> e) φ) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V,
      y ∈ Y ↔ IsConstructible y ∧ ∃ x ∈ X,
        evalInClass IsConstructible (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsConstructible y ∧
    evalInClass IsConstructible (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass IsConstructible (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable IsConstructible IsConstructible.definable φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨f,hf,hDomain,hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hUnique
  letI := hf
  have hRangeSpec (y : V) : y ∈ range f ↔ IsConstructible y ∧
      ∃ x ∈ X, evalInClass IsConstructible (x :> y :> e) φ := by
    constructor
    · intro hy
      obtain ⟨x,hxy⟩ := mem_range_iff.mp hy
      have hx : x ∈ X := by
        rw [← hDomain]
        exact mem_domain_of_kpair_mem hxy
      have hRxy := (hGraph x hx y).mp hxy
      exact ⟨hRxy.1,x,hx,hRxy.2⟩
    · rintro ⟨hy,x,hx,hφ⟩
      exact mem_range_iff.mpr ⟨x,(hGraph x hx y).mpr ⟨hy,hφ⟩⟩
  obtain ⟨α,hα,hBound⟩ := exists_constructibleHierarchy_stage_of_subset
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y,hYConstructible,hY⟩ := exists_constructible_separation
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he)
    (isConstructible_constructibleHierarchy hα)
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyStage,hyImage⟩ := (hY y).mp hy
      have hyConstructible := isConstructible_of_mem_constructibleHierarchy hα hyStage
      obtain ⟨x,_hxConstructible,hxX,hφ⟩ :=
        (evalInClass_relationalImageFormula (constructibleClass (V := V))
          φ X e hX he y hyConstructible).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyConstructible,x,hxX,hφ⟩
    · intro hy
      obtain ⟨hyConstructible,x,hxX,hφ⟩ := (hRangeSpec y).mp hy
      apply (hY y).mpr
      exact ⟨hBound y hy,
        (evalInClass_relationalImageFormula (constructibleClass (V := V))
          φ X e hX he y hyConstructible).mpr ⟨x,hX.mem hxX,hxX,hφ⟩⟩
  exact ⟨range f,hEq ▸ hYConstructible,hRangeSpec⟩

/-- The class-quantified form used by the Replacement schema of the
induced constructible membership structure. The constructibility guard
on the output is explicit rather than applied to arbitrary ambient y. -/
theorem exists_constructible_replacement_on_class {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsConstructible (e i)) {X : V} (hX : IsConstructible X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsConstructible y ∧
      evalInClass IsConstructible (x :> y :> e) φ) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V, IsConstructible y →
      (y ∈ Y ↔ ∃ x ∈ X, evalInClass IsConstructible (x :> y :> e) φ) := by
  obtain ⟨Y,hY,hSpec⟩ := exists_constructible_replacement φ e he hX hUnique
  exact ⟨Y,hY,fun y hy ↦ by simpa only [hy,true_and] using hSpec y⟩

end LO.FirstOrder.SetTheory
