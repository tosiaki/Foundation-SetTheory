module

public import Foundation.FirstOrder.SetTheory.ElementaryCollapseOrdinals
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.ConstructibleLocalDef

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An elementary collapse preserves actual ambient truth of every fixed
membership-bounded formula. Neither the original transitive carrier nor
the collapse is required to satisfy ZF. -/
theorem IsInternalSetElementarySubset.collapse_membershipBounded_iff
    {X T : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ X) :
    Semiformula.Evalm V e Empty.elim φ ↔
      Semiformula.Evalm V (setMembershipCollapseMap X ∘ e) Empty.elim φ := by
  have hIso := hX.collapse_isClassMembershipIso hT
  have hLeft := hφ.evalInSet_iff (fun a ha b hb ↦ hT.transitive a ha b hb)
    e Empty.elim (fun i ↦ hX.1 _ (he i)) (fun i ↦ nomatch i)
  have hRight := hφ.evalInSet_iff
    (fun a ha b hb ↦ (setMembershipCollapse_isTransitive X).transitive a ha b hb)
    (setMembershipCollapseMap X ∘ e) Empty.elim
    (fun i ↦ hIso.mapsTo _ (he i)) (fun i ↦ nomatch i)
  exact hLeft.symm.trans ((hX.collapse_evalInSet_iff hT φ e he).trans hRight)

/-- Transitivity of a member is preserved and reflected by an elementary
collapse, through the existing literal bounded transitivity formula. -/
theorem IsInternalSetElementarySubset.collapseMap_isTransitive_iff
    {X T A : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hA : A ∈ X) :
    IsTransitive (setMembershipCollapseMap X A) ↔ IsTransitive A := by
  have h := hX.collapse_membershipBounded_iff hT isTransitive_membershipBounded
    ![A] (fun i ↦ Fin.cases hA (fun j ↦ Fin.elim0 j) i)
  have hVec : setMembershipCollapseMap X ∘ ![A] = ![setMembershipCollapseMap X A] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hVec] at h
  simpa only [Defined.eval_iff,Matrix.cons_val_zero] using h.symm


/-- Native Def graphs are preserved and reflected by elementary collapse.
Only the two displayed candidates must belong to the elementary subset;
there is no assumption that Def exists locally for every member. -/
theorem IsInternalSetElementarySubset.collapseMap_definablePowerSet_iff
    {X T A D : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hEmpty : (∅ : V) ∈ T) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ T))
    (hAX : A ∈ X) (hDX : D ∈ X) (hA : IsTransitive A) :
    setMembershipCollapseMap X D = definablePowerSet (setMembershipCollapseMap X A) ↔
      D = definablePowerSet A := by
  have hIso := hX.collapse_isClassMembershipIso hT
  have hParams : ∀ i : Fin 2, (![D,A] : Fin 2 → V) i ∈ X :=
    Fin.cases hDX (Fin.cases hAX (fun i ↦ Fin.elim0 i))
  have hImage : ∀ i, (setMembershipCollapseMap X ∘ ![D,A]) i ∈ setMembershipCollapse X :=
    fun i ↦ hIso.mapsTo _ (hParams i)
  have h := hX.collapse_evalInSet_iff hT localDefinablePowerSetFormula ![D,A] hParams
  rw [evalInSet_localDefinablePowerSetFormula hT hClosed hEmpty ![D,A]
    (fun i ↦ hX.1 _ (hParams i)) hA] at h
  have hCollapsedA : IsTransitive ((setMembershipCollapseMap X ∘ ![D,A]) 1) :=
    (hX.collapseMap_isTransitive_iff hT hAX).mpr hA
  rw [hX.collapse_evalInSet_localDefinablePowerSetFormula hT hEmpty hClosed _
    hImage hCollapsedA] at h
  exact h.symm

/-- When A and its native Def are both selected, the canonical collapse
commutes with Def. This is genuine native Def, not externally enumerated
standard syntax. -/
theorem IsInternalSetElementarySubset.collapseMap_definablePowerSet
    {X T A : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hEmpty : (∅ : V) ∈ T) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ T))
    (hAX : A ∈ X) (hA : IsTransitive A) (hDefX : definablePowerSet A ∈ X) :
    setMembershipCollapseMap X (definablePowerSet A) =
      definablePowerSet (setMembershipCollapseMap X A) :=
  (hX.collapseMap_definablePowerSet_iff hT hEmpty hClosed hAX hDefX hA).mpr rfl

/-- Def commutation for elementary subsets of arbitrary limit L stages.
The result does not yet assert that the collapse recognizes all L levels. -/
theorem IsInternalSetElementarySubset.collapseMap_definablePowerSet_of_limit
    {X δ A : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (hAX : A ∈ X) (hA : IsTransitive A)
    (hDefX : definablePowerSet A ∈ X) :
    setMembershipCollapseMap X (definablePowerSet A) =
      definablePowerSet (setMembershipCollapseMap X A) := by
  obtain ⟨he,hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  exact hX.collapseMap_definablePowerSet (constructibleHierarchy_isTransitive hδ.1)
    he hc hAX hA hDefX

end LO.FirstOrder.SetTheory

