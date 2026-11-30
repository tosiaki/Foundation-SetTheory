module

public import Foundation.FirstOrder.SetTheory.SetMembershipIsoEvaluation
public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchyOrdinals

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Members of a collapse value are exactly the collapsed predecessors
in the source. Extensionality of the whole source is unnecessary here. -/
theorem mem_setMembershipCollapseMap {X x z : V} (hx : x ∈ X) :
    z ∈ setMembershipCollapseMap X x ↔
      ∃ y ∈ X, y ∈ x ∧ z = setMembershipCollapseMap X y :=
  mem_transitiveCollapse (fun x : V ↦ x ∈ X) (fun y x : V ↦ y ∈ x)
    (by definability) (by definability)
    (membership_isWellFoundedClassRelation (fun x : V ↦ x ∈ X) (by definability)) hx

theorem setMembershipCollapseMap_mem_of_mem {X x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ∈ y) :
    setMembershipCollapseMap X x ∈ setMembershipCollapseMap X y :=
  (mem_setMembershipCollapseMap hy).mpr ⟨x,hx,hxy,rfl⟩

/-- Collapsing a source ordinal gives an ordinal, even if the arbitrary
source set itself is not extensional or transitive. -/
theorem setMembershipCollapseMap_isOrdinal {X α : V}
    (hαX : α ∈ X) (hα : IsOrdinal α) : IsOrdinal (setMembershipCollapseMap X α) := by
  refine { transitive := ?_, trichotomy := ?_ }
  · intro z hz w hw
    obtain ⟨y,hy,hyα,rfl⟩ := (mem_setMembershipCollapseMap hαX).mp hz
    obtain ⟨t,ht,hty,rfl⟩ := (mem_setMembershipCollapseMap hy).mp hw
    exact (mem_setMembershipCollapseMap hαX).mpr
      ⟨t,ht,hα.transitive y hyα t hty,rfl⟩
  · intro z hz w hw
    obtain ⟨y,hy,hyα,rfl⟩ := (mem_setMembershipCollapseMap hαX).mp hz
    obtain ⟨t,ht,htα,rfl⟩ := (mem_setMembershipCollapseMap hαX).mp hw
    letI := hα.of_mem hyα
    letI := hα.of_mem htα
    rcases IsOrdinal.mem_trichotomy y t with hyt | rfl | hty
    · exact Or.inl (setMembershipCollapseMap_mem_of_mem hy ht hyt)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (setMembershipCollapseMap_mem_of_mem ht hy hty))

/-- The collapse contracts ordinals. This is native membership induction
on a definable predicate, not induction on externally standard ordinals. -/
theorem setMembershipCollapseMap_subset_of_isOrdinal {X α : V}
    (hαX : α ∈ X) (hα : IsOrdinal α) : setMembershipCollapseMap X α ⊆ α := by
  have hAll : ∀ a : V, a ∈ X → IsOrdinal a → setMembershipCollapseMap X a ⊆ a := by
    apply membership_induction
      (fun a ↦ a ∈ X → IsOrdinal a → setMembershipCollapseMap X a ⊆ a) (by definability)
    intro a ih ha hOrd z hz
    obtain ⟨y,hy,hya,rfl⟩ := (mem_setMembershipCollapseMap ha).mp hz
    have hyOrd := hOrd.of_mem hya
    have hSub := ih y hya hy hyOrd
    letI := hyOrd
    letI := setMembershipCollapseMap_isOrdinal hy hyOrd
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact hEq.symm ▸ hya
    · exact hOrd.transitive y hya _ hMem
  exact hAll α hαX hα

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinal_evalInSet {M x : V} (hM : IsTransitive M) (hx : x ∈ M) :
    evalInSet M ![x] Empty.elim IsOrdinal.dfn ↔ IsOrdinal x := by
  have h := isOrdinal_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) ![x] Empty.elim
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.elim0 j) i) (fun i ↦ nomatch i)
  simpa only [Defined.eval_iff,Matrix.cons_val_zero] using h

/-- In an elementary collapse, ordinalhood is reflected as well as
preserved, by fixed bounded ordinal syntax and the two transitive carriers. -/
theorem IsInternalSetElementarySubset.collapseMap_isOrdinal_iff {X A x : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) (hx : x ∈ X) :
    IsOrdinal (setMembershipCollapseMap X x) ↔ IsOrdinal x := by
  have h := hX.collapse_evalInSet_iff hA IsOrdinal.dfn ![x]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.elim0 j) i)
  have hp := (hX.collapse_isClassMembershipIso hA).mapsTo x hx
  have hVec : setMembershipCollapseMap X ∘ ![x] = ![setMembershipCollapseMap X x] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hVec,ordinal_evalInSet hA (hX.1 x hx),
    ordinal_evalInSet (setMembershipCollapse_isTransitive X) hp] at h
  exact h.symm

/-- An elementary subset's collapsed ordinal height cannot exceed any
ambient ordinal bounding all ordinals of the original transitive carrier. -/
theorem IsInternalSetElementarySubset.collapse_ordinalPart_subset {X A α : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) (hα : IsOrdinal α)
    (hBound : ∀ x ∈ A, IsOrdinal x → x ∈ α) :
    ordinalPart (setMembershipCollapse X) ⊆ α := by
  intro β hβ
  obtain ⟨hβM,hβOrd⟩ := mem_ordinalPart.mp hβ
  obtain ⟨x,hx,hEq⟩ := mem_setMembershipCollapse.mp hβM
  have hxOrd := (hX.collapseMap_isOrdinal_iff hA hx).mp (hEq.symm ▸ hβOrd)
  have hxα := hBound x (hX.1 x hx) hxOrd
  have hSub : β ⊆ x := hEq ▸ setMembershipCollapseMap_subset_of_isOrdinal hx hxOrd
  letI := hβOrd
  letI := hxOrd
  rcases IsOrdinal.subset_iff.mp hSub with hβx | hβx
  · exact hβx.symm ▸ hxα
  · exact hα.transitive x hxα β hβx

/-- In particular, the collapse of an elementary subset of L_alpha has
ordinal height at most alpha. No local ZF or limit-stage assumption is needed. -/
theorem IsInternalSetElementarySubset.collapse_ordinalPart_subset_constructibleHierarchy
    {X α : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy α))
    (hα : IsOrdinal α) : ordinalPart (setMembershipCollapse X) ⊆ α :=
  hX.collapse_ordinalPart_subset (constructibleHierarchy_isTransitive hα) hα
    (fun _x hx hxOrd ↦ (ordinal_mem_constructibleHierarchy_iff hα hxOrd).mp hx)

/-- Once local correctness identifies the collapse with L_beta, its index
automatically lies at or below the original index. This is only the bound,
not the separate condensation existence assertion. -/
theorem IsInternalSetElementarySubset.collapse_constructibleIndex_subset
    {X α β : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy α))
    (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hCollapse : setMembershipCollapse X = constructibleHierarchy β) : β ⊆ α := by
  have h := hX.collapse_ordinalPart_subset_constructibleHierarchy hα
  rwa [hCollapse,ordinalPart_constructibleHierarchy hβ] at h

end LO.FirstOrder.SetTheory
