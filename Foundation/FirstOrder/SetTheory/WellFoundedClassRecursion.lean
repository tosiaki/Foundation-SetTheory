module

public import Foundation.FirstOrder.SetTheory.WellFoundedClassInduction
public import Foundation.FirstOrder.SetTheory.MembershipRecursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A local solution has a set-sized, predecessor-closed domain inside C.
The step may depend on both the current element and its recursive history. -/
def IsClassRecursionGraph (C : V → Prop) (R : V → V → Prop)
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V) (f : V) : Prop :=
  IsFunction f ∧
    (∀ x ∈ domain f, C x ∧ relationExtensionSet C R hWF.setLike x ⊆ domain f) ∧
    ∀ x ∈ domain f, ⟨x, F x (f ↾ (relationExtensionSet C R hWF.setLike x))⟩ₖ ∈ f

section
variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)

local notation "Pred" => relationExtensionSet C R hWF.setLike
local notation "Graph" => IsClassRecursionGraph C R hWF F

include hC hR hF in
instance IsClassRecursionGraph.definable : ℒₛₑₜ-predicate[V] Graph := by
  letI := hC
  letI := hF
  letI := relationExtensionSet.definable C R hC hR hWF.setLike
  unfold IsClassRecursionGraph
  definability

include hC hR hF in
theorem classRecursionGraph_coherent {f g x a b : V}
    (hf : Graph f) (hg : Graph g) (ha : ⟨x, a⟩ₖ ∈ f) (hb : ⟨x, b⟩ₖ ∈ g) : a = b := by
  letI := IsClassRecursionGraph.definable C R hC hR hWF F hF
  have hall : ∀ x : V, C x → ∀ f g a b : V,
      Graph f → Graph g → ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b := by
    apply classRelation_induction C R hC hR hWF
      (fun x ↦ ∀ f g a b : V, Graph f → Graph g → ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b)
      (by definability)
    intro x _ ih f g a b hf hg ha hb
    have hxf := mem_domain_of_kpair_mem ha
    have hxg := mem_domain_of_kpair_mem hb
    have hSub (u v : V) (hu : Graph u) (hv : Graph v)
        (hxv : x ∈ domain v) : u ↾ (Pred x) ⊆ v ↾ (Pred x) := by
      intro p hp
      obtain ⟨hpu, y, hy, z, rfl⟩ := mem_restrict_iff.mp hp
      obtain ⟨w, hw⟩ := mem_domain_iff.mp ((hv.2.1 x hxv).2 y hy)
      have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
      have he := ih y hyR.2.1 hyR.2.2 u v z w hu hv hpu hw
      exact kpair_mem_restrict_iff.mpr ⟨he.symm ▸ hw, hy⟩
    have he := subset_antisymm (hSub f g hf hg hxg) (hSub g f hg hf hxf)
    have ea := IsFunction.unique (hf := hf.1) ha (hf.2.2 x hxf)
    have eb := IsFunction.unique (hf := hg.1) hb (hg.2.2 x hxg)
    exact ea.trans ((congrArg (F x) he).trans eb.symm)
  exact hall x (hf.2.1 x (mem_domain_of_kpair_mem ha)).1 f g a b hf hg ha hb

include hC hR hF in
theorem classRecursionGraph_sUnion {B : V} (hB : ∀ f ∈ B, Graph f) : Graph (⋃ˢ B) := by
  have hf : IsFunction (⋃ˢ B) := IsFunction.sUnion_of_coherent
    (fun f hf ↦ (hB f hf).1)
    (fun f hf g hg _ _ _ ha hb ↦ classRecursionGraph_coherent C R hC hR hWF F hF
      (hB f hf) (hB g hg) ha hb)
  have hDom : ∀ x ∈ domain (⋃ˢ B), ∃ f ∈ B, x ∈ domain f := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
    obtain ⟨f, hfb, hxy⟩ := mem_sUnion_iff.mp hy
    exact ⟨f, hfb, mem_domain_of_kpair_mem hxy⟩
  refine ⟨hf, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hfb, hxf⟩ := hDom x hx
    refine ⟨((hB f hfb).2.1 x hxf).1, ?_⟩
    intro y hy
    obtain ⟨z, hz⟩ := mem_domain_iff.mp (((hB f hfb).2.1 x hxf).2 y hy)
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hfb, hz⟩)
  · intro x hx
    obtain ⟨f, hfb, hxf⟩ := hDom x hx
    have he := restrict_eq_of_function_subset (hB f hfb).1 hf (subset_sUnion_of_mem hfb)
      (((hB f hfb).2.1 x hxf).2)
    rw [← he]
    exact mem_sUnion_iff.mpr ⟨f, hfb, (hB f hfb).2.2 x hxf⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem classRecursionGraph_insert {f x : V} (hf : Graph f) (hxC : C x)
    (hx : Pred x ⊆ domain f) (hn : x ∉ domain f) :
    Graph (insert ⟨x, F x (f ↾ (Pred x))⟩ₖ f) := by
  letI := hf.1
  have hnx : x ∉ Pred x := fun h ↦ hWF.irrefl hxC
    ((mem_relationExtensionSet C R hWF.setLike x x).mp h).2.2
  refine ⟨IsFunction.insert f x _ hn, ?_, ?_⟩
  · rw [domain_insert]
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨hxC, fun z hz ↦ mem_insert.mpr (Or.inr (hx z hz))⟩
    · exact ⟨(hf.2.1 y hy).1, fun z hz ↦ mem_insert.mpr (Or.inr ((hf.2.1 y hy).2 z hz))⟩
  · intro y hy
    rw [domain_insert] at hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [restrict_insert_kpair_eq_restrict_of_not_mem hnx]
      simp
    · have hnxy : x ∉ Pred y := fun h ↦ hn ((hf.2.1 y hy).2 x h)
      rw [restrict_insert_kpair_eq_restrict_of_not_mem hnxy]
      exact mem_insert.mpr (Or.inr (hf.2.2 y hy))

include hC hR hF in
/-- Collection gathers predecessor solutions; coherence makes their union
a function. No choices of solutions indexed by a proper class are made. -/
theorem exists_classRecursionGraph : ∀ x : V, C x → ∃ f : V, Graph f ∧ x ∈ domain f := by
  letI := IsClassRecursionGraph.definable C R hC hR hWF F hF
  apply classRelation_induction C R hC hR hWF
    (fun x ↦ ∃ f : V, Graph f ∧ x ∈ domain f) (by definability)
  intro x hxC ih
  have hi : ∀ y ∈ Pred x, ∃ f : V, Graph f ∧ y ∈ domain f := by
    intro y hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    exact ih y hyR.2.1 hyR.2.2
  obtain ⟨B, hB⟩ := collection_of_total (fun y f ↦ Graph f ∧ y ∈ domain f) (by definability) hi
  let A : V := {f ∈ B ; Graph f}
  have hA : ∀ f ∈ A, Graph f := fun _ h ↦ (mem_sep_iff.mp h).2
  have hu := classRecursionGraph_sUnion C R hC hR hWF F hF hA
  have hx : Pred x ⊆ domain (⋃ˢ A) := by
    intro y hy
    obtain ⟨f, hfB, hf, hyf⟩ := hB y hy
    obtain ⟨z, hz⟩ := mem_domain_iff.mp hyf
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, mem_sep_iff.mpr ⟨hfB, hf⟩, hz⟩)
  by_cases hn : x ∈ domain (⋃ˢ A)
  · exact ⟨_, hu, hn⟩
  · refine ⟨_, classRecursionGraph_insert C R hWF F hu hxC hx hn, ?_⟩
    simp

/-- Outside C the canonical representative is assigned 0. This convention
does not constrain arbitrary solutions outside C. -/
def IsClassRecursionValue (x y : V) : Prop :=
  (C x ∧ ∃ f : V, Graph f ∧ ⟨x, y⟩ₖ ∈ f) ∨ (¬ C x ∧ y = 0)

include hC hR hF in
instance IsClassRecursionValue.definable :
    ℒₛₑₜ-relation[V] (IsClassRecursionValue C R hWF F) := by
  letI := hC
  letI := IsClassRecursionGraph.definable C R hC hR hWF F hF
  unfold IsClassRecursionValue
  definability

include hC hR hF in
theorem existsUnique_classRecursionValue (x : V) : ∃! y : V, IsClassRecursionValue C R hWF F x y := by
  classical
  by_cases hx : C x
  · obtain ⟨f, hf, hxf⟩ := exists_classRecursionGraph C R hC hR hWF F hF x hx
    obtain ⟨y, hy⟩ := mem_domain_iff.mp hxf
    refine ⟨y, Or.inl ⟨hx, f, hf, hy⟩, ?_⟩
    intro z hz
    rcases hz with ⟨_, g, hg, hz⟩ | ⟨hn, _⟩
    · exact classRecursionGraph_coherent C R hC hR hWF F hF hg hf hz hy
    · exact (hn hx).elim
  · exact ⟨0, Or.inr ⟨hx, rfl⟩, fun _ h ↦ h.elim (fun h ↦ (hx h.1).elim) (fun h ↦ h.2)⟩

noncomputable def classRecursion (x : V) : V :=
  Classical.choose! (existsUnique_classRecursionValue C R hC hR hWF F hF x)

theorem classRecursion_spec (x : V) :
    IsClassRecursionValue C R hWF F x (classRecursion C R hC hR hWF F hF x) :=
  Classical.choose!_spec (existsUnique_classRecursionValue C R hC hR hWF F hF x)

theorem classRecursion_eq_zero_of_not_mem {x : V} (hx : ¬ C x) :
    classRecursion C R hC hR hWF F hF x = 0 :=
  ((classRecursion_spec C R hC hR hWF F hF x).resolve_left (fun h ↦ hx h.1)).2

instance classRecursion.definable : ℒₛₑₜ-function₁[V] (classRecursion C R hC hR hWF F hF) := by
  have hd := IsClassRecursionValue.definable C R hC hR hWF F hF
  have hg : ℒₛₑₜ-relation[V] (fun y x ↦ IsClassRecursionValue C R hWF F x y) := by
    letI := hd
    definability
  apply hg.of_iff
  intro v
  change v 0 = classRecursion C R hC hR hWF F hF (v 1) ↔ _
  exact ⟨fun h ↦ h.symm ▸ classRecursion_spec C R hC hR hWF F hF (v 1),
    fun h ↦ (existsUnique_classRecursionValue C R hC hR hWF F hF (v 1)).unique h
      (classRecursion_spec C R hC hR hWF F hF (v 1))⟩

theorem classRecursionGraph_pair_iff {f x y : V} (hf : Graph f) (hx : x ∈ domain f) :
    ⟨x, y⟩ₖ ∈ f ↔ y = classRecursion C R hC hR hWF F hF x := by
  have hVal : ∀ z : V, ⟨x, z⟩ₖ ∈ f → z = classRecursion C R hC hR hWF F hF x :=
    fun z hz ↦ (existsUnique_classRecursionValue C R hC hR hWF F hF x).unique
      (Or.inl ⟨(hf.2.1 x hx).1, f, hf, hz⟩) (classRecursion_spec C R hC hR hWF F hF x)
  refine ⟨hVal y, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ := mem_domain_iff.mp hx
  exact hVal z hz ▸ hz

theorem classRecursion_eq {x : V} (hx : C x) :
    classRecursion C R hC hR hWF F hF x =
      F x (classFunctionRestriction (classRecursion C R hC hR hWF F hF)
        (classRecursion.definable C R hC hR hWF F hF) (Pred x)) := by
  obtain ⟨f, hf, hxf⟩ := exists_classRecursionGraph C R hC hR hWF F hF x hx
  letI := hf.1
  have hs := (hf.2.1 x hxf).2
  have he : f ↾ (Pred x) = classFunctionRestriction (classRecursion C R hC hR hWF F hF)
      (classRecursion.definable C R hC hR hWF F hF) (Pred x) := by
    apply classFunctionRestriction_eq_of_graph _ (IsFunction.restrict f (Pred x))
      (by rw [domain_restrict_eq, inter_eq_right_of_subset hs])
    intro y hy z
    simp only [kpair_mem_restrict_iff, hy, and_true]
    exact classRecursionGraph_pair_iff C R hC hR hWF F hF hf (hs y hy)
  have hv := (classRecursionGraph_pair_iff C R hC hR hWF F hF hf hxf).mp (hf.2.2 x hxf)
  rw [← hv, he]

def IsClassRecursionOn (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) : Prop :=
  ∀ x : V, C x → G x = F x (classFunctionRestriction G hG (Pred x))

include hC hR in
theorem classRecursion_unique_on_class (G H : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) (hH : ℒₛₑₜ-function₁[V] H)
    (heG : IsClassRecursionOn C R hWF F G hG) (heH : IsClassRecursionOn C R hWF F H hH) :
    ∀ x : V, C x → G x = H x := by
  letI := hG
  letI := hH
  apply classRelation_induction C R hC hR hWF (fun x ↦ G x = H x) (by definability)
  intro x hx ih
  have he : classFunctionRestriction G hG (Pred x) = classFunctionRestriction H hH (Pred x) := by
    apply classFunctionRestriction_congr
    intro y hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    exact ih y hyR.2.1 hyR.2.2
  exact (heG x hx).trans ((congrArg (F x) he).trans (heH x hx).symm)

include hC hR hF in
/-- Existence of a definable solution and uniqueness on C, without AC or
an externally well-founded relation on the model. -/
theorem exists_classRecursion_on_class :
    ∃ G : V → V, ∃ hG : ℒₛₑₜ-function₁[V] G, IsClassRecursionOn C R hWF F G hG ∧
      ∀ H : V → V, ∀ hH : ℒₛₑₜ-function₁[V] H, IsClassRecursionOn C R hWF F H hH →
        ∀ x : V, C x → G x = H x := by
  refine ⟨classRecursion C R hC hR hWF F hF, classRecursion.definable C R hC hR hWF F hF,
    (fun _ hx ↦ classRecursion_eq C R hC hR hWF F hF hx), ?_⟩
  intro H hH heH
  exact classRecursion_unique_on_class C R hC hR hWF F _ H _ hH
    (fun _ hx ↦ classRecursion_eq C R hC hR hWF F hF hx) heH

end
end LO.FirstOrder.SetTheory
