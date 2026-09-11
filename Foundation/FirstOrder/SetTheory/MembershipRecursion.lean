module

public import Foundation.FirstOrder.SetTheory.MembershipInduction
public import Foundation.FirstOrder.SetTheory.Collection

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A set-sized solution on a transitive domain. -/
def IsMembershipRecursionGraph (F : V → V) (f : V) : Prop :=
  IsFunction f ∧ IsTransitive (domain f) ∧
    ∀ x ∈ domain f, ⟨x, F (f ↾ x)⟩ₖ ∈ f

instance IsMembershipRecursionGraph.definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-predicate[V] (IsMembershipRecursionGraph F) := by
  letI := hF
  unfold IsMembershipRecursionGraph
  definability

/-- Agreement on overlaps, proved by internal membership induction. -/
theorem membershipRecursionGraph_coherent (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {f g x a b : V} (hf : IsMembershipRecursionGraph F f) (hg : IsMembershipRecursionGraph F g)
    (ha : ⟨x, a⟩ₖ ∈ f) (hb : ⟨x, b⟩ₖ ∈ g) : a = b := by
  letI := hF
  have hall : ∀ x : V, ∀ f g a b : V,
      IsMembershipRecursionGraph F f → IsMembershipRecursionGraph F g →
      ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b := by
    apply membership_induction (P := fun x ↦ ∀ f g a b : V,
      IsMembershipRecursionGraph F f → IsMembershipRecursionGraph F g →
      ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b) (by definability)
    intro x ih f g a b hf hg ha hb
    have hxf := mem_domain_of_kpair_mem ha
    have hxg := mem_domain_of_kpair_mem hb
    have hSub (u v : V) (hu : IsMembershipRecursionGraph F u)
        (hv : IsMembershipRecursionGraph F v) (hxv : x ∈ domain v) : u ↾ x ⊆ v ↾ x := by
      intro p hp
      obtain ⟨hpu, y, hy, z, rfl⟩ := mem_restrict_iff.mp hp
      obtain ⟨w, hw⟩ := mem_domain_iff.mp (hv.2.1.transitive x hxv y hy)
      have he := ih y hy u v z w hu hv hpu hw
      exact kpair_mem_restrict_iff.mpr ⟨he.symm ▸ hw, hy⟩
    have he := subset_antisymm (hSub f g hf hg hxg) (hSub g f hg hf hxf)
    have ea := IsFunction.unique (hf := hf.1) ha (hf.2.2 x hxf)
    have eb := IsFunction.unique (hf := hg.1) hb (hg.2.2 x hxg)
    exact ea.trans ((congrArg F he).trans eb.symm)
  exact hall x f g a b hf hg ha hb

omit [V ⊧ₘ* 𝗭𝗙] in
lemma restrict_eq_of_function_subset {f g A : V} (_hf : IsFunction f) (hg : IsFunction g)
    (hfg : f ⊆ g) (hA : A ⊆ domain f) : f ↾ A = g ↾ A := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hp, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
    exact kpair_mem_restrict_iff.mpr ⟨hfg _ hp, hx⟩
  · intro p hp
    obtain ⟨hp, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
    obtain ⟨z, hz⟩ := mem_domain_iff.mp (hA x hx)
    have he := IsFunction.unique (hf := hg) hp (hfg _ hz)
    exact kpair_mem_restrict_iff.mpr ⟨he.symm ▸ hz, hx⟩

theorem membershipRecursionGraph_sUnion (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {C : V} (hC : ∀ f ∈ C, IsMembershipRecursionGraph F f) :
    IsMembershipRecursionGraph F (⋃ˢ C) := by
  have hf : IsFunction (⋃ˢ C) := IsFunction.sUnion_of_coherent
    (fun f hf ↦ (hC f hf).1)
    (fun f hf g hg _ _ _ ha hb ↦ membershipRecursionGraph_coherent F hF (hC f hf) (hC g hg) ha hb)
  have hDom : ∀ x ∈ domain (⋃ˢ C), ∃ f ∈ C, x ∈ domain f := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
    obtain ⟨f, hfc, hxy⟩ := mem_sUnion_iff.mp hy
    exact ⟨f, hfc, mem_domain_of_kpair_mem hxy⟩
  refine ⟨hf, ⟨?_⟩, ?_⟩
  · intro x hx y hy
    obtain ⟨f, hfc, hxf⟩ := hDom x hx
    obtain ⟨z, hz⟩ := mem_domain_iff.mp ((hC f hfc).2.1.transitive x hxf y hy)
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hfc, hz⟩)
  · intro x hx
    obtain ⟨f, hfc, hxf⟩ := hDom x hx
    have he := restrict_eq_of_function_subset (hC f hfc).1 hf (subset_sUnion_of_mem hfc)
      ((hC f hfc).2.1.transitive x hxf)
    rw [← he]
    exact mem_sUnion_iff.mpr ⟨f, hfc, (hC f hfc).2.2 x hxf⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem membershipRecursionGraph_insert {F : V → V} {f x : V}
    (hf : IsMembershipRecursionGraph F f) (hx : x ⊆ domain f) (hn : x ∉ domain f) :
    IsMembershipRecursionGraph F (insert ⟨x, F (f ↾ x)⟩ₖ f) := by
  letI := hf.1
  refine ⟨IsFunction.insert f x _ hn, ?_, ?_⟩
  · rw [domain_insert]
    refine ⟨?_⟩
    intro y hy z hz
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_insert.mpr (Or.inr (hx z hz))
    · exact mem_insert.mpr (Or.inr (hf.2.1.transitive y hy z hz))
  · intro y hy
    rw [domain_insert] at hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl y)]
      simp
    · have hnxy : x ∉ y := fun h ↦ hn (hf.2.1.transitive y hy x h)
      rw [restrict_insert_kpair_eq_restrict_of_not_mem hnxy]
      exact mem_insert.mpr (Or.inr (hf.2.2 y hy))

/-- Local solutions exist around every set. Collection gathers predecessor
solutions, coherence permits their union, and one new value completes the step. -/
theorem exists_membershipRecursionGraph (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ∀ x : V, ∃ f : V, IsMembershipRecursionGraph F f ∧ x ∈ domain f := by
  letI := hF
  apply membership_induction (P := fun x ↦ ∃ f : V, IsMembershipRecursionGraph F f ∧ x ∈ domain f)
    (by definability)
  intro x ih
  obtain ⟨B, hB⟩ := collection_of_total
    (fun y f ↦ IsMembershipRecursionGraph F f ∧ y ∈ domain f) (by definability) ih
  let C : V := {f ∈ B ; IsMembershipRecursionGraph F f}
  have hC : ∀ f ∈ C, IsMembershipRecursionGraph F f := fun _ h ↦ (mem_sep_iff.mp h).2
  have hu := membershipRecursionGraph_sUnion F hF hC
  have hx : x ⊆ domain (⋃ˢ C) := by
    intro y hy
    obtain ⟨f, hfB, hf, hyf⟩ := hB y hy
    obtain ⟨z, hz⟩ := mem_domain_iff.mp hyf
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, mem_sep_iff.mpr ⟨hfB, hf⟩, hz⟩)
  by_cases hn : x ∈ domain (⋃ˢ C)
  · exact ⟨_, hu, hn⟩
  · refine ⟨_, membershipRecursionGraph_insert hu hx hn, ?_⟩
    simp

/-- Restrict a definable class function to a set, using Replacement. -/
noncomputable def classFunctionRestriction (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (X : V) : V :=
  repl X (fun x p ↦ p = ⟨x, G x⟩ₖ) (by letI := hG; definability)
    (fun x ↦ ⟨⟨x, G x⟩ₖ, rfl, fun _ h ↦ h⟩)

lemma mem_classFunctionRestriction {G : V → V} {hG : ℒₛₑₜ-function₁[V] G} {X p : V} :
    p ∈ classFunctionRestriction G hG X ↔ ∃ x ∈ X, p = ⟨x, G x⟩ₖ := mem_repl_iff

@[simp] lemma kpair_mem_classFunctionRestriction {G : V → V} {hG : ℒₛₑₜ-function₁[V] G} {X x y : V} :
    ⟨x, y⟩ₖ ∈ classFunctionRestriction G hG X ↔ x ∈ X ∧ y = G x := by
  simp [mem_classFunctionRestriction]

instance classFunctionRestriction.definable (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) :
    ℒₛₑₜ-function₁[V] (classFunctionRestriction G hG) := by
  letI := hG
  have he : (fun f X : V ↦ f = classFunctionRestriction G hG X) =
      (fun f X : V ↦ ∀ p : V, p ∈ f ↔ ∃ x ∈ X, p = ⟨x, G x⟩ₖ) := by
    funext f X
    exact propext (by simp [mem_ext_iff, mem_classFunctionRestriction])
  show ℒₛₑₜ-relation[V] (fun f X : V ↦ f = classFunctionRestriction G hG X)
  rw [he]
  definability

instance classFunctionRestriction.isFunction (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (X : V) :
    IsFunction (classFunctionRestriction G hG X) := by
  refine ⟨X, range (classFunctionRestriction G hG X), mem_function.intro ?_ ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact mem_prod_iff.mpr ⟨x, hx, G x, mem_range_of_kpair_mem hp, rfl⟩
  · intro x hx
    exact ⟨G x, kpair_mem_classFunctionRestriction.mpr ⟨hx, rfl⟩,
      fun y hy ↦ (kpair_mem_classFunctionRestriction.mp hy).2⟩

@[simp] lemma domain_classFunctionRestriction (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (X : V) :
    domain (classFunctionRestriction G hG X) = X := by
  ext x
  simp [mem_domain_iff]

lemma classFunctionRestriction_eq_of_graph {G : V → V} (hG : ℒₛₑₜ-function₁[V] G)
    {X f : V} (hf : IsFunction f) (hd : domain f = X)
    (hv : ∀ x ∈ X, ∀ y : V, ⟨x, y⟩ₖ ∈ f ↔ y = G x) :
    f = classFunctionRestriction G hG X := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf.mem_function p hp)
    exact kpair_mem_classFunctionRestriction.mpr ⟨hd ▸ hx, (hv x (hd ▸ hx) y).mp hp⟩
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact (hv x hx (G x)).mpr rfl

def IsMembershipRecursionValue (F : V → V) (x y : V) : Prop :=
  ∃ f : V, IsMembershipRecursionGraph F f ∧ ⟨x, y⟩ₖ ∈ f

instance IsMembershipRecursionValue.definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-relation[V] (IsMembershipRecursionValue F) := by
  letI := hF
  unfold IsMembershipRecursionValue
  definability

theorem existsUnique_membershipRecursionValue (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    ∃! y : V, IsMembershipRecursionValue F x y := by
  obtain ⟨f, hf, hx⟩ := exists_membershipRecursionGraph F hF x
  obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
  refine ⟨y, ⟨f, hf, hy⟩, ?_⟩
  rintro z ⟨g, hg, hz⟩
  exact membershipRecursionGraph_coherent F hF hg hf hz hy

noncomputable def membershipRecursion (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) : V :=
  Classical.choose! (existsUnique_membershipRecursionValue F hF x)

theorem membershipRecursion_spec (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    IsMembershipRecursionValue F x (membershipRecursion F hF x) :=
  Classical.choose!_spec (existsUnique_membershipRecursionValue F hF x)

instance membershipRecursion.definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (membershipRecursion F hF) := by
  have he : (fun y x : V ↦ y = membershipRecursion F hF x) =
      (fun y x : V ↦ IsMembershipRecursionValue F x y) := by
    funext y x
    apply propext
    exact ⟨fun h ↦ h.symm ▸ membershipRecursion_spec F hF x,
      fun h ↦ (existsUnique_membershipRecursionValue F hF x).unique h (membershipRecursion_spec F hF x)⟩
  show ℒₛₑₜ-relation[V] (fun y x : V ↦ y = membershipRecursion F hF x)
  rw [he]
  letI := hF
  definability

theorem membershipRecursionGraph_pair_iff (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {f x y : V} (hf : IsMembershipRecursionGraph F f) (hx : x ∈ domain f) :
    ⟨x, y⟩ₖ ∈ f ↔ y = membershipRecursion F hF x := by
  have hVal : ∀ z : V, ⟨x, z⟩ₖ ∈ f → z = membershipRecursion F hF x :=
    fun z hz ↦ (existsUnique_membershipRecursionValue F hF x).unique ⟨f, hf, hz⟩
      (membershipRecursion_spec F hF x)
  refine ⟨hVal y, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ := mem_domain_iff.mp hx
  exact hVal z hz ▸ hz

theorem membershipRecursion_eq (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    membershipRecursion F hF x =
      F (classFunctionRestriction (membershipRecursion F hF) (membershipRecursion.definable F hF) x) := by
  obtain ⟨f, hf, hx⟩ := exists_membershipRecursionGraph F hF x
  letI := hf.1
  have hs := hf.2.1.transitive x hx
  have he : f ↾ x = classFunctionRestriction (membershipRecursion F hF)
      (membershipRecursion.definable F hF) x := by
    apply classFunctionRestriction_eq_of_graph _ (IsFunction.restrict f x)
      (by rw [domain_restrict_eq, inter_eq_right_of_subset hs])
    intro y hy z
    simp only [kpair_mem_restrict_iff, hy, and_true]
    exact membershipRecursionGraph_pair_iff F hF hf (hs y hy)
  have hv := (membershipRecursionGraph_pair_iff F hF hf hx).mp (hf.2.2 x hx)
  rw [← hv, he]

theorem classFunctionRestriction_congr {G H : V → V}
    (hG : ℒₛₑₜ-function₁[V] G) (hH : ℒₛₑₜ-function₁[V] H) {X : V}
    (h : ∀ x ∈ X, G x = H x) :
    classFunctionRestriction G hG X = classFunctionRestriction H hH X := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_classFunctionRestriction.mpr ⟨hx, h x hx⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_classFunctionRestriction.mpr ⟨hx, (h x hx).symm⟩

/-- Only values on C are constrained. A solution's behavior outside C is
not part of the uniqueness assertion. -/
def IsMembershipRecursionOn (C : V → Prop) (F G : V → V) (hG : ℒₛₑₜ-function₁[V] G) : Prop :=
  ∀ x : V, C x → G x = F (classFunctionRestriction G hG x)

theorem membershipRecursion_unique_on_class (C : V → Prop) (hC : ℒₛₑₜ-predicate[V] C)
    (hTrans : IsTransitiveClass C) (F G H : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) (hH : ℒₛₑₜ-function₁[V] H)
    (hEqG : IsMembershipRecursionOn C F G hG) (hEqH : IsMembershipRecursionOn C F H hH) :
    ∀ x : V, C x → G x = H x := by
  letI := hG
  letI := hH
  apply membership_induction_on_class C (fun x ↦ G x = H x) hC (by definability) hTrans
  intro x hx ih
  exact (hEqG x hx).trans ((congrArg F (classFunctionRestriction_congr hG hH ih)).trans (hEqH x hx).symm)

theorem membershipRecursion_on_class (C : V → Prop) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    IsMembershipRecursionOn C F (membershipRecursion F hF) (membershipRecursion.definable F hF) :=
  fun x _ ↦ membershipRecursion_eq F hF x

theorem membershipRecursion_unique (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    (hEq : ∀ x : V, G x = F (classFunctionRestriction G hG x)) :
    G = membershipRecursion F hF := by
  funext x
  exact membershipRecursion_unique_on_class (fun _ : V ↦ True) (by definability)
    (fun _ _ _ _ ↦ trivial) F G _ hG (membershipRecursion.definable F hF)
    (fun x _ ↦ hEq x) (membershipRecursion_on_class _ F hF) x trivial

/-- Existence and uniqueness on any definable transitive class, including
the empty class. The constructed representative is defined on every set. -/
theorem exists_membershipRecursion_on_class (C : V → Prop) (hC : ℒₛₑₜ-predicate[V] C)
    (hTrans : IsTransitiveClass C) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ∃ G : V → V, ∃ hG : ℒₛₑₜ-function₁[V] G, IsMembershipRecursionOn C F G hG ∧
      ∀ H : V → V, ∀ hH : ℒₛₑₜ-function₁[V] H, IsMembershipRecursionOn C F H hH →
        ∀ x : V, C x → G x = H x := by
  refine ⟨membershipRecursion F hF, membershipRecursion.definable F hF,
    membershipRecursion_on_class C F hF, ?_⟩
  intro H hH he
  exact membershipRecursion_unique_on_class C hC hTrans F _ H _ hH
    (membershipRecursion_on_class C F hF) he

omit [V ⊧ₘ* 𝗭𝗙] in
theorem membershipRecursionGraph_restrict {F : V → V} {f T : V}
    (hf : IsMembershipRecursionGraph F f) (hT : IsTransitive T) (hs : T ⊆ domain f) :
    IsMembershipRecursionGraph F (f ↾ T) ∧ domain (f ↾ T) = T := by
  letI := hf.1
  have hd : domain (f ↾ T) = T := by rw [domain_restrict_eq, inter_eq_right_of_subset hs]
  refine ⟨⟨IsFunction.restrict f T, hd.symm ▸ hT, ?_⟩, hd⟩
  intro x hx
  rw [hd] at hx
  rw [restrict_restrict_of_subset (hT.transitive x hx)]
  exact kpair_mem_restrict_iff.mpr ⟨hf.2.2 x (hs x hx), hx⟩

theorem membershipRecursionGraph_unique (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) {f g : V}
    (hf : IsMembershipRecursionGraph F f) (hg : IsMembershipRecursionGraph F g)
    (hd : domain f = domain g) : f = g := by
  have ef := classFunctionRestriction_eq_of_graph (membershipRecursion.definable F hF) hf.1 rfl
    (fun x hx y ↦ membershipRecursionGraph_pair_iff F hF hf hx)
  have eg := classFunctionRestriction_eq_of_graph (membershipRecursion.definable F hF) hg.1 rfl
    (fun x hx y ↦ membershipRecursionGraph_pair_iff F hF hg hx)
  rw [ef, eg, hd]

theorem existsUnique_membershipRecursionGraph_on_closure (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    ∃! f : V, IsMembershipRecursionGraph F f ∧ domain f = transitiveClosure ({x} : V) := by
  obtain ⟨f, hf, hx⟩ := exists_membershipRecursionGraph F hF x
  have hs : transitiveClosure ({x} : V) ⊆ domain f :=
    transitiveClosure_minimal hf.2.1 (by simpa using hx)
  have hr := membershipRecursionGraph_restrict hf (transitiveClosure.isTransitive _) hs
  refine ⟨_, hr, ?_⟩
  intro g hg
  exact membershipRecursionGraph_unique F hF hg.1 hr.1 (hg.2.trans hr.2.symm)

end LO.FirstOrder.SetTheory
