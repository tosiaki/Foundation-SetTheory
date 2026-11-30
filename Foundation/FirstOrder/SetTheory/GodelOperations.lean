module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The membership relation restricted to the supplied two carriers. -/
noncomputable def membershipRestriction (A B : V) : V :=
  {p ∈ A ×ˢ B ; ∃ x y, p = ⟨x,y⟩ₖ ∧ x ∈ y}

theorem mem_membershipRestriction_iff {A B p : V} :
    p ∈ membershipRestriction A B ↔
      ∃ x ∈ A, ∃ y ∈ B, x ∈ y ∧ p = ⟨x,y⟩ₖ := by
  constructor
  · intro hp
    obtain ⟨hp,h⟩ := mem_sep_iff.mp hp
    obtain ⟨x,y,rfl,hxy⟩ := h
    obtain ⟨hx,hy⟩ := kpair_mem_iff.mp hp
    exact ⟨x,hx,y,hy,hxy,rfl⟩
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx,hy⟩,x,y,rfl,hxy⟩

@[simp] theorem kpair_mem_membershipRestriction_iff {A B x y : V} :
    ⟨x,y⟩ₖ ∈ membershipRestriction A B ↔ x ∈ A ∧ y ∈ B ∧ x ∈ y := by
  simp only [mem_membershipRestriction_iff,kpair_iff]
  constructor
  · rintro ⟨u,hu,v,hv,huv,hx,hy⟩
    subst u; subst v
    exact ⟨hu,hv,huv⟩
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨x,hx,y,hy,hxy,rfl,rfl⟩

def membershipRestriction.dfn : Semisentence ℒₛₑₜ 3 :=
  f“R A B. ∀ p, p ∈ R ↔ ∃ x ∈ A, ∃ y ∈ B, x ∈ y ∧ p = !kpair.dfn x y”

instance membershipRestriction.defined :
    ℒₛₑₜ-function₂[V] membershipRestriction via membershipRestriction.dfn :=
  ⟨fun v ↦ by
    simp [membershipRestriction.dfn]
    simp [mem_ext_iff,mem_membershipRestriction_iff]⟩

instance membershipRestriction.definable : ℒₛₑₜ-function₂[V] membershipRestriction :=
  membershipRestriction.defined.to_definable

theorem membershipRestriction_subset_prod (A B : V) :
    membershipRestriction A B ⊆ A ×ˢ B := sep_subset

@[simp] theorem membershipRestriction_empty_left (B : V) :
    membershipRestriction (∅ : V) B = ∅ := by
  ext p; simp [mem_membershipRestriction_iff]

@[simp] theorem membershipRestriction_empty_right (A : V) :
    membershipRestriction A (∅ : V) = ∅ := by
  ext p; simp [mem_membershipRestriction_iff]

/-- A cycle of the coordinates of *left-nested* triples:
`((x,y),z) ↦ ((z,x),y)`. Nontriple rows are discarded. -/
noncomputable def tripleCycle (R : V) : V :=
  {p ∈ (range R ×ˢ domain (domain R)) ×ˢ range (domain R) ;
    ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R ∧ p = ⟨⟨z,x⟩ₖ,y⟩ₖ}

/-- An adjacent transposition of left-nested triples:
`((x,y),z) ↦ ((x,z),y)`. Together with `tripleCycle` this
generates all coordinate permutations; two cycles alone would not. -/
noncomputable def tripleSwap (R : V) : V :=
  {p ∈ (domain (domain R) ×ˢ range R) ×ˢ range (domain R) ;
    ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R ∧ p = ⟨⟨x,z⟩ₖ,y⟩ₖ}

theorem mem_tripleCycle_iff {R p : V} :
    p ∈ tripleCycle R ↔
      ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R ∧ p = ⟨⟨z,x⟩ₖ,y⟩ₖ := by
  constructor
  · intro hp
    exact (mem_sep_iff.mp hp).2
  · rintro ⟨x,y,z,h,rfl⟩
    have hxy := mem_domain_of_kpair_mem h
    have hx := mem_domain_of_kpair_mem hxy
    have hy := mem_range_of_kpair_mem hxy
    have hz := mem_range_of_kpair_mem h
    exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hz,hx⟩,hy⟩,x,y,z,h,rfl⟩

theorem mem_tripleSwap_iff {R p : V} :
    p ∈ tripleSwap R ↔
      ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R ∧ p = ⟨⟨x,z⟩ₖ,y⟩ₖ := by
  constructor
  · intro hp
    exact (mem_sep_iff.mp hp).2
  · rintro ⟨x,y,z,h,rfl⟩
    have hxy := mem_domain_of_kpair_mem h
    have hx := mem_domain_of_kpair_mem hxy
    have hy := mem_range_of_kpair_mem hxy
    have hz := mem_range_of_kpair_mem h
    exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx,hz⟩,hy⟩,x,y,z,h,rfl⟩

@[simp] theorem ktriple_mem_tripleCycle_iff {R x y z : V} :
    ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ tripleCycle R ↔ ⟨⟨y,z⟩ₖ,x⟩ₖ ∈ R := by
  simp only [mem_tripleCycle_iff,kpair_iff]
  constructor
  · rintro ⟨u,v,w,h,⟨hx,hy⟩,hz⟩
    subst u; subst v; subst w
    exact h
  · intro h
    exact ⟨y,z,x,h,⟨rfl,rfl⟩,rfl⟩

@[simp] theorem ktriple_mem_tripleSwap_iff {R x y z : V} :
    ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ tripleSwap R ↔ ⟨⟨x,z⟩ₖ,y⟩ₖ ∈ R := by
  simp only [mem_tripleSwap_iff,kpair_iff]
  constructor
  · rintro ⟨u,v,w,h,⟨hx,hy⟩,hz⟩
    subst u; subst v; subst w
    exact h
  · intro h
    exact ⟨x,z,y,h,⟨rfl,rfl⟩,rfl⟩

def tripleCycle.dfn : Semisentence ℒₛₑₜ 2 :=
  f“S R. ∀ p, p ∈ S ↔ ∃ x y z,
    !kpair.dfn (!kpair.dfn x y) z ∈ R ∧ p = !kpair.dfn (!kpair.dfn z x) y”

def tripleSwap.dfn : Semisentence ℒₛₑₜ 2 :=
  f“S R. ∀ p, p ∈ S ↔ ∃ x y z,
    !kpair.dfn (!kpair.dfn x y) z ∈ R ∧ p = !kpair.dfn (!kpair.dfn x z) y”

instance tripleCycle.defined : ℒₛₑₜ-function₁[V] tripleCycle via tripleCycle.dfn :=
  ⟨fun v ↦ by
    simp [tripleCycle.dfn]
    simp [mem_ext_iff,mem_tripleCycle_iff]⟩

instance tripleSwap.defined : ℒₛₑₜ-function₁[V] tripleSwap via tripleSwap.dfn :=
  ⟨fun v ↦ by
    simp [tripleSwap.dfn]
    simp [mem_ext_iff,mem_tripleSwap_iff]⟩

instance tripleCycle.definable : ℒₛₑₜ-function₁[V] tripleCycle :=
  tripleCycle.defined.to_definable

instance tripleSwap.definable : ℒₛₑₜ-function₁[V] tripleSwap :=
  tripleSwap.defined.to_definable

@[simp] theorem tripleCycle_empty : tripleCycle (∅ : V) = ∅ := by
  ext p; simp [mem_tripleCycle_iff]

@[simp] theorem tripleSwap_empty : tripleSwap (∅ : V) = ∅ := by
  ext p; simp [mem_tripleSwap_iff]

theorem tripleCycle_mono {R S : V} (hRS : R ⊆ S) :
    tripleCycle R ⊆ tripleCycle S := by
  intro p hp
  obtain ⟨x,y,z,h,rfl⟩ := mem_tripleCycle_iff.mp hp
  exact mem_tripleCycle_iff.mpr ⟨x,y,z,hRS _ h,rfl⟩

theorem tripleSwap_mono {R S : V} (hRS : R ⊆ S) :
    tripleSwap R ⊆ tripleSwap S := by
  intro p hp
  obtain ⟨x,y,z,h,rfl⟩ := mem_tripleSwap_iff.mp hp
  exact mem_tripleSwap_iff.mpr ⟨x,y,z,hRS _ h,rfl⟩

theorem inverse_mono {R S : V} (hRS : R ⊆ S) :
    inverse R ⊆ inverse S := by
  intro p hp
  obtain ⟨x,y,h,rfl⟩ := mem_inverse_iff.mp hp
  exact mem_inverse_iff.mpr ⟨x,y,hRS _ h,rfl⟩

theorem tripleCycle_prod (A B C : V) :
    tripleCycle ((A ×ˢ B) ×ˢ C) = (C ×ˢ A) ×ˢ B := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,y,z,h,rfl⟩ := mem_tripleCycle_iff.mp hp
    obtain ⟨hxy,hz⟩ := kpair_mem_iff.mp h
    obtain ⟨hx,hy⟩ := kpair_mem_iff.mp hxy
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hz,hx⟩,hy⟩
  · intro hp
    obtain ⟨q,hq,y,hy,rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨z,hz,x,hx,rfl⟩ := mem_prod_iff.mp hq
    exact mem_tripleCycle_iff.mpr
      ⟨x,y,z,kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx,hy⟩,hz⟩,rfl⟩

theorem tripleSwap_prod (A B C : V) :
    tripleSwap ((A ×ˢ B) ×ˢ C) = (A ×ˢ C) ×ˢ B := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,y,z,h,rfl⟩ := mem_tripleSwap_iff.mp hp
    obtain ⟨hxy,hz⟩ := kpair_mem_iff.mp h
    obtain ⟨hx,hy⟩ := kpair_mem_iff.mp hxy
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx,hz⟩,hy⟩
  · intro hp
    obtain ⟨q,hq,y,hy,rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_prod_iff.mp hq
    exact mem_tripleSwap_iff.mpr
      ⟨x,y,z,kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx,hy⟩,hz⟩,rfl⟩

end LO.FirstOrder.SetTheory
