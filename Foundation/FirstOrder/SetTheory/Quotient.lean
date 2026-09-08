module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def RelOn (R X : V) : Prop :=
  R ⊆ X ×ˢ X

def RelOn.dfn : Semisentence ℒₛₑₜ 2 := f“R X. R ⊆ !prod.dfn X X”

instance RelOn.defined : ℒₛₑₜ-relation[V] RelOn via RelOn.dfn :=
  ⟨fun v ↦ by simp [RelOn, RelOn.dfn]⟩

instance RelOn.definable : ℒₛₑₜ-relation[V] RelOn := RelOn.defined.to_definable

def ReflexiveOn (R X : V) : Prop :=
  ∀ x ∈ X, ⟨x, x⟩ₖ ∈ R

def ReflexiveOn.dfn : Semisentence ℒₛₑₜ 2 :=
  f“R X. ∀ x ∈ X, !kpair.dfn x x ∈ R”

instance ReflexiveOn.defined : ℒₛₑₜ-relation[V] ReflexiveOn via ReflexiveOn.dfn :=
  ⟨fun v ↦ by simp [ReflexiveOn, ReflexiveOn.dfn]⟩

instance ReflexiveOn.definable : ℒₛₑₜ-relation[V] ReflexiveOn := ReflexiveOn.defined.to_definable

def SymmetricOn (R X : V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, x⟩ₖ ∈ R

def SymmetricOn.dfn : Semisentence ℒₛₑₜ 2 :=
  f“R X. ∀ x ∈ X, ∀ y ∈ X, !kpair.dfn x y ∈ R → !kpair.dfn y x ∈ R”

instance SymmetricOn.defined : ℒₛₑₜ-relation[V] SymmetricOn via SymmetricOn.dfn :=
  ⟨fun v ↦ by simp [SymmetricOn, SymmetricOn.dfn]⟩

instance SymmetricOn.definable : ℒₛₑₜ-relation[V] SymmetricOn := SymmetricOn.defined.to_definable

def TransitiveOn (R X : V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R

def TransitiveOn.dfn : Semisentence ℒₛₑₜ 2 :=
  f“R X. ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
      !kpair.dfn x y ∈ R → !kpair.dfn y z ∈ R → !kpair.dfn x z ∈ R”

instance TransitiveOn.defined : ℒₛₑₜ-relation[V] TransitiveOn via TransitiveOn.dfn :=
  ⟨fun v ↦ by simp [TransitiveOn, TransitiveOn.dfn]⟩

instance TransitiveOn.definable : ℒₛₑₜ-relation[V] TransitiveOn := TransitiveOn.defined.to_definable

def IsEquivalenceOn (R X : V) : Prop :=
  RelOn R X ∧ ReflexiveOn R X ∧ SymmetricOn R X ∧ TransitiveOn R X

def IsEquivalenceOn.dfn : Semisentence ℒₛₑₜ 2 :=
  f“R X.
      !RelOn.dfn R X ∧
      !ReflexiveOn.dfn R X ∧
      !SymmetricOn.dfn R X ∧
      !TransitiveOn.dfn R X”

instance IsEquivalenceOn.defined : ℒₛₑₜ-relation[V] IsEquivalenceOn via IsEquivalenceOn.dfn :=
  ⟨fun v ↦ by simp [IsEquivalenceOn, IsEquivalenceOn.dfn]⟩

instance IsEquivalenceOn.definable : ℒₛₑₜ-relation[V] IsEquivalenceOn :=
  IsEquivalenceOn.defined.to_definable

/-- The `R`-equivalence class of `x`, relative to a carrier `X`. -/
noncomputable def eqClass (R X x : V) : V :=
  {y ∈ X ; ⟨x, y⟩ₖ ∈ R}

def eqClass.dfn : Semisentence ℒₛₑₜ 4 :=
  f“C R X x. ∀ y, y ∈ C ↔ y ∈ X ∧ !kpair.dfn x y ∈ R”

instance eqClass.defined : ℒₛₑₜ-function₃[V] eqClass via eqClass.dfn :=
  ⟨fun v ↦ by
    simp [eqClass.dfn, eqClass]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance eqClass.definable : ℒₛₑₜ-function₃[V] eqClass :=
  eqClass.defined.to_definable

@[simp] lemma mem_eqClass_iff {R X x y : V} :
    y ∈ eqClass R X x ↔ y ∈ X ∧ ⟨x, y⟩ₖ ∈ R := by
  simp [eqClass]

lemma eqClass_subset (R X x : V) : eqClass R X x ⊆ X := by
  intro y hy
  exact (mem_eqClass_iff.mp hy).1

/-- The set of all `R`-classes of elements of `X`. -/
noncomputable def quotientSet (R X : V) : V :=
  {A ∈ ℘ X ; ∃ x ∈ X, A = eqClass R X x}

@[simp] lemma mem_quotientSet_iff {R X A : V} :
    A ∈ quotientSet R X ↔ A ⊆ X ∧ ∃ x ∈ X, A = eqClass R X x := by
  simp [quotientSet, mem_power_iff]

lemma subset_of_mem_quotientSet {R X A : V} (hA : A ∈ quotientSet R X) : A ⊆ X :=
  (mem_quotientSet_iff.mp hA).1

lemma exists_eqClass_of_mem_quotientSet {R X A : V} (hA : A ∈ quotientSet R X) :
    ∃ x ∈ X, A = eqClass R X x :=
  (mem_quotientSet_iff.mp hA).2

lemma eqClass_mem_quotientSet {R X x : V} (hx : x ∈ X) :
    eqClass R X x ∈ quotientSet R X := by
  exact mem_quotientSet_iff.mpr ⟨eqClass_subset R X x, x, hx, rfl⟩

noncomputable def quotientLift (S Y : V) (f : V → V) [ℒₛₑₜ-function₁[V] f] (A : V) : V :=
  {z ∈ Y ; ∃ x ∈ A, ⟨f x, z⟩ₖ ∈ S}

@[simp] lemma mem_quotientLift_iff {S Y : V} {f : V → V} [ℒₛₑₜ-function₁[V] f] {A z : V} :
    z ∈ quotientLift S Y f A ↔ z ∈ Y ∧ ∃ x ∈ A, ⟨f x, z⟩ₖ ∈ S := by
  simp [quotientLift]

lemma quotientLift_subset (S Y : V) (f : V → V) [ℒₛₑₜ-function₁[V] f] (A : V) :
    quotientLift S Y f A ⊆ Y := by
  intro z hz
  exact (mem_quotientLift_iff.mp hz).1

noncomputable def quotientLift₂ (T Z : V) (f : V → V → V) [ℒₛₑₜ-function₂[V] f] (A B : V) : V :=
  {z ∈ Z ; ∃ x ∈ A, ∃ y ∈ B, ⟨f x y, z⟩ₖ ∈ T}

@[simp] lemma mem_quotientLift₂_iff {T Z : V} {f : V → V → V} [ℒₛₑₜ-function₂[V] f] {A B z : V} :
    z ∈ quotientLift₂ T Z f A B ↔ z ∈ Z ∧ ∃ x ∈ A, ∃ y ∈ B, ⟨f x y, z⟩ₖ ∈ T := by
  simp [quotientLift₂]

lemma quotientLift₂_subset (T Z : V) (f : V → V → V) [ℒₛₑₜ-function₂[V] f] (A B : V) :
    quotientLift₂ T Z f A B ⊆ Z := by
  intro z hz
  exact (mem_quotientLift₂_iff.mp hz).1

def quotientLiftPredicate (P : V → Prop) (A : V) : Prop :=
  ∃ x ∈ A, P x

instance quotientLiftPredicate.definable {P : V → Prop} [ℒₛₑₜ-predicate[V] P] :
    ℒₛₑₜ-predicate[V] (quotientLiftPredicate P) := by
  change ℒₛₑₜ-predicate[V] (fun A ↦ ∃ x : V, x ∈ A ∧ P x)
  definability

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] lemma quotientLiftPredicate_iff {P : V → Prop} {A : V} :
    quotientLiftPredicate P A ↔ ∃ x ∈ A, P x := by
  rfl

lemma quotientLiftPredicate_eqClass_iff {R X : V} {P : V → Prop} {x : V} :
    quotientLiftPredicate P (eqClass R X x) ↔ ∃ y ∈ X, ⟨x, y⟩ₖ ∈ R ∧ P y := by
  simp [quotientLiftPredicate, mem_eqClass_iff, and_assoc]

namespace IsEquivalenceOn

lemma relOn {R X : V} (h : IsEquivalenceOn R X) : RelOn R X := h.1

lemma reflexive {R X : V} (h : IsEquivalenceOn R X) : ReflexiveOn R X := h.2.1

lemma symmetric {R X : V} (h : IsEquivalenceOn R X) : SymmetricOn R X := h.2.2.1

lemma transitive {R X : V} (h : IsEquivalenceOn R X) : TransitiveOn R X := h.2.2.2

lemma mem_eqClass_self {R X x : V} (h : IsEquivalenceOn R X) (hx : x ∈ X) :
    x ∈ eqClass R X x := by
  exact mem_eqClass_iff.mpr ⟨hx, h.reflexive x hx⟩

lemma eqClass_eq_of_mem {R X x y : V} (h : IsEquivalenceOn R X)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : ⟨x, y⟩ₖ ∈ R) :
    eqClass R X x = eqClass R X y := by
  ext z
  constructor
  · intro hz
    rcases mem_eqClass_iff.mp hz with ⟨hzX, hxz⟩
    refine mem_eqClass_iff.mpr ⟨hzX, ?_⟩
    exact h.transitive y hy x hx z hzX (h.symmetric x hx y hy hxy) hxz
  · intro hz
    rcases mem_eqClass_iff.mp hz with ⟨hzX, hyz⟩
    refine mem_eqClass_iff.mpr ⟨hzX, ?_⟩
    exact h.transitive x hx y hy z hzX hxy hyz

lemma eqClass_eq_iff {R X x y : V} (h : IsEquivalenceOn R X)
    (hx : x ∈ X) (hy : y ∈ X) :
    eqClass R X x = eqClass R X y ↔ ⟨x, y⟩ₖ ∈ R := by
  constructor
  · intro hEq
    have hmem : x ∈ eqClass R X y := by
      rw [← hEq]
      exact h.mem_eqClass_self hx
    exact h.symmetric y hy x hx (mem_eqClass_iff.mp hmem).2
  · exact h.eqClass_eq_of_mem hx hy

lemma quotientLift_eq_eqClass {R X S Y : V} {f : V → V} [ℒₛₑₜ-function₁[V] f] {x : V}
    (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y)
    (hfY : ∀ u ∈ X, f u ∈ Y)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ⟨u₁, u₂⟩ₖ ∈ R → ⟨f u₁, f u₂⟩ₖ ∈ S)
    (hx : x ∈ X) :
    quotientLift S Y f (eqClass R X x) = eqClass S Y (f x) := by
  ext z
  constructor
  · intro hz
    rcases mem_quotientLift_iff.mp hz with ⟨hzY, u, hu, huz⟩
    rcases mem_eqClass_iff.mp hu with ⟨huX, hxu⟩
    refine mem_eqClass_iff.mpr ⟨hzY, ?_⟩
    exact hS.transitive (f x) (hfY x hx) (f u) (hfY u huX) z hzY (hfCompat x hx u huX hxu) huz
  · intro hz
    refine mem_quotientLift_iff.mpr ⟨(mem_eqClass_iff.mp hz).1, x, hR.mem_eqClass_self hx, ?_⟩
    exact (mem_eqClass_iff.mp hz).2

lemma quotientLift_mem_quotientSet {R X S Y : V} {f : V → V} [ℒₛₑₜ-function₁[V] f] {A : V}
    (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y)
    (hfY : ∀ u ∈ X, f u ∈ Y)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ⟨u₁, u₂⟩ₖ ∈ R → ⟨f u₁, f u₂⟩ₖ ∈ S)
    (hA : A ∈ quotientSet R X) :
    quotientLift S Y f A ∈ quotientSet S Y := by
  rcases exists_eqClass_of_mem_quotientSet hA with ⟨x, hx, rfl⟩
  rw [quotientLift_eq_eqClass hR hS hfY hfCompat hx]
  exact eqClass_mem_quotientSet (hfY x hx)

lemma quotientLift₂_eq_eqClass {R X S Y T Z : V} {f : V → V → V} [ℒₛₑₜ-function₂[V] f] {x : V} {y : V}
    (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y) (hT : IsEquivalenceOn T Z)
    (hfZ : ∀ u ∈ X, ∀ v ∈ Y, f u v ∈ Z)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ∀ v₁ ∈ Y, ∀ v₂ ∈ Y,
      ⟨u₁, u₂⟩ₖ ∈ R → ⟨v₁, v₂⟩ₖ ∈ S → ⟨f u₁ v₁, f u₂ v₂⟩ₖ ∈ T)
    (hx : x ∈ X) (hy : y ∈ Y) :
    quotientLift₂ T Z f (eqClass R X x) (eqClass S Y y) = eqClass T Z (f x y) := by
  ext z
  constructor
  · intro hz
    rcases mem_quotientLift₂_iff.mp hz with ⟨hzZ, u, hu, v, hv, huvz⟩
    rcases mem_eqClass_iff.mp hu with ⟨huX, hxu⟩
    rcases mem_eqClass_iff.mp hv with ⟨hvY, hyv⟩
    refine mem_eqClass_iff.mpr ⟨hzZ, ?_⟩
    exact hT.transitive (f x y) (hfZ x hx y hy) (f u v) (hfZ u huX v hvY) z hzZ
      (hfCompat x hx u huX y hy v hvY hxu hyv) huvz
  · intro hz
    refine mem_quotientLift₂_iff.mpr
      ⟨(mem_eqClass_iff.mp hz).1, x, hR.mem_eqClass_self hx, y, hS.mem_eqClass_self hy, ?_⟩
    exact (mem_eqClass_iff.mp hz).2

lemma quotientLift₂_mem_quotientSet {R X S Y T Z : V} {f : V → V → V} [ℒₛₑₜ-function₂[V] f] {A B : V}
    (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y) (hT : IsEquivalenceOn T Z)
    (hfZ : ∀ u ∈ X, ∀ v ∈ Y, f u v ∈ Z)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ∀ v₁ ∈ Y, ∀ v₂ ∈ Y,
      ⟨u₁, u₂⟩ₖ ∈ R → ⟨v₁, v₂⟩ₖ ∈ S → ⟨f u₁ v₁, f u₂ v₂⟩ₖ ∈ T)
    (hA : A ∈ quotientSet R X) (hB : B ∈ quotientSet S Y) :
    quotientLift₂ T Z f A B ∈ quotientSet T Z := by
  rcases exists_eqClass_of_mem_quotientSet hA with ⟨x, hx, rfl⟩
  rcases exists_eqClass_of_mem_quotientSet hB with ⟨y, hy, rfl⟩
  rw [quotientLift₂_eq_eqClass hR hS hT hfZ hfCompat hx hy]
  exact eqClass_mem_quotientSet (hfZ x hx y hy)

lemma quotientLiftPredicate_eqClass_iff_of_compat {R X : V} {P : V → Prop} {x : V}
    (hR : IsEquivalenceOn R X)
    (hCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ⟨u₁, u₂⟩ₖ ∈ R → (P u₁ ↔ P u₂))
    (hx : x ∈ X) :
    quotientLiftPredicate P (eqClass R X x) ↔ P x := by
  constructor
  · intro h
    rcases (quotientLiftPredicate_eqClass_iff (P := P) (x := x)).1 h with ⟨y, hy, hxy, hPy⟩
    exact (hCompat x hx y hy hxy).2 hPy
  · intro hPx
    exact ⟨x, hR.mem_eqClass_self hx, hPx⟩

end IsEquivalenceOn

end LO.FirstOrder.SetTheory
