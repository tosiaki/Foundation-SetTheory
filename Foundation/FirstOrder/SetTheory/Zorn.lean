module

public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Zorn's lemma in internal ZF

The order, chains, and upper bounds are set-coded. AC supplies a fixed choice
function for transfinite selection of strict upper bounds; Hartogs' theorem
(proved from Burali--Forti in ZF) prevents a strictly increasing enumeration
through all ordinals. Conversely, Zorn applied to ordinal-domain injections
ordered by inclusion yields an ordinal bijection with any given set.
-/

/-- A set-coded reflexive partial order on the carrier `X`. -/
def IsPartialOrderOn.dfn : Semisentence ℒₛₑₜ 2 := f“R X.
  R ⊆ !prod.dfn X X ∧
  (∀ x ∈ X, !kpair.dfn x x ∈ R) ∧
  (∀ x ∈ X, ∀ y ∈ X, !kpair.dfn x y ∈ R → !kpair.dfn y x ∈ R → x = y) ∧
  (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    !kpair.dfn x y ∈ R → !kpair.dfn y z ∈ R → !kpair.dfn x z ∈ R)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def IsPartialOrderOn (R X : V) : Prop :=
  R ⊆ X ×ˢ X ∧ (∀ x ∈ X, ⟨x, x⟩ₖ ∈ R) ∧
    (∀ x ∈ X, ∀ y ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, x⟩ₖ ∈ R → x = y) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R)

instance IsPartialOrderOn.defined : ℒₛₑₜ-relation[V] IsPartialOrderOn via IsPartialOrderOn.dfn :=
  ⟨fun v ↦ by simp [IsPartialOrderOn.dfn, IsPartialOrderOn]⟩
instance IsPartialOrderOn.definable : ℒₛₑₜ-relation[V] IsPartialOrderOn :=
  IsPartialOrderOn.defined.to_definable

def IsChainOn (R X C : V) : Prop :=
  C ⊆ X ∧ ∀ x ∈ C, ∀ y ∈ C, ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R

def IsChainOn.dfn : Semisentence ℒₛₑₜ 3 := f“R X C.
  C ⊆ X ∧ ∀ x ∈ C, ∀ y ∈ C, !kpair.dfn x y ∈ R ∨ !kpair.dfn y x ∈ R”

instance IsChainOn.defined : ℒₛₑₜ-relation₃[V] IsChainOn via IsChainOn.dfn :=
  ⟨fun v ↦ by simp [IsChainOn.dfn, IsChainOn]⟩
instance IsChainOn.definable : ℒₛₑₜ-relation₃[V] IsChainOn := IsChainOn.defined.to_definable

def IsMaximalOn (R X m : V) : Prop := m ∈ X ∧ ∀ x ∈ X, ⟨m, x⟩ₖ ∈ R → x = m

def IsMaximalOn.dfn : Semisentence ℒₛₑₜ 3 := f“R X m.
  m ∈ X ∧ ∀ x ∈ X, !kpair.dfn m x ∈ R → x = m”

instance IsMaximalOn.defined : ℒₛₑₜ-relation₃[V] IsMaximalOn via IsMaximalOn.dfn :=
  ⟨fun v ↦ by simp [IsMaximalOn.dfn, IsMaximalOn]⟩
instance IsMaximalOn.definable : ℒₛₑₜ-relation₃[V] IsMaximalOn := IsMaximalOn.defined.to_definable

/-- The empty chain is included, so the upper-bound hypothesis already
ensures that the carrier is nonempty. -/
def Axiom.zorn : Sentence ℒₛₑₜ := f“∀ X, ∀ R, !IsPartialOrderOn.dfn R X →
  (∀ C, !IsChainOn.dfn R X C → ∃ u ∈ X, ∀ x ∈ C, !kpair.dfn x u ∈ R) →
  ∃ m, !IsMaximalOn.dfn R X m”

def ZornPrinciple : Theory ℒₛₑₜ := {Axiom.zorn}
notation "𝗭𝗟" => ZornPrinciple
abbrev ZermeloFraenkelZorn : Theory ℒₛₑₜ := 𝗭𝗙 + 𝗭𝗟
notation "𝗭𝗙𝗭𝗟" => ZermeloFraenkelZorn
instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗭𝗟 := inferInstance
instance : 𝗭𝗟 ⪯ 𝗭𝗙𝗭𝗟 := inferInstance
instance : 𝗘𝗤 ⪯ 𝗭𝗙𝗭𝗟 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗭𝗙)) inferInstance

def HasZorn (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] : Prop :=
  ∀ X R : V, IsPartialOrderOn R X →
    (∀ C : V, IsChainOn R X C → ∃ u ∈ X, ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R) →
    ∃ m : V, IsMaximalOn R X m

@[simp] lemma models_zorn_iff : V ⊧ₘ Axiom.zorn ↔ HasZorn V := by
  simp [models_iff, Axiom.zorn, HasZorn]
@[simp] lemma models_ZL_iff : V ⊧ₘ* 𝗭𝗟 ↔ HasZorn V := by simp [ZornPrinciple]

/-- Points strictly above every point of `C`. -/
noncomputable def strictUpperBounds (R X C : V) : V :=
  {u ∈ X ; ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R ∧ x ≠ u}

def strictUpperBounds.dfn : Semisentence ℒₛₑₜ 4 := f“U R X C.
  ∀ u, u ∈ U ↔ u ∈ X ∧ ∀ x ∈ C, !kpair.dfn x u ∈ R ∧ x ≠ u”

instance strictUpperBounds.defined : ℒₛₑₜ-function₃[V] strictUpperBounds via strictUpperBounds.dfn :=
  ⟨fun v ↦ by
    simp [strictUpperBounds.dfn, strictUpperBounds]; simp only [mem_ext_iff, mem_sep_iff]⟩
instance strictUpperBounds.definable : ℒₛₑₜ-function₃[V] strictUpperBounds :=
  strictUpperBounds.defined.to_definable
instance strictUpperBounds_definable (R X : V) : ℒₛₑₜ-function₁[V] (strictUpperBounds R X) := by
  definability

lemma strictUpperBounds_nonempty {R X C : V} (hR : IsPartialOrderOn R X)
    (hBound : ∀ D : V, IsChainOn R X D → ∃ u ∈ X, ∀ x ∈ D, ⟨x, u⟩ₖ ∈ R)
    (hNo : ¬ ∃ m : V, IsMaximalOn R X m) (hC : IsChainOn R X C) :
    IsNonempty (strictUpperBounds R X C) := by
  rcases hBound C hC with ⟨u, hu, hUpper⟩
  have hNext : ∃ v ∈ X, ⟨u, v⟩ₖ ∈ R ∧ v ≠ u := by
    by_contra hn
    apply hNo
    refine ⟨u, hu, ?_⟩
    intro v hv huv
    by_contra hne
    exact hn ⟨v, hv, huv, hne⟩
  rcases hNext with ⟨v, hv, huv, hne⟩
  refine ⟨v, mem_sep_iff.mpr ⟨hv, ?_⟩⟩
  intro x hx
  refine ⟨hR.2.2.2 x (hC.1 x hx) u hu v hv (hUpper x hx) huv, ?_⟩
  intro heq
  exact hne (hR.2.2.1 v hv u hu (heq ▸ hUpper x hx) huv)

section Recursion
variable [V ⊧ₘ* 𝗭𝗙]

noncomputable def zornStep (c R X r : V) : V := c ‘ (strictUpperBounds R X (range r))
instance zornStep_definable (c R X : V) : ℒₛₑₜ-function₁[V] (zornStep c R X) := by
  unfold zornStep
  definability
noncomputable def zornHistory (c R X α : V) : V :=
  IsOrdinal.recursionFunctionOrDefault (zornStep c R X) α
noncomputable def zornValue (c R X α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (zornStep c R X) α
instance zornHistory_definable (c R X : V) : ℒₛₑₜ-function₁[V] (zornHistory c R X) :=
  IsOrdinal.recursionFunctionOrDefault_definable _ (by infer_instance)
instance zornValue_definable (c R X : V) : ℒₛₑₜ-function₁[V] (zornValue c R X) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _ (by infer_instance)

lemma zornHistory_spec {c R X α : V} (hα : IsOrdinal α) :
    IsFunction (zornHistory c R X α) ∧ domain (zornHistory c R X α) = α ∧
    ∀ β ∈ α, ∀ y : V, ⟨β, y⟩ₖ ∈ zornHistory c R X α ↔ y = zornValue c R X β := by
  letI : IsOrdinal α := hα
  have h := IsOrdinal.recursionFunctionOrDefault_notDefaultBranch_on
    (zornStep c R X) (by infer_instance) (IsOrdinal.toOrdinal α)
  exact ⟨h.1, h.2.1, fun β hβ y ↦
    IsOrdinal.kpair_mem_recursionFunctionOrDefault_iff_eq_transfiniteRecursionValueFn_of_mem
      _ (by infer_instance) hα hβ⟩

/-- If there were no maximal element, the recursion would be strictly
increasing through every ordinal, including Hartogs' ordinal of the carrier. -/
lemma zornValue_strictlyIncreasing {c R X : V}
    (hc : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A)
    (hR : IsPartialOrderOn R X)
    (hBound : ∀ C : V, IsChainOn R X C → ∃ u ∈ X, ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R)
    (hNo : ¬ ∃ m : V, IsMaximalOn R X m) :
    ∀ α : Ordinal V, zornValue c R X α.val ∈ X ∧
      ∀ β ∈ α.val, ⟨zornValue c R X β, zornValue c R X α.val⟩ₖ ∈ R ∧
        zornValue c R X β ≠ zornValue c R X α.val := by
  apply transfinite_induction (P := fun α ↦ zornValue c R X α ∈ X ∧
    ∀ β ∈ α, ⟨zornValue c R X β, zornValue c R X α⟩ₖ ∈ R ∧
      zornValue c R X β ≠ zornValue c R X α) (by definability)
  intro α ih
  have hSpec := zornHistory_spec (c := c) (R := R) (X := X) α.ordinal
  have hRange : ∀ y ∈ range (zornHistory c R X α.val), ∃ β ∈ α.val, y = zornValue c R X β := by
    intro y hy
    rcases mem_range_iff.mp hy with ⟨β, hβy⟩
    have hβ : β ∈ α.val := by simpa [hSpec.2.1] using mem_domain_of_kpair_mem hβy
    exact ⟨β, hβ, (hSpec.2.2 β hβ y).mp hβy⟩
  have hPrev : ∀ β ∈ α.val, zornValue c R X β ∈ X ∧
      ∀ γ ∈ β, ⟨zornValue c R X γ, zornValue c R X β⟩ₖ ∈ R ∧
        zornValue c R X γ ≠ zornValue c R X β := by
    intro β hβ
    letI : IsOrdinal β := α.ordinal.of_mem hβ
    exact ih (IsOrdinal.toOrdinal β) (Ordinal.lt_def.mpr hβ)
  have hChain : IsChainOn R X (range (zornHistory c R X α.val)) := by
    constructor
    · intro y hy
      rcases hRange y hy with ⟨β, hβ, rfl⟩
      exact (hPrev β hβ).1
    · intro x hx y hy
      rcases hRange x hx with ⟨β, hβ, rfl⟩
      rcases hRange y hy with ⟨γ, hγ, rfl⟩
      rcases α.ordinal.trichotomy β hβ γ hγ with hlt | rfl | hgt
      · exact Or.inl ((hPrev γ hγ).2 β hlt).1
      · exact Or.inl (hR.2.1 _ (hPrev β hβ).1)
      · exact Or.inr ((hPrev β hβ).2 γ hgt).1
  have hChosen := mem_sep_iff.mp (hc _ sep_subset (strictUpperBounds_nonempty hR hBound hNo hChain))
  refine ⟨hChosen.1, ?_⟩
  intro β hβ
  exact hChosen.2 _ (mem_range_of_kpair_mem ((hSpec.2.2 β hβ _).mpr rfl))

theorem HasChoice.hasZorn (hAC : HasChoice V) : HasZorn V := by
  intro X R hR hBound
  by_contra hNo
  rcases hAC.exists_power_choiceFunction X with ⟨c, _hcFun, hc⟩
  have hInc := zornValue_strictlyIncreasing hc hR hBound hNo
  have hValues : ∀ α ∈ hartogs X, zornValue c R X α ∈ X := by
    intro α hα
    letI : IsOrdinal α := (hartogs_isOrdinal X).of_mem hα
    exact (hInc (IsOrdinal.toOrdinal α)).1
  rcases graph_exists_mem_function_of_definableFunction (hartogs X) X (zornValue c R X)
    (by infer_instance) hValues with ⟨f, hf, hGraph⟩
  apply hartogs_not_cardLE X
  refine ⟨f, hf, ?_⟩
  intro α β y hαy hβy
  have hα := (mem_of_mem_functions hf hαy).1
  have hβ := (mem_of_mem_functions hf hβy).1
  have heq := ((hGraph α hα y).mp hαy).symm.trans ((hGraph β hβ y).mp hβy)
  letI : IsOrdinal α := (hartogs_isOrdinal X).of_mem hα
  letI : IsOrdinal β := (hartogs_isOrdinal X).of_mem hβ
  rcases (hartogs_isOrdinal X).trichotomy α hα β hβ with hlt | he | hgt
  · exact ((hInc (IsOrdinal.toOrdinal β)).2 α hlt).2 heq |>.elim
  · exact he
  · exact ((hInc (IsOrdinal.toOrdinal α)).2 β hgt).2 heq.symm |>.elim

end Recursion

/-- The inclusion relation on an arbitrary set of sets. -/
noncomputable def inclusionOrder (P : V) : V :=
  {p ∈ P ×ˢ P ; kpair.π₁ p ⊆ kpair.π₂ p}

@[simp] lemma mem_inclusionOrder {P f g : V} :
    ⟨f, g⟩ₖ ∈ inclusionOrder P ↔ f ∈ P ∧ g ∈ P ∧ f ⊆ g := by
  simp [inclusionOrder, and_assoc]

lemma inclusionOrder_isPartialOrderOn (P : V) : IsPartialOrderOn (inclusionOrder P) P := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro f hf
    exact mem_inclusionOrder.mpr ⟨hf, hf, subset_refl _⟩
  · intro f _hf g _hg hfg hgf
    exact subset_antisymm (mem_inclusionOrder.mp hfg).2.2 (mem_inclusionOrder.mp hgf).2.2
  · intro f hf g _hg k hk hfg hgk
    exact mem_inclusionOrder.mpr ⟨hf, hk,
      subset_trans (mem_inclusionOrder.mp hfg).2.2 (mem_inclusionOrder.mp hgk).2.2⟩

section PartialInjections
variable [V ⊧ₘ* 𝗭𝗙]

/-- Hartogs makes the collection of all ordinal-domain injections into `X`
a set: every such domain is strictly below `hartogs X`. -/
noncomputable def partialOrdinalInjections (X : V) : V :=
  {f ∈ ℘ (hartogs X ×ˢ X) ; IsFunction f ∧ Injective f ∧ IsOrdinal (domain f)}

@[simp] lemma mem_partialOrdinalInjections {X f : V} :
    f ∈ partialOrdinalInjections X ↔
      f ⊆ hartogs X ×ˢ X ∧ IsFunction f ∧ Injective f ∧ IsOrdinal (domain f) := by
  simp [partialOrdinalInjections]

lemma partialOrdinalInjections_mem_function {X f : V} (hf : f ∈ partialOrdinalInjections X) :
    f ∈ X ^ domain f := by
  rcases mem_partialOrdinalInjections.mp hf with ⟨hSub, hFun, _⟩
  letI := hFun
  exact mem_function_of_mem_function_of_subset (IsFunction.mem_function f)
    (range_subset_of_subset_prod hSub)

lemma partialOrdinalInjections_domain_lt {X f : V} (hf : f ∈ partialOrdinalInjections X) :
    domain f ∈ hartogs X := by
  have h := mem_partialOrdinalInjections.mp hf
  letI : IsOrdinal (domain f) := h.2.2.2
  letI : IsOrdinal (hartogs X) := hartogs_isOrdinal X
  rcases IsOrdinal.subset_iff.mp (domain_subset_of_subset_prod h.1) with heq | hlt
  · exact (hartogs_not_cardLE X (heq ▸ ⟨f, partialOrdinalInjections_mem_function hf, h.2.2.1⟩)).elim
  · exact hlt

/-- A chain of partial ordinal injections has its union as an upper bound.
Both functionality and injectivity follow from inclusion comparability. -/
lemma partialOrdinalInjections_sUnion {X C : V}
    (hC : IsChainOn (inclusionOrder (partialOrdinalInjections X)) (partialOrdinalInjections X) C) :
    ⋃ˢ C ∈ partialOrdinalInjections X := by
  have hEach := fun f hf ↦ mem_partialOrdinalInjections.mp (hC.1 f hf)
  have hCompare : ∀ f ∈ C, ∀ g ∈ C, f ⊆ g ∨ g ⊆ f := by
    intro f hf g hg
    exact (hC.2 f hf g hg).imp (fun h ↦ (mem_inclusionOrder.mp h).2.2)
      (fun h ↦ (mem_inclusionOrder.mp h).2.2)
  have hSub : ⋃ˢ C ⊆ hartogs X ×ˢ X := by
    intro p hp
    rcases mem_sUnion_iff.mp hp with ⟨f, hf, hpf⟩
    exact (hEach f hf).1 p hpf
  have hFun : IsFunction (⋃ˢ C) := by
    apply IsFunction.sUnion_of_coherent (fun f hf ↦ (hEach f hf).2.1)
    intro f hf g hg x y z hxy hxz
    rcases hCompare f hf g hg with hfg | hgf
    · letI := (hEach g hg).2.1
      exact IsFunction.unique (hfg _ hxy) hxz
    · letI := (hEach f hf).2.1
      exact IsFunction.unique hxy (hgf _ hxz)
  have hInj : Injective (⋃ˢ C) := by
    intro x y z hxz hyz
    rcases kpair_mem_sUnion_iff.mp hxz with ⟨f, hf, hxf⟩
    rcases kpair_mem_sUnion_iff.mp hyz with ⟨g, hg, hyg⟩
    rcases hCompare f hf g hg with hfg | hgf
    · exact (hEach g hg).2.2.1 x y z (hfg _ hxf) hyg
    · exact (hEach f hf).2.2.1 x y z hxf (hgf _ hyg)
  have hOrd : IsOrdinal (domain (⋃ˢ C)) := by
    refine { transitive := ?_, trichotomy := ?_ }
    · intro β hβ γ hγ
      rcases mem_domain_iff.mp hβ with ⟨y, hβy⟩
      rcases kpair_mem_sUnion_iff.mp hβy with ⟨f, hf, hβf⟩
      have hγf := (hEach f hf).2.2.2.transitive β (mem_domain_of_kpair_mem hβf) γ hγ
      rcases mem_domain_iff.mp hγf with ⟨z, hγz⟩
      exact mem_domain_of_kpair_mem (kpair_mem_sUnion_iff.mpr ⟨f, hf, hγz⟩)
    · intro β hβ γ hγ
      have hdSub := domain_subset_of_subset_prod hSub
      exact (hartogs_isOrdinal X).trichotomy β (hdSub β hβ) γ (hdSub γ hγ)
  exact mem_partialOrdinalInjections.mpr ⟨hSub, hFun, hInj, hOrd⟩

/-- Append a previously unused point at the next ordinal index. -/
lemma partialOrdinalInjections_extend {X f x : V} (hf : f ∈ partialOrdinalInjections X)
    (hx : x ∈ X) (hxNot : x ∉ range f) :
    insert ⟨domain f, x⟩ₖ f ∈ partialOrdinalInjections X := by
  have h := mem_partialOrdinalInjections.mp hf
  letI : IsFunction f := h.2.1
  letI : IsOrdinal (domain f) := h.2.2.2
  refine mem_partialOrdinalInjections.mpr ⟨?_, IsFunction.insert f (domain f) x (mem_irrefl _), ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact kpair_mem_iff.mpr ⟨partialOrdinalInjections_domain_lt hf, hx⟩
    · exact h.1 p hp
  · intro a b y hay hby
    rcases mem_insert.mp hay with he | hayOld
    · rcases kpair_inj he with ⟨rfl, rfl⟩
      rcases mem_insert.mp hby with he | hby
      · exact (kpair_inj he).1.symm
      · exact (hxNot (mem_range_of_kpair_mem hby)).elim
    · rcases mem_insert.mp hby with he | hbyOld
      · rcases kpair_inj he with ⟨rfl, rfl⟩
        exact (hxNot (mem_range_of_kpair_mem hayOld)).elim
      · exact h.2.2.1 a b y hayOld hbyOld
  · simpa [domain_insert, succ] using (inferInstanceAs (IsOrdinal (succ (domain f))))

/-- Apply Zorn to ordinal-domain injections ordered by graph inclusion.
Maximality forces the injection to cover the whole target set. -/
theorem HasZorn.hasWellOrdering (hZ : HasZorn V) : HasWellOrdering V := by
  intro X
  let P := partialOrdinalInjections X
  rcases hZ P (inclusionOrder P) (inclusionOrder_isPartialOrderOn P) (by
      intro C hC
      have hU := partialOrdinalInjections_sUnion hC
      refine ⟨⋃ˢ C, hU, ?_⟩
      intro f hf
      exact mem_inclusionOrder.mpr ⟨hC.1 f hf, hU, subset_sUnion_of_mem hf⟩) with ⟨f, hf, hMax⟩
  have hRange : range f = X := by
    apply subset_antisymm (range_subset_of_subset_prod (mem_partialOrdinalInjections.mp hf).1)
    intro x hx
    by_contra hxNot
    have hg := partialOrdinalInjections_extend hf hx hxNot
    have heq := hMax _ hg (mem_inclusionOrder.mpr ⟨hf, hg, by simp⟩)
    have hp : ⟨domain f, x⟩ₖ ∈ insert ⟨domain f, x⟩ₖ f := by simp
    rw [heq] at hp
    exact hxNot (mem_range_of_kpair_mem hp)
  have hBij : Bijective f (domain f) X :=
    ⟨partialOrdinalInjections_mem_function hf, (mem_partialOrdinalInjections.mp hf).2.2.1, hRange⟩
  exact isWellOrderable_of_cardLE_ordinal (mem_partialOrdinalInjections.mp hf).2.2.2
    ⟨inverse f, hBij.symm.mem_function, hBij.symm.injective⟩

theorem hasChoice_iff_hasZorn : HasChoice V ↔ HasZorn V :=
  ⟨HasChoice.hasZorn, fun h ↦ h.hasWellOrdering.hasChoice⟩

theorem hasZorn_iff_hasWellOrdering : HasZorn V ↔ HasWellOrdering V :=
  ⟨HasZorn.hasWellOrdering, fun h ↦ h.hasChoice.hasZorn⟩

theorem models_choice_iff_zorn : V ⊧ₘ Axiom.choice ↔ V ⊧ₘ Axiom.zorn := by
  rw [models_choice_iff, models_zorn_iff]
  exact hasChoice_iff_hasZorn

theorem models_zorn_iff_wellOrdering : V ⊧ₘ Axiom.zorn ↔ V ⊧ₘ Axiom.wellOrdering := by
  rw [models_zorn_iff, models_wellOrdering_iff]
  exact hasZorn_iff_hasWellOrdering

lemma zorn_of_choice [V ⊧ₘ* 𝗔𝗖] {X R : V} (hR : IsPartialOrderOn R X)
    (hBound : ∀ C : V, IsChainOn R X C → ∃ u ∈ X, ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R) :
    ∃ m : V, IsMaximalOn R X m :=
  (models_AC_iff.mp inferInstance).hasZorn X R hR hBound

lemma wellOrderable_of_zorn [V ⊧ₘ* 𝗭𝗟] (X : V) : IsWellOrderable X :=
  (models_ZL_iff.mp inferInstance).hasWellOrdering X

end PartialInjections

theorem models_zfc_iff_zfzl : V ⊧ₘ* 𝗭𝗙𝗖 ↔ V ⊧ₘ* 𝗭𝗙𝗭𝗟 := by
  simp only [ZermeloFraenkelChoice, ZermeloFraenkelZorn, ModelsTheory.add_iff,
    models_AC_iff, models_ZL_iff]
  constructor
  · rintro ⟨hZF, hAC⟩
    letI : V ⊧ₘ* 𝗭𝗙 := hZF
    exact ⟨hZF, hAC.hasZorn⟩
  · rintro ⟨hZF, hZ⟩
    letI : V ⊧ₘ* 𝗭𝗙 := hZF
    exact ⟨hZF, hZ.hasWellOrdering.hasChoice⟩

end LO.FirstOrder.SetTheory
