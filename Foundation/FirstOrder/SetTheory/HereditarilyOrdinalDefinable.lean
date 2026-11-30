module

public import Foundation.FirstOrder.SetTheory.OrdinalDefinable
public import Foundation.FirstOrder.SetTheory.ConstructibleOverHierarchy
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Hereditarily Ordinal Definable Sets (`HOD`)

We define the class `HOD` as all sets `x` whose transitive closure `{x} ∪ TC(x) = TC({x})`
lies inside `OD`, and establish:
1. `HOD` is a transitive class containing all ordinals (`hodClass_isTransitive`,
   `isHereditarilyOrdinalDefinable_of_isOrdinal`).
2. `HOD` is closed under all ten Gödel operations (`hod_isClosedUnderGodelOperations`).
3. For every ordinal `α`, the stage `hodStage α = V_α ∩ HOD` is defined by a parameter-free
   formula with ordinal parameter `α`, hence `hodStage α ∈ OD` and `hodStage α ∈ HOD`
   (`hodStage_mem_hod`), giving almost-universality (`hod_almostUniversal`) and a
   continuous transitive chain covering `HOD` (`hodStage_isContinuousTransitiveChain`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Parameter-Free Definition of `transitiveClosure` -/

def transitiveClosure.dfn : Semisentence ℒₛₑₜ 2 := f“T X.
  !IsTransitive.dfn T ∧ (∀ z ∈ X, z ∈ T) ∧
    ∀ S, (!IsTransitive.dfn S ∧ ∀ z ∈ X, z ∈ S) → ∀ w ∈ T, w ∈ S”

instance transitiveClosure.defined :
    ℒₛₑₜ-function₁[V] transitiveClosure via transitiveClosure.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v transitiveClosure.dfn ↔
      IsTransitive (v 0) ∧ (v 1 ⊆ v 0) ∧ ∀ S : V, IsTransitive S ∧ (v 1 ⊆ S) → v 0 ⊆ S := by
    simp [transitiveClosure.dfn, subset_def]
  rw [hRaw]
  change (IsTransitive (v 0) ∧ (v 1 ⊆ v 0) ∧ ∀ S : V, IsTransitive S ∧ (v 1 ⊆ S) → v 0 ⊆ S) ↔
    v 0 = transitiveClosure (v 1)
  constructor
  · rintro ⟨hT, hSub, hMin⟩
    exact subset_antisymm
      (hMin (transitiveClosure (v 1)) ⟨transitiveClosure.isTransitive _, subset_transitiveClosure _⟩)
      (transitiveClosure_minimal hT hSub)
  · intro hEq
    rw [hEq]
    exact ⟨transitiveClosure.isTransitive _, subset_transitiveClosure _,
      fun _ ⟨hS, hSub⟩ ↦ transitiveClosure_minimal hS hSub⟩

/-! ### The Class `HOD` (`IsHereditarilyOrdinalDefinable`) -/

/-- A set `x` is hereditarily ordinal-definable if every element of `TC({x}) = {x} ∪ TC(x)`
belongs to `OD`. -/
def IsHereditarilyOrdinalDefinable (x : V) : Prop :=
  ∀ y ∈ transitiveClosure (SetTheory.singleton x), IsOrdinalDefinable y

theorem isHereditarilyOrdinalDefinable_iff_tc {x : V} :
    IsHereditarilyOrdinalDefinable x ↔
      IsOrdinalDefinable x ∧ ∀ y ∈ transitiveClosure x, IsOrdinalDefinable y := by
  simp only [IsHereditarilyOrdinalDefinable, transitiveClosure_singleton_eq_insert, mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hTC⟩ y (rfl | hy)
    · exact hx
    · exact hTC y hy

def IsHereditarilyOrdinalDefinable.dfn : Semisentence ℒₛₑₜ 1 := f“x.
  !IsOrdinalDefinable.dfn x ∧
    ∀ T, !transitiveClosure.dfn T x → ∀ y ∈ T, !IsOrdinalDefinable.dfn y”

instance IsHereditarilyOrdinalDefinable.defined :
    ℒₛₑₜ-predicate[V] IsHereditarilyOrdinalDefinable via IsHereditarilyOrdinalDefinable.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsHereditarilyOrdinalDefinable.dfn ↔
      IsOrdinalDefinable (v 0) ∧
        ∀ T : V, T = transitiveClosure (v 0) → ∀ y ∈ T, IsOrdinalDefinable y := by
    simp [IsHereditarilyOrdinalDefinable.dfn]
  rw [hRaw, isHereditarilyOrdinalDefinable_iff_tc]
  exact and_congr Iff.rfl
    ⟨fun h y hy ↦ h (transitiveClosure (v 0)) rfl y hy,
     fun h T hT y hy ↦ h y (hT ▸ hy)⟩

instance IsHereditarilyOrdinalDefinable.definable :
    ℒₛₑₜ-predicate[V] IsHereditarilyOrdinalDefinable :=
  IsHereditarilyOrdinalDefinable.defined.to_definable

def hodClass : Set V := {x | IsHereditarilyOrdinalDefinable x}

/-- The induced membership structure on `HOD`. -/
abbrev HereditarilyOrdinalDefinable (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] := {x : V // IsHereditarilyOrdinalDefinable x}

instance hodSetStructure : SetStructure (HereditarilyOrdinalDefinable V) :=
  submodel (hodClass (V := V))

@[simp] theorem hod_mem_iff {x y : HereditarilyOrdinalDefinable V} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem IsHereditarilyOrdinalDefinable.ordinalDefinable {x : V}
    (hx : IsHereditarilyOrdinalDefinable x) : IsOrdinalDefinable x :=
  (isHereditarilyOrdinalDefinable_iff_tc.mp hx).1

/-- `HOD` is a transitive class. -/
theorem hodClass_isTransitive :
    IsTransitiveClass (IsHereditarilyOrdinalDefinable (V := V)) := by
  intro x hx y hy
  have hySub : transitiveClosure (SetTheory.singleton y) ⊆
      transitiveClosure (SetTheory.singleton x) := by
    apply transitiveClosure_minimal (transitiveClosure.isTransitive _)
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact subset_transitiveClosure_singleton x y hy
  exact fun z hz ↦ hx z (hySub z hz)

theorem IsHereditarilyOrdinalDefinable.mem {x y : V}
    (hx : IsHereditarilyOrdinalDefinable x) (hy : y ∈ x) :
    IsHereditarilyOrdinalDefinable y :=
  hodClass_isTransitive x hx y hy

/-- An `OD` set all of whose members lie in `HOD` itself lies in `HOD`. -/
theorem isHereditarilyOrdinalDefinable_of_od_of_subset {X : V}
    (hOD : IsOrdinalDefinable X) (hSub : ∀ y ∈ X, IsHereditarilyOrdinalDefinable y) :
    IsHereditarilyOrdinalDefinable X := by
  apply isHereditarilyOrdinalDefinable_iff_tc.mpr
  refine ⟨hOD, ?_⟩
  have hIter : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinable y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinable y) (by definability)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact hSub y hy
    · intro n hn ih y hy
      rw [unionIterate_succ X hn] at hy
      obtain ⟨w, hwn, hyw⟩ := mem_sUnion_iff.mp hy
      exact (ih w hwn).mem hyw
  intro y hy
  obtain ⟨n, hn, hyn⟩ := mem_transitiveClosure.mp hy
  exact (hIter n hn y hyn).ordinalDefinable

theorem isHereditarilyOrdinalDefinable_iff_members {x : V} :
    IsHereditarilyOrdinalDefinable x ↔
      IsOrdinalDefinable x ∧ ∀ y ∈ x, IsHereditarilyOrdinalDefinable y :=
  ⟨fun hx ↦ ⟨hx.ordinalDefinable, fun _ hy ↦ hx.mem hy⟩,
   fun ⟨hOD, hSub⟩ ↦ isHereditarilyOrdinalDefinable_of_od_of_subset hOD hSub⟩

/-- Every ordinal belongs to `HOD`. -/
theorem isHereditarilyOrdinalDefinable_of_isOrdinal {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinable α := by
  apply isHereditarilyOrdinalDefinable_iff_tc.mpr
  refine ⟨isOrdinalDefinable_of_isOrdinal hα, ?_⟩
  rw [transitiveClosure_eq_self hα.toIsTransitive]
  intro β hβα
  exact isOrdinalDefinable_of_isOrdinal (hα.of_mem hβα)

@[simp] theorem isHereditarilyOrdinalDefinable_empty :
    IsHereditarilyOrdinalDefinable (∅ : V) :=
  isHereditarilyOrdinalDefinable_of_isOrdinal (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance hodNonempty : Nonempty (HereditarilyOrdinalDefinable V) :=
  ⟨⟨∅, isHereditarilyOrdinalDefinable_empty⟩⟩

theorem isHereditarilyOrdinalDefinable_omega :
    IsHereditarilyOrdinalDefinable (ω : V) :=
  isHereditarilyOrdinalDefinable_of_isOrdinal inferInstance

/-! ### Closure of `HOD` under All Ten Gödel Operations -/

theorem IsHereditarilyOrdinalDefinable.doubleton {a b : V}
    (ha : IsHereditarilyOrdinalDefinable a) (hb : IsHereditarilyOrdinalDefinable b) :
    IsHereditarilyOrdinalDefinable (SetTheory.doubleton a b) := by
  apply isHereditarilyOrdinalDefinable_of_od_of_subset
    (isOrdinalDefinable_isClosedUnderGodelOperations.doubleton ha.ordinalDefinable hb.ordinalDefinable)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact ha
  · exact hb

theorem IsHereditarilyOrdinalDefinable.singleton {a : V}
    (ha : IsHereditarilyOrdinalDefinable a) :
    IsHereditarilyOrdinalDefinable ({a} : V) :=
  ha.doubleton ha

theorem IsHereditarilyOrdinalDefinable.kpair {a b : V}
    (ha : IsHereditarilyOrdinalDefinable a) (hb : IsHereditarilyOrdinalDefinable b) :
    IsHereditarilyOrdinalDefinable (⟨a, b⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using ha.singleton.doubleton (ha.doubleton hb)

theorem IsHereditarilyOrdinalDefinable.of_kpair_left {a b : V}
    (h : IsHereditarilyOrdinalDefinable (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinable a :=
  (h.mem (show ({a} : V) ∈ (⟨a, b⟩ₖ : V) by simp [SetTheory.kpair])).mem (mem_singleton_iff.mpr rfl)

theorem IsHereditarilyOrdinalDefinable.of_kpair_right {a b : V}
    (h : IsHereditarilyOrdinalDefinable (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinable b :=
  (h.mem (show SetTheory.doubleton a b ∈ (⟨a, b⟩ₖ : V) by
    simp [SetTheory.kpair, pair_eq_doubleton])).mem (mem_doubleton_iff.mpr (Or.inr rfl))

/-- `HOD` is closed under all ten Gödel operations. -/
theorem hod_isClosedUnderGodelOperations :
    IsClosedUnderGodelOperations (IsHereditarilyOrdinalDefinable (V := V)) := by
  have hOD := isOrdinalDefinable_isClosedUnderGodelOperations (V := V)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ha.doubleton hb
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.prod ha.ordinalDefinable hb.ordinalDefinable)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.membershipRestriction ha.ordinalDefinable hb.ordinalDefinable)
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_membershipRestriction_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.diff ha.ordinalDefinable hb.ordinalDefinable)
    intro z hz
    exact ha.mem (show z ∈ a ∧ z ∉ b by simpa using hz).1
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.inter ha.ordinalDefinable hb.ordinalDefinable)
    intro z hz
    exact ha.mem (mem_inter_iff.mp hz).1
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.sUnion ha.ordinalDefinable)
    intro z hz
    obtain ⟨w, hwa, hzw⟩ := mem_sUnion_iff.mp hz
    exact (ha.mem hwa).mem hzw
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.domain ha.ordinalDefinable)
    intro x hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    exact (ha.mem hxy).of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.inverse ha.ordinalDefinable)
    intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hp
    have hpH := ha.mem hxy
    exact hpH.of_kpair_right.kpair hpH.of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.tripleCycle ha.ordinalDefinable)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_right.kpair hpH.of_kpair_left.of_kpair_left).kpair
      hpH.of_kpair_left.of_kpair_right
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.tripleSwap ha.ordinalDefinable)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_left.of_kpair_left.kpair hpH.of_kpair_right).kpair
      hpH.of_kpair_left.of_kpair_right

/-! ### The Stages `V_α ∩ HOD` and Almost-Universality -/

/-- The `α`-th stage `V_α ∩ HOD`. -/
noncomputable def hodStage (α : V) : V :=
  {x ∈ cumulativeHierarchy α ; IsHereditarilyOrdinalDefinable x}

instance hodStage.definable : ℒₛₑₜ-function₁[V] hodStage := by
  have hd : ℒₛₑₜ-relation[V] (fun Y α ↦ ∀ x : V, x ∈ Y ↔
      x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinable x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = hodStage (v 1) ↔ _
  simp only [mem_ext_iff, hodStage, mem_sep_iff]

@[simp] theorem mem_hodStage {α x : V} :
    x ∈ hodStage α ↔ x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinable x :=
  mem_sep_iff

/-- Parameter-free binary formula expressing `x ∈ V_α ∩ HOD` at ordinal `α`:
`x ∈ V_α` and every element of `TC({x})` belongs to `godelClosure {V_β | β ∈ γ}` for some
ordinal `γ`. -/
def hodStageMem.dfn : Semisentence ℒₛₑₜ 2 := f“x α.
  (∃ M, !IsCumulativeHierarchyValue.dfn M α ∧ x ∈ M) ∧ !IsHereditarilyOrdinalDefinable.dfn x”

theorem eval_hodStageMem {α : V} (hα : IsOrdinal α) (x : V) :
    (V ⊧/![x, α] hodStageMem.dfn) ↔ x ∈ hodStage α := by
  have hRaw : (V ⊧/![x, α] hodStageMem.dfn) ↔
      (∃ M : V, IsCumulativeHierarchyValue M α ∧ x ∈ M) ∧
        IsHereditarilyOrdinalDefinable x := by
    simp [hodStageMem.dfn]
  rw [hRaw, mem_hodStage]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨M, ⟨_, rfl⟩, hxM⟩
    exact hxM
  · intro hxV
    exact ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, hxV⟩

/-- For every ordinal `α`, `V_α ∩ HOD ∈ OD` (defined with the single ordinal parameter `α`). -/
theorem hodStage_isOrdinalDefinable {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinable (hodStage α) :=
  isOrdinalDefinable_of_defined_with_ordinal hα hodStageMem.dfn
    (fun x ↦ (eval_hodStageMem hα x).symm)

/-- For every ordinal `α`, `V_α ∩ HOD ∈ HOD`. -/
theorem hodStage_mem_hod {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinable (hodStage α) :=
  isHereditarilyOrdinalDefinable_of_od_of_subset (hodStage_isOrdinalDefinable hα)
    (fun _ hx ↦ (mem_hodStage.mp hx).2)

/-- **Almost-universality of `HOD`**: every set `X ⊆ HOD` is contained in a set `Y ∈ HOD`
(namely `V_{rank X} ∩ HOD`). -/
theorem hod_almostUniversal {X : V} (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinable x) :
    ∃ Y : V, IsHereditarilyOrdinalDefinable Y ∧ X ⊆ Y :=
  ⟨hodStage (rank X), hodStage_mem_hod (rank_isOrdinal X),
    fun x hx ↦ mem_hodStage.mpr ⟨subset_cumulativeHierarchy_rank X x hx, hX x hx⟩⟩

theorem hodStage_isTransitive {α : V} (hα : IsOrdinal α) : IsTransitive (hodStage α) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨hxV, hxH⟩ := mem_hodStage.mp hx
  exact mem_hodStage.mpr
    ⟨(cumulativeHierarchy_isTransitive hα).transitive x hxV y hy, hxH.mem hy⟩

theorem hodStage_mono {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    hodStage α ⊆ hodStage β := by
  intro x hx
  obtain ⟨hxV, hxH⟩ := mem_hodStage.mp hx
  exact mem_hodStage.mpr ⟨cumulativeHierarchy_mono hα hβ hαβ x hxV, hxH⟩

theorem mem_hodStage_limit {δ x : V} (hδ : IsLimitOrdinal δ) :
    x ∈ hodStage δ ↔ ∃ β ∈ δ, x ∈ hodStage β := by
  simp only [mem_hodStage, mem_cumulativeHierarchy_limit hδ]
  exact ⟨fun ⟨⟨β, hβδ, hxβ⟩, hxH⟩ ↦ ⟨β, hβδ, hxβ, hxH⟩,
    fun ⟨β, hβδ, hxβ, hxH⟩ ↦ ⟨⟨β, hβδ, hxβ⟩, hxH⟩⟩

/-- The stages `V_α ∩ HOD` form a continuous transitive chain whose union is `HOD`. -/
theorem hodStage_isContinuousTransitiveChain :
    IsContinuousTransitiveChain (hodStage (V := V)) :=
  ⟨fun _ hα ↦ hodStage_isTransitive hα,
   fun _ _ hα hβ h ↦ hodStage_mono hα hβ h,
   fun _ hδ _ ↦ mem_hodStage_limit hδ⟩

theorem ordinalChainUnion_hodStage_eq :
    ordinalChainUnion (hodStage (V := V)) = IsHereditarilyOrdinalDefinable := by
  funext x
  apply propext
  constructor
  · rintro ⟨α, _, hx⟩
    exact (mem_hodStage.mp hx).2
  · intro hx
    exact ⟨succ (rank x), (rank_isOrdinal x).succ,
      mem_hodStage.mpr ⟨mem_cumulativeHierarchy_succ_rank x, hx⟩⟩

theorem exists_hodStage_reflecting_formula_limit {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinable x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ X ⊆ hodStage δ ∧
      ReflectsFormulaInClass (IsHereditarilyOrdinalDefinable (V := V)) (hodStage δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    hodStage_isContinuousTransitiveChain.exists_reflecting_formula_family_limit_of_subset_union
      hodStage.definable [p] X (IsOrdinal.zero (V := V))
      (by simpa only [ordinalChainUnion_hodStage_eq] using hX)
  have hRef := hReflect p List.mem_cons_self
  rw [ordinalChainUnion_hodStage_eq] at hRef
  exact ⟨δ, hδ, hXδ, hRef⟩

theorem hod_eval_iff {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → HereditarilyOrdinalDefinable V) :
    ((HereditarilyOrdinalDefinable V) ⊧/e φ) ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (hodClass (V := V)) φ e

theorem hod_modelsSentence_iff (σ : Sentence ℒₛₑₜ) :
    ((HereditarilyOrdinalDefinable V) ⊧ₘ σ) ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hod_eval_iff σ ![]

end LO.FirstOrder.SetTheory
