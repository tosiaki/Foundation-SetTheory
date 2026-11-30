module

public import Foundation.FirstOrder.SetTheory.OrdinalDefinableFrom
public import Foundation.FirstOrder.SetTheory.HereditarilyOrdinalDefinable

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Hereditarily Ordinal Definable Sets from a Parameter `A` (`HOD_A`)

We define the class `HOD_A` as all sets `x` whose transitive closure `{x} ∪ TC(x) = TC({x})`
lies inside `OD_A`, and establish:
1. `HOD_A` is a transitive class containing all ordinals and extending `HOD`
   (`hodFromClass_isTransitive`, `isHereditarilyOrdinalDefinableFrom_of_isOrdinal`,
   `isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable`).
2. `HOD_A` is closed under all ten Gödel operations (`hodFrom_isClosedUnderGodelOperations`).
3. For every ordinal `α`, `hodFromStage A α = V_α ∩ HOD_A` is specified by a parameter-free
   formula at `(A, α)`, hence `hodFromStage A α ∈ OD_A` and `hodFromStage A α ∈ HOD_A`
   (`hodFromStage_mem_hodFrom`), yielding almost-universality (`hodFrom_almostUniversal`) and
   a continuous transitive chain covering `HOD_A` (`hodFromStage_isContinuousTransitiveChain`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### The Class `HOD_A` (`IsHereditarilyOrdinalDefinableFrom A`) -/

/-- A set `x` is hereditarily ordinal-definable from `A` if every element of
`TC({x}) = {x} ∪ TC(x)` belongs to `OD_A`. -/
def IsHereditarilyOrdinalDefinableFrom (A x : V) : Prop :=
  ∀ y ∈ transitiveClosure (SetTheory.singleton x), IsOrdinalDefinableFrom A y

theorem isHereditarilyOrdinalDefinableFrom_iff_tc {A x : V} :
    IsHereditarilyOrdinalDefinableFrom A x ↔
      IsOrdinalDefinableFrom A x ∧ ∀ y ∈ transitiveClosure x, IsOrdinalDefinableFrom A y := by
  simp only [IsHereditarilyOrdinalDefinableFrom, transitiveClosure_singleton_eq_insert, mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hTC⟩ y (rfl | hy)
    · exact hx
    · exact hTC y hy

def IsHereditarilyOrdinalDefinableFrom.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  !IsOrdinalDefinableFrom.dfn A x ∧
    ∀ T, !transitiveClosure.dfn T x → ∀ y ∈ T, !IsOrdinalDefinableFrom.dfn A y”

instance IsHereditarilyOrdinalDefinableFrom.defined :
    ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableFrom via IsHereditarilyOrdinalDefinableFrom.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsHereditarilyOrdinalDefinableFrom.dfn ↔
      IsOrdinalDefinableFrom (v 0) (v 1) ∧
        ∀ T : V, T = transitiveClosure (v 1) → ∀ y ∈ T, IsOrdinalDefinableFrom (v 0) y := by
    simp [IsHereditarilyOrdinalDefinableFrom.dfn]
  rw [hRaw, isHereditarilyOrdinalDefinableFrom_iff_tc]
  exact and_congr Iff.rfl
    ⟨fun h y hy ↦ h (transitiveClosure (v 1)) rfl y hy,
     fun h T hT y hy ↦ h y (hT ▸ hy)⟩

instance IsHereditarilyOrdinalDefinableFrom.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsHereditarilyOrdinalDefinableFrom A) := by
  have hRel : ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableFrom :=
    IsHereditarilyOrdinalDefinableFrom.defined.to_definable
  exact Language.DefinableRel.comp (P := IsHereditarilyOrdinalDefinableFrom)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)

def hodFromClass (A : V) : Set V := {x | IsHereditarilyOrdinalDefinableFrom A x}

/-- The induced membership structure on `HOD_A`. -/
abbrev HereditarilyOrdinalDefinableFrom (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (A : V) := {x : V // IsHereditarilyOrdinalDefinableFrom A x}

instance hodFromSetStructure (A : V) : SetStructure (HereditarilyOrdinalDefinableFrom V A) :=
  submodel (hodFromClass A)

@[simp] theorem hodFrom_mem_iff {A : V} {x y : HereditarilyOrdinalDefinableFrom V A} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem IsHereditarilyOrdinalDefinableFrom.ordinalDefinableFrom {A x : V}
    (hx : IsHereditarilyOrdinalDefinableFrom A x) : IsOrdinalDefinableFrom A x :=
  (isHereditarilyOrdinalDefinableFrom_iff_tc.mp hx).1

/-- `HOD_A` is a transitive class. -/
theorem hodFromClass_isTransitive (A : V) :
    IsTransitiveClass (IsHereditarilyOrdinalDefinableFrom A) := by
  intro x hx y hy
  have hySub : transitiveClosure (SetTheory.singleton y) ⊆
      transitiveClosure (SetTheory.singleton x) := by
    apply transitiveClosure_minimal (transitiveClosure.isTransitive _)
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact subset_transitiveClosure_singleton x y hy
  exact fun z hz ↦ hx z (hySub z hz)

theorem IsHereditarilyOrdinalDefinableFrom.mem {A x y : V}
    (hx : IsHereditarilyOrdinalDefinableFrom A x) (hy : y ∈ x) :
    IsHereditarilyOrdinalDefinableFrom A y :=
  hodFromClass_isTransitive A x hx y hy

/-- An `OD_A` set all of whose members lie in `HOD_A` itself lies in `HOD_A`. -/
theorem isHereditarilyOrdinalDefinableFrom_of_od_of_subset {A X : V}
    (hOD : IsOrdinalDefinableFrom A X)
    (hSub : ∀ y ∈ X, IsHereditarilyOrdinalDefinableFrom A y) :
    IsHereditarilyOrdinalDefinableFrom A X := by
  apply isHereditarilyOrdinalDefinableFrom_iff_tc.mpr
  refine ⟨hOD, ?_⟩
  have hIter : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableFrom A y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableFrom A y)
      (by definability)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact hSub y hy
    · intro n hn ih y hy
      rw [unionIterate_succ X hn] at hy
      obtain ⟨w, hwn, hyw⟩ := mem_sUnion_iff.mp hy
      exact (ih w hwn).mem hyw
  intro y hy
  obtain ⟨n, hn, hyn⟩ := mem_transitiveClosure.mp hy
  exact (hIter n hn y hyn).ordinalDefinableFrom

theorem isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable (A : V) {x : V}
    (hx : IsHereditarilyOrdinalDefinable x) : IsHereditarilyOrdinalDefinableFrom A x :=
  fun y hy ↦ isOrdinalDefinableFrom_of_isOrdinalDefinable A (hx y hy)

/-- Every ordinal belongs to `HOD_A`. -/
theorem isHereditarilyOrdinalDefinableFrom_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableFrom A α :=
  isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable A
    (isHereditarilyOrdinalDefinable_of_isOrdinal hα)

@[simp] theorem isHereditarilyOrdinalDefinableFrom_empty (A : V) :
    IsHereditarilyOrdinalDefinableFrom A (∅ : V) :=
  isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable A
    isHereditarilyOrdinalDefinable_empty

instance hodFromNonempty (A : V) : Nonempty (HereditarilyOrdinalDefinableFrom V A) :=
  ⟨⟨∅, isHereditarilyOrdinalDefinableFrom_empty A⟩⟩

theorem isHereditarilyOrdinalDefinableFrom_omega (A : V) :
    IsHereditarilyOrdinalDefinableFrom A (ω : V) :=
  isHereditarilyOrdinalDefinableFrom_of_isOrdinal A inferInstance

/-- Whenever every element of `A` lies in `HOD_A` (for instance, when `A` is a set of
ordinals), `A` itself belongs to `HOD_A`. -/
theorem isHereditarilyOrdinalDefinableFrom_self_of_subset {A : V}
    (hSub : ∀ y ∈ A, IsHereditarilyOrdinalDefinableFrom A y) :
    IsHereditarilyOrdinalDefinableFrom A A :=
  isHereditarilyOrdinalDefinableFrom_of_od_of_subset (isOrdinalDefinableFrom_self A) hSub

theorem isHereditarilyOrdinalDefinableFrom_self_of_subset_ordinals {A : V}
    (hOrd : ∀ y ∈ A, IsOrdinal y) : IsHereditarilyOrdinalDefinableFrom A A :=
  isHereditarilyOrdinalDefinableFrom_self_of_subset
    (fun y hy ↦ isHereditarilyOrdinalDefinableFrom_of_isOrdinal A (hOrd y hy))

/-! ### Closure of `HOD_A` under All Ten Gödel Operations -/

theorem IsHereditarilyOrdinalDefinableFrom.doubleton {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableFrom A a)
    (hb : IsHereditarilyOrdinalDefinableFrom A b) :
    IsHereditarilyOrdinalDefinableFrom A (SetTheory.doubleton a b) := by
  apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
    ((isOrdinalDefinableFrom_isClosedUnderGodelOperations A).doubleton
      ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact ha
  · exact hb

theorem IsHereditarilyOrdinalDefinableFrom.singleton {A a : V}
    (ha : IsHereditarilyOrdinalDefinableFrom A a) :
    IsHereditarilyOrdinalDefinableFrom A ({a} : V) :=
  ha.doubleton ha

theorem IsHereditarilyOrdinalDefinableFrom.kpair {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableFrom A a)
    (hb : IsHereditarilyOrdinalDefinableFrom A b) :
    IsHereditarilyOrdinalDefinableFrom A (⟨a, b⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using ha.singleton.doubleton (ha.doubleton hb)

theorem IsHereditarilyOrdinalDefinableFrom.of_kpair_left {A a b : V}
    (h : IsHereditarilyOrdinalDefinableFrom A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableFrom A a :=
  (h.mem (show ({a} : V) ∈ (⟨a, b⟩ₖ : V) by simp [SetTheory.kpair])).mem (mem_singleton_iff.mpr rfl)

theorem IsHereditarilyOrdinalDefinableFrom.of_kpair_right {A a b : V}
    (h : IsHereditarilyOrdinalDefinableFrom A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableFrom A b :=
  (h.mem (show SetTheory.doubleton a b ∈ (⟨a, b⟩ₖ : V) by
    simp [SetTheory.kpair, pair_eq_doubleton])).mem (mem_doubleton_iff.mpr (Or.inr rfl))

/-- `HOD_A` is closed under all ten Gödel operations. -/
theorem hodFrom_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsHereditarilyOrdinalDefinableFrom A) := by
  have hOD := isOrdinalDefinableFrom_isClosedUnderGodelOperations A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ha.doubleton hb
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.prod ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.membershipRestriction ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_membershipRestriction_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.diff ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro z hz
    exact ha.mem (show z ∈ a ∧ z ∉ b by simpa using hz).1
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.inter ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro z hz
    exact ha.mem (mem_inter_iff.mp hz).1
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hOD.sUnion ha.ordinalDefinableFrom)
    intro z hz
    obtain ⟨w, hwa, hzw⟩ := mem_sUnion_iff.mp hz
    exact (ha.mem hwa).mem hzw
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hOD.domain ha.ordinalDefinableFrom)
    intro x hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    exact (ha.mem hxy).of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hOD.inverse ha.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hp
    have hpH := ha.mem hxy
    exact hpH.of_kpair_right.kpair hpH.of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.tripleCycle ha.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_right.kpair hpH.of_kpair_left.of_kpair_left).kpair
      hpH.of_kpair_left.of_kpair_right
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.tripleSwap ha.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_left.of_kpair_left.kpair hpH.of_kpair_right).kpair
      hpH.of_kpair_left.of_kpair_right

/-! ### The Stages `V_α ∩ HOD_A` and Almost-Universality -/

/-- The `α`-th stage `V_α ∩ HOD_A`. -/
noncomputable def hodFromStage (A α : V) : V :=
  {x ∈ cumulativeHierarchy α ; IsHereditarilyOrdinalDefinableFrom A x}

instance hodFromStage.definable (A : V) : ℒₛₑₜ-function₁[V] (hodFromStage A) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y α ↦ ∀ x : V, x ∈ Y ↔
      x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableFrom A x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = hodFromStage A (v 1) ↔ _
  simp only [mem_ext_iff, hodFromStage, mem_sep_iff]

@[simp] theorem mem_hodFromStage {A α x : V} :
    x ∈ hodFromStage A α ↔ x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableFrom A x :=
  mem_sep_iff

/-- Parameter-free ternary formula expressing `x ∈ V_α ∩ HOD_A` at `(x, A, α)`. -/
def hodFromStageMem.dfn : Semisentence ℒₛₑₜ 3 := f“x A α.
  (∃ M, !IsCumulativeHierarchyValue.dfn M α ∧ x ∈ M) ∧
    !IsHereditarilyOrdinalDefinableFrom.dfn A x”

theorem eval_hodFromStageMem (A : V) {α : V} (hα : IsOrdinal α) (x : V) :
    (V ⊧/![x, A, α] hodFromStageMem.dfn) ↔ x ∈ hodFromStage A α := by
  have hRaw : (V ⊧/![x, A, α] hodFromStageMem.dfn) ↔
      (∃ M : V, IsCumulativeHierarchyValue M α ∧ x ∈ M) ∧
        IsHereditarilyOrdinalDefinableFrom A x := by
    simp [hodFromStageMem.dfn]
  rw [hRaw, mem_hodFromStage]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨M, ⟨_, rfl⟩, hxM⟩
    exact hxM
  · intro hxV
    exact ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, hxV⟩

/-- For every ordinal `α`, `V_α ∩ HOD_A ∈ OD_A`. -/
theorem hodFromStage_isOrdinalDefinableFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinableFrom A (hodFromStage A α) :=
  isOrdinalDefinableFrom_of_defined_with_param_ordinal hα hodFromStageMem.dfn
    (fun x ↦ (eval_hodFromStageMem A hα x).symm)

/-- For every ordinal `α`, `V_α ∩ HOD_A ∈ HOD_A`. -/
theorem hodFromStage_mem_hodFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableFrom A (hodFromStage A α) :=
  isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hodFromStage_isOrdinalDefinableFrom A hα)
    (fun _ hx ↦ (mem_hodFromStage.mp hx).2)

/-- **Almost-universality of `HOD_A`**: every set `X ⊆ HOD_A` is contained in a set in `HOD_A`
(namely `V_{rank X} ∩ HOD_A`). -/
theorem hodFrom_almostUniversal (A : V) {X : V}
    (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableFrom A x) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableFrom A Y ∧ X ⊆ Y :=
  ⟨hodFromStage A (rank X), hodFromStage_mem_hodFrom A (rank_isOrdinal X),
    fun x hx ↦ mem_hodFromStage.mpr ⟨subset_cumulativeHierarchy_rank X x hx, hX x hx⟩⟩

theorem hodFromStage_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (hodFromStage A α) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨hxV, hxH⟩ := mem_hodFromStage.mp hx
  exact mem_hodFromStage.mpr
    ⟨(cumulativeHierarchy_isTransitive hα).transitive x hxV y hy, hxH.mem hy⟩

theorem hodFromStage_mono (A : V) {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    hodFromStage A α ⊆ hodFromStage A β := by
  intro x hx
  obtain ⟨hxV, hxH⟩ := mem_hodFromStage.mp hx
  exact mem_hodFromStage.mpr ⟨cumulativeHierarchy_mono hα hβ hαβ x hxV, hxH⟩

theorem mem_hodFromStage_limit (A : V) {δ x : V} (hδ : IsLimitOrdinal δ) :
    x ∈ hodFromStage A δ ↔ ∃ β ∈ δ, x ∈ hodFromStage A β := by
  simp only [mem_hodFromStage, mem_cumulativeHierarchy_limit hδ]
  exact ⟨fun ⟨⟨β, hβδ, hxβ⟩, hxH⟩ ↦ ⟨β, hβδ, hxβ, hxH⟩,
    fun ⟨β, hβδ, hxβ, hxH⟩ ↦ ⟨⟨β, hβδ, hxβ⟩, hxH⟩⟩

/-- The stages `V_α ∩ HOD_A` form a continuous transitive chain whose union is `HOD_A`. -/
theorem hodFromStage_isContinuousTransitiveChain (A : V) :
    IsContinuousTransitiveChain (hodFromStage A) :=
  ⟨fun _ hα ↦ hodFromStage_isTransitive A hα,
   fun _ _ hα hβ h ↦ hodFromStage_mono A hα hβ h,
   fun _ hδ _ ↦ mem_hodFromStage_limit A hδ⟩

theorem ordinalChainUnion_hodFromStage_eq (A : V) :
    ordinalChainUnion (hodFromStage A) = IsHereditarilyOrdinalDefinableFrom A := by
  funext x
  apply propext
  constructor
  · rintro ⟨α, _, hx⟩
    exact (mem_hodFromStage.mp hx).2
  · intro hx
    exact ⟨succ (rank x), (rank_isOrdinal x).succ,
      mem_hodFromStage.mpr ⟨mem_cumulativeHierarchy_succ_rank x, hx⟩⟩

theorem exists_hodFromStage_reflecting_formula_limit (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableFrom A x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ X ⊆ hodFromStage A δ ∧
      ReflectsFormulaInClass (IsHereditarilyOrdinalDefinableFrom A) (hodFromStage A δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    (hodFromStage_isContinuousTransitiveChain A).exists_reflecting_formula_family_limit_of_subset_union
      (hodFromStage.definable A) [p] X (IsOrdinal.zero (V := V))
      (by simpa only [ordinalChainUnion_hodFromStage_eq] using hX)
  have hRef := hReflect p List.mem_cons_self
  rw [ordinalChainUnion_hodFromStage_eq] at hRef
  exact ⟨δ, hδ, hXδ, hRef⟩

theorem hodFrom_eval_iff (A : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → HereditarilyOrdinalDefinableFrom V A) :
    ((HereditarilyOrdinalDefinableFrom V A) ⊧/e φ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (hodFromClass A) φ e

theorem hodFrom_modelsSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    ((HereditarilyOrdinalDefinableFrom V A) ⊧ₘ σ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hodFrom_eval_iff A σ ![]

end LO.FirstOrder.SetTheory
