module

public import Foundation.FirstOrder.SetTheory.OrdinalDefinableOver
public import Foundation.FirstOrder.SetTheory.HereditarilyOrdinalDefinableFrom

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Hereditarily Ordinal Definable Sets over a Set and Its Elements (`HOD(A)`)

We define the class `HOD(A)` as all sets `x` whose transitive closure `{x} ∪ TC(x) = TC({x})`
lies inside `OD(A)`, and establish in pure ambient `ZF`:
1. `HOD(A)` is a transitive class containing all ordinals and extending `HOD_A` and `HOD`
   (`hodOverClass_isTransitive`, `isHereditarilyOrdinalDefinableOver_of_isOrdinal`,
   `isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinableFrom`).
   Whenever `A` is transitive, `A ∈ HOD(A)` and `A ⊆ HOD(A)`
   (`isHereditarilyOrdinalDefinableOver_self_of_isTransitive`,
   `isHereditarilyOrdinalDefinableOver_of_mem_of_isTransitive`).
2. `HOD(A)` is closed under all ten Gödel operations (`hodOver_isClosedUnderGodelOperations`).
3. For every ordinal `α`, `hodOverStage A α = V_α ∩ HOD(A)` is specified by the parameter-free
   formula `hodOverStageMem.dfn` ("all elements of `V_α` whose transitive closure elements each
   belong to `godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` for some ordinal `γ`") at `(A, α)`, hence
   `hodOverStage A α ∈ OD(A)` and `hodOverStage A α ∈ HOD(A)` (`hodOverStage_mem_hodOver`),
   yielding almost-universality (`hodOver_almostUniversal`) and a continuous transitive chain
   covering `HOD(A)` (`hodOverStage_isContinuousTransitiveChain`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### The Class `HOD(A)` (`IsHereditarilyOrdinalDefinableOver A`) -/

/-- A set `x` is hereditarily ordinal-definable over `A` if every element of
`TC({x}) = {x} ∪ TC(x)` belongs to `OD(A)`. -/
def IsHereditarilyOrdinalDefinableOver (A x : V) : Prop :=
  ∀ y ∈ transitiveClosure (SetTheory.singleton x), IsOrdinalDefinableOver A y

theorem isHereditarilyOrdinalDefinableOver_iff_tc {A x : V} :
    IsHereditarilyOrdinalDefinableOver A x ↔
      IsOrdinalDefinableOver A x ∧ ∀ y ∈ transitiveClosure x, IsOrdinalDefinableOver A y := by
  simp only [IsHereditarilyOrdinalDefinableOver, transitiveClosure_singleton_eq_insert, mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hTC⟩ y (rfl | hy)
    · exact hx
    · exact hTC y hy

def IsHereditarilyOrdinalDefinableOver.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  !IsOrdinalDefinableOver.dfn A x ∧
    ∀ T, !transitiveClosure.dfn T x → ∀ y ∈ T, !IsOrdinalDefinableOver.dfn A y”

instance IsHereditarilyOrdinalDefinableOver.defined :
    ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableOver via IsHereditarilyOrdinalDefinableOver.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsHereditarilyOrdinalDefinableOver.dfn ↔
      IsOrdinalDefinableOver (v 0) (v 1) ∧
        ∀ T : V, T = transitiveClosure (v 1) → ∀ y ∈ T, IsOrdinalDefinableOver (v 0) y := by
    simp [IsHereditarilyOrdinalDefinableOver.dfn]
  rw [hRaw, isHereditarilyOrdinalDefinableOver_iff_tc]
  exact and_congr Iff.rfl
    ⟨fun h y hy ↦ h (transitiveClosure (v 1)) rfl y hy,
     fun h T hT y hy ↦ h y (hT ▸ hy)⟩

instance IsHereditarilyOrdinalDefinableOver.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsHereditarilyOrdinalDefinableOver A) := by
  have hRel : ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableOver :=
    IsHereditarilyOrdinalDefinableOver.defined.to_definable
  exact Language.DefinableRel.comp (P := IsHereditarilyOrdinalDefinableOver)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)

def hodOverClass (A : V) : Set V := {x | IsHereditarilyOrdinalDefinableOver A x}

/-- The induced membership structure on `HOD(A)`. -/
abbrev HereditarilyOrdinalDefinableOver (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (A : V) := {x : V // IsHereditarilyOrdinalDefinableOver A x}

instance hodOverSetStructure (A : V) : SetStructure (HereditarilyOrdinalDefinableOver V A) :=
  submodel (hodOverClass A)

@[simp] theorem hodOver_mem_iff {A : V} {x y : HereditarilyOrdinalDefinableOver V A} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem IsHereditarilyOrdinalDefinableOver.ordinalDefinableOver {A x : V}
    (hx : IsHereditarilyOrdinalDefinableOver A x) : IsOrdinalDefinableOver A x :=
  (isHereditarilyOrdinalDefinableOver_iff_tc.mp hx).1

/-- `HOD(A)` is a transitive class. -/
theorem hodOverClass_isTransitive (A : V) :
    IsTransitiveClass (IsHereditarilyOrdinalDefinableOver A) := by
  intro x hx y hy
  have hySub : transitiveClosure (SetTheory.singleton y) ⊆
      transitiveClosure (SetTheory.singleton x) := by
    apply transitiveClosure_minimal (transitiveClosure.isTransitive _)
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact subset_transitiveClosure_singleton x y hy
  exact fun z hz ↦ hx z (hySub z hz)

theorem IsHereditarilyOrdinalDefinableOver.mem {A x y : V}
    (hx : IsHereditarilyOrdinalDefinableOver A x) (hy : y ∈ x) :
    IsHereditarilyOrdinalDefinableOver A y :=
  hodOverClass_isTransitive A x hx y hy

/-- An `OD(A)` set all of whose members lie in `HOD(A)` itself lies in `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_of_od_of_subset {A X : V}
    (hOD : IsOrdinalDefinableOver A X)
    (hSub : ∀ y ∈ X, IsHereditarilyOrdinalDefinableOver A y) :
    IsHereditarilyOrdinalDefinableOver A X := by
  apply isHereditarilyOrdinalDefinableOver_iff_tc.mpr
  refine ⟨hOD, ?_⟩
  have hIter : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableOver A y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableOver A y)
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
  exact (hIter n hn y hyn).ordinalDefinableOver

theorem isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinableFrom {A x : V}
    (hx : IsHereditarilyOrdinalDefinableFrom A x) : IsHereditarilyOrdinalDefinableOver A x :=
  fun y hy ↦ isOrdinalDefinableOver_of_isOrdinalDefinableFrom (hx y hy)

theorem isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinable (A : V) {x : V}
    (hx : IsHereditarilyOrdinalDefinable x) : IsHereditarilyOrdinalDefinableOver A x :=
  isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinableFrom
    (isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable A hx)

/-- Every ordinal belongs to `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableOver A α :=
  isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinable A
    (isHereditarilyOrdinalDefinable_of_isOrdinal hα)

@[simp] theorem isHereditarilyOrdinalDefinableOver_empty (A : V) :
    IsHereditarilyOrdinalDefinableOver A (∅ : V) :=
  isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinable A
    isHereditarilyOrdinalDefinable_empty

instance hodOverNonempty (A : V) : Nonempty (HereditarilyOrdinalDefinableOver V A) :=
  ⟨⟨∅, isHereditarilyOrdinalDefinableOver_empty A⟩⟩

theorem isHereditarilyOrdinalDefinableOver_omega (A : V) :
    IsHereditarilyOrdinalDefinableOver A (ω : V) :=
  isHereditarilyOrdinalDefinableOver_of_isOrdinal A inferInstance

/-- Whenever every element of `A` lies in `HOD(A)`, `A` itself belongs to `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_self_of_subset {A : V}
    (hSub : ∀ y ∈ A, IsHereditarilyOrdinalDefinableOver A y) :
    IsHereditarilyOrdinalDefinableOver A A :=
  isHereditarilyOrdinalDefinableOver_of_od_of_subset (isOrdinalDefinableOver_self A) hSub

/-- Whenever `A` is transitive, `A ∈ HOD(A)` and every element of `A` belongs to `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_self_of_isTransitive {A : V} (hTrans : IsTransitive A) :
    IsHereditarilyOrdinalDefinableOver A A := by
  apply isHereditarilyOrdinalDefinableOver_iff_tc.mpr
  refine ⟨isOrdinalDefinableOver_self A, ?_⟩
  have hSub : transitiveClosure A ⊆ A := transitiveClosure_minimal hTrans (subset_refl A)
  intro y hy
  exact isOrdinalDefinableOver_of_mem (hSub y hy)

theorem isHereditarilyOrdinalDefinableOver_of_mem_of_isTransitive {A a : V}
    (hTrans : IsTransitive A) (ha : a ∈ A) :
    IsHereditarilyOrdinalDefinableOver A a :=
  (isHereditarilyOrdinalDefinableOver_self_of_isTransitive hTrans).mem ha

/-! ### Closure of `HOD(A)` under All Ten Gödel Operations -/

theorem IsHereditarilyOrdinalDefinableOver.doubleton {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableOver A a)
    (hb : IsHereditarilyOrdinalDefinableOver A b) :
    IsHereditarilyOrdinalDefinableOver A (SetTheory.doubleton a b) := by
  apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
    ((isOrdinalDefinableOver_isClosedUnderGodelOperations A).doubleton
      ha.ordinalDefinableOver hb.ordinalDefinableOver)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact ha
  · exact hb

theorem IsHereditarilyOrdinalDefinableOver.singleton {A a : V}
    (ha : IsHereditarilyOrdinalDefinableOver A a) :
    IsHereditarilyOrdinalDefinableOver A ({a} : V) :=
  ha.doubleton ha

theorem IsHereditarilyOrdinalDefinableOver.kpair {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableOver A a)
    (hb : IsHereditarilyOrdinalDefinableOver A b) :
    IsHereditarilyOrdinalDefinableOver A (⟨a, b⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using ha.singleton.doubleton (ha.doubleton hb)

theorem IsHereditarilyOrdinalDefinableOver.of_kpair_left {A a b : V}
    (h : IsHereditarilyOrdinalDefinableOver A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableOver A a :=
  (h.mem (show ({a} : V) ∈ (⟨a, b⟩ₖ : V) by simp [SetTheory.kpair])).mem (mem_singleton_iff.mpr rfl)

theorem IsHereditarilyOrdinalDefinableOver.of_kpair_right {A a b : V}
    (h : IsHereditarilyOrdinalDefinableOver A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableOver A b :=
  (h.mem (show SetTheory.doubleton a b ∈ (⟨a, b⟩ₖ : V) by
    simp [SetTheory.kpair, pair_eq_doubleton])).mem (mem_doubleton_iff.mpr (Or.inr rfl))

/-- `HOD(A)` is closed under all ten Gödel operations. -/
theorem hodOver_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsHereditarilyOrdinalDefinableOver A) := by
  have hOD := isOrdinalDefinableOver_isClosedUnderGodelOperations A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ha.doubleton hb
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.prod ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.membershipRestriction ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_membershipRestriction_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.diff ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro z hz
    exact ha.mem (show z ∈ a ∧ z ∉ b by simpa using hz).1
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.inter ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro z hz
    exact ha.mem (mem_inter_iff.mp hz).1
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (hOD.sUnion ha.ordinalDefinableOver)
    intro z hz
    obtain ⟨w, hwa, hzw⟩ := mem_sUnion_iff.mp hz
    exact (ha.mem hwa).mem hzw
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (hOD.domain ha.ordinalDefinableOver)
    intro x hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    exact (ha.mem hxy).of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (hOD.inverse ha.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hp
    have hpH := ha.mem hxy
    exact hpH.of_kpair_right.kpair hpH.of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.tripleCycle ha.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_right.kpair hpH.of_kpair_left.of_kpair_left).kpair
      hpH.of_kpair_left.of_kpair_right
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.tripleSwap ha.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_left.of_kpair_left.kpair hpH.of_kpair_right).kpair
      hpH.of_kpair_left.of_kpair_right

/-! ### The Stages `V_α ∩ HOD(A)` and Almost-Universality -/

/-- The `α`-th stage `V_α ∩ HOD(A)`. -/
noncomputable def hodOverStage (A α : V) : V :=
  {x ∈ cumulativeHierarchy α ; IsHereditarilyOrdinalDefinableOver A x}

instance hodOverStage.definable (A : V) : ℒₛₑₜ-function₁[V] (hodOverStage A) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y α ↦ ∀ x : V, x ∈ Y ↔
      x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableOver A x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = hodOverStage A (v 1) ↔ _
  simp only [mem_ext_iff, hodOverStage, mem_sep_iff]

@[simp] theorem mem_hodOverStage {A α x : V} :
    x ∈ hodOverStage A α ↔ x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableOver A x :=
  mem_sep_iff

/-- Parameter-free ternary formula expressing `x ∈ V_α ∩ HOD(A)` at `(x, A, α)`:
"`x ∈ V_α` and every element of `TC({x})` belongs to `godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)`
for some ordinal `γ`". -/
def hodOverStageMem.dfn : Semisentence ℒₛₑₜ 3 := f“x A α.
  (∃ M, !IsCumulativeHierarchyValue.dfn M α ∧ x ∈ M) ∧
    !IsHereditarilyOrdinalDefinableOver.dfn A x”

theorem eval_hodOverStageMem (A : V) {α : V} (hα : IsOrdinal α) (x : V) :
    (V ⊧/![x, A, α] hodOverStageMem.dfn) ↔ x ∈ hodOverStage A α := by
  have hRaw : (V ⊧/![x, A, α] hodOverStageMem.dfn) ↔
      (∃ M : V, IsCumulativeHierarchyValue M α ∧ x ∈ M) ∧
        IsHereditarilyOrdinalDefinableOver A x := by
    simp [hodOverStageMem.dfn]
  rw [hRaw, mem_hodOverStage]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨M, ⟨_, rfl⟩, hxM⟩
    exact hxM
  · intro hxV
    exact ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, hxV⟩

/-- For every ordinal `α`, `V_α ∩ HOD(A) ∈ OD(A)`. -/
theorem hodOverStage_isOrdinalDefinableOver (A : V) {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinableOver A (hodOverStage A α) :=
  isOrdinalDefinableOver_of_defined_with_param_ordinal hα hodOverStageMem.dfn
    (fun x ↦ (eval_hodOverStageMem A hα x).symm)

/-- For every ordinal `α`, `V_α ∩ HOD(A) ∈ HOD(A)`. -/
theorem hodOverStage_mem_hodOver (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableOver A (hodOverStage A α) :=
  isHereditarilyOrdinalDefinableOver_of_od_of_subset (hodOverStage_isOrdinalDefinableOver A hα)
    (fun _ hx ↦ (mem_hodOverStage.mp hx).2)

/-- **Almost-universality of `HOD(A)`**: every set `X ⊆ HOD(A)` is contained in a set in `HOD(A)`
(namely `V_{rank X} ∩ HOD(A)`). -/
theorem hodOver_almostUniversal (A : V) {X : V}
    (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableOver A x) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableOver A Y ∧ X ⊆ Y :=
  ⟨hodOverStage A (rank X), hodOverStage_mem_hodOver A (rank_isOrdinal X),
    fun x hx ↦ mem_hodOverStage.mpr ⟨subset_cumulativeHierarchy_rank X x hx, hX x hx⟩⟩

theorem hodOverStage_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (hodOverStage A α) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨hxV, hxH⟩ := mem_hodOverStage.mp hx
  exact mem_hodOverStage.mpr
    ⟨(cumulativeHierarchy_isTransitive hα).transitive x hxV y hy, hxH.mem hy⟩

theorem hodOverStage_mono (A : V) {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    hodOverStage A α ⊆ hodOverStage A β := by
  intro x hx
  obtain ⟨hxV, hxH⟩ := mem_hodOverStage.mp hx
  exact mem_hodOverStage.mpr ⟨cumulativeHierarchy_mono hα hβ hαβ x hxV, hxH⟩

theorem mem_hodOverStage_limit (A : V) {δ x : V} (hδ : IsLimitOrdinal δ) :
    x ∈ hodOverStage A δ ↔ ∃ β ∈ δ, x ∈ hodOverStage A β := by
  simp only [mem_hodOverStage, mem_cumulativeHierarchy_limit hδ]
  exact ⟨fun ⟨⟨β, hβδ, hxβ⟩, hxH⟩ ↦ ⟨β, hβδ, hxβ, hxH⟩,
    fun ⟨β, hβδ, hxβ, hxH⟩ ↦ ⟨⟨β, hβδ, hxβ⟩, hxH⟩⟩

/-- The stages `V_α ∩ HOD(A)` form a continuous transitive chain whose union is `HOD(A)`. -/
theorem hodOverStage_isContinuousTransitiveChain (A : V) :
    IsContinuousTransitiveChain (hodOverStage A) :=
  ⟨fun _ hα ↦ hodOverStage_isTransitive A hα,
   fun _ _ hα hβ h ↦ hodOverStage_mono A hα hβ h,
   fun _ hδ _ ↦ mem_hodOverStage_limit A hδ⟩

theorem ordinalChainUnion_hodOverStage_eq (A : V) :
    ordinalChainUnion (hodOverStage A) = IsHereditarilyOrdinalDefinableOver A := by
  funext x
  apply propext
  constructor
  · rintro ⟨α, _, hx⟩
    exact (mem_hodOverStage.mp hx).2
  · intro hx
    exact ⟨succ (rank x), (rank_isOrdinal x).succ,
      mem_hodOverStage.mpr ⟨mem_cumulativeHierarchy_succ_rank x, hx⟩⟩

theorem exists_hodOverStage_reflecting_formula_limit (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableOver A x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ X ⊆ hodOverStage A δ ∧
      ReflectsFormulaInClass (IsHereditarilyOrdinalDefinableOver A) (hodOverStage A δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    (hodOverStage_isContinuousTransitiveChain A).exists_reflecting_formula_family_limit_of_subset_union
      (hodOverStage.definable A) [p] X (IsOrdinal.zero (V := V))
      (by simpa only [ordinalChainUnion_hodOverStage_eq] using hX)
  have hRef := hReflect p List.mem_cons_self
  rw [ordinalChainUnion_hodOverStage_eq] at hRef
  exact ⟨δ, hδ, hXδ, hRef⟩

theorem hodOver_eval_iff (A : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → HereditarilyOrdinalDefinableOver V A) :
    ((HereditarilyOrdinalDefinableOver V A) ⊧/e φ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (hodOverClass A) φ e

theorem hodOver_modelsSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    ((HereditarilyOrdinalDefinableOver V A) ⊧ₘ σ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hodOver_eval_iff A σ ![]

end LO.FirstOrder.SetTheory
