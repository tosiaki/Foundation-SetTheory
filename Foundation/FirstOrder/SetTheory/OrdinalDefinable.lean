module

public import Foundation.FirstOrder.SetTheory.CumulativeHierarchyDefinitions
public import Foundation.FirstOrder.SetTheory.Rank
public import Foundation.FirstOrder.SetTheory.LevyGodelClosureComplexity
public import Foundation.FirstOrder.SetTheory.LevyGodelWellOrderClosure
public import Foundation.FirstOrder.SetTheory.GodelBoundedSeparation
public import Foundation.FirstOrder.SetTheory.GodelRelativizedComprehension
public import Foundation.FirstOrder.SetTheory.ContinuousTransitiveFormulaReflection
public import Foundation.FirstOrder.SetTheory.MostowskiCollapse

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Ordinal Definable Sets (`OD`) and the Myhill–Scott Characterization

We formalize the class `OD` of ordinal-definable sets in pure ambient `ZF`:
1. For each ordinal `γ`, let `cumulativeStagesBelow γ = {V_β | β ∈ γ}`, endowed with its
   canonical well-ordering `cumulativeStagesOrder γ` induced by `β ∈ β'`, and let
   `odStage γ = godelClosure (cumulativeStagesBelow γ)`.
2. Using `godelOrderingHullOrder`, each stage `odStage γ` carries a canonical definable
   well-ordering `odStageOrder γ`. Combining these by least stage produces a definable
   strict class well-ordering `odLess` on `IsOrdinalDefinable x := ∃ γ, IsOrdinal γ ∧ x ∈ odStage γ`.
3. Applying Mostowski collapse (`transitiveCollapse`) to `(IsOrdinalDefinable, odLess)` yields
   a definable, order-preserving class injection `odOrdinalIndex : OD ↪ Ord`, together with
   explicit parameter-free first-order defining formulas (`Semisentence ℒₛₑₜ`) for every step.
4. **Myhill–Scott equivalence** (`isOrdinalDefinable_iff_externallyOrdinalDefinable`):
   a set `X` belongs to `IsOrdinalDefinable` iff there exists a first-order formula
   `φ(x, α₁, …, αₖ)` (`Semisentence ℒₛₑₜ (k + 1)`) and ordinals `α₁, …, αₖ` such that
   `∀ x, x ∈ X ↔ V ⊧/(x :> α) φ`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Rank of Cumulative Hierarchy Stages and Uniform Ordinal Extraction -/

theorem rank_cumulativeHierarchy {α : V} (hα : IsOrdinal α) :
    rank (cumulativeHierarchy α) = α := by
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy hα (subset_refl _)
  · have hRank := rank_mono (ordinal_subset_cumulativeHierarchy hα)
    rwa [rank_ordinal hα] at hRank

theorem cumulativeHierarchy_inj_on_ordinals {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hEq : cumulativeHierarchy α = cumulativeHierarchy β) : α = β := by
  have h := congrArg rank hEq
  rwa [rank_cumulativeHierarchy hα, rank_cumulativeHierarchy hβ] at h

theorem ordinal_mem_cumulativeHierarchy_iff {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ cumulativeHierarchy α ↔ β ∈ α := by
  rw [mem_cumulativeHierarchy_iff_rank_lt hα, rank_ordinal hβ]

/-! ### Cumulative Stage Sets `{V_β | β ∈ γ}` and Their Canonical Well-Ordering -/

/-- The set `{V_β | β ∈ γ}` of cumulative hierarchy stages strictly below `γ`. -/
noncomputable def cumulativeStagesBelow (γ : V) : V :=
  range (classFunctionRestriction cumulativeHierarchy cumulativeHierarchy.definable γ)

instance cumulativeStagesBelow.definable : ℒₛₑₜ-function₁[V] cumulativeStagesBelow := by
  unfold cumulativeStagesBelow
  definability

theorem mem_cumulativeStagesBelow {γ Y : V} :
    Y ∈ cumulativeStagesBelow γ ↔ ∃ β ∈ γ, Y = cumulativeHierarchy β := by
  simp only [cumulativeStagesBelow, mem_range_iff, kpair_mem_classFunctionRestriction]

theorem cumulativeStagesBelow_mono {α β : V} (hαβ : α ⊆ β) :
    cumulativeStagesBelow α ⊆ cumulativeStagesBelow β := by
  intro Y hY
  obtain ⟨ξ, hξα, rfl⟩ := mem_cumulativeStagesBelow.mp hY
  exact mem_cumulativeStagesBelow.mpr ⟨ξ, hαβ ξ hξα, rfl⟩

/-- Canonical strict well-ordering on `{V_β | β ∈ γ}` ordered by index `α ∈ β`. -/
noncomputable def cumulativeStagesOrder (γ : V) : V :=
  {p ∈ cumulativeStagesBelow γ ×ˢ cumulativeStagesBelow γ ;
    ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ p = ⟨cumulativeHierarchy α, cumulativeHierarchy β⟩ₖ}

instance cumulativeStagesOrder.definable : ℒₛₑₜ-function₁[V] cumulativeStagesOrder := by
  have hd : ℒₛₑₜ-relation[V] (fun R γ ↦ ∀ p : V, p ∈ R ↔
      p ∈ cumulativeStagesBelow γ ×ˢ cumulativeStagesBelow γ ∧
        ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ p = ⟨cumulativeHierarchy α, cumulativeHierarchy β⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cumulativeStagesOrder (v 1) ↔ _
  simp only [mem_ext_iff, cumulativeStagesOrder, mem_sep_iff]

theorem kpair_mem_cumulativeStagesOrder {γ X Y : V} :
    ⟨X, Y⟩ₖ ∈ cumulativeStagesOrder γ ↔
      ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ X = cumulativeHierarchy α ∧ Y = cumulativeHierarchy β := by
  simp only [cumulativeStagesOrder, mem_sep_iff, kpair_mem_iff, mem_cumulativeStagesBelow,
    kpair_iff]
  constructor
  · rintro ⟨_, α, hα, β, hβ, hαβ, hX, hY⟩
    exact ⟨α, hα, β, hβ, hαβ, hX, hY⟩
  · rintro ⟨α, hα, β, hβ, hαβ, rfl, rfl⟩
    exact ⟨⟨⟨α, hα, rfl⟩, ⟨β, hβ, rfl⟩⟩, α, hα, β, hβ, hαβ, rfl, rfl⟩

theorem cumulativeStagesOrder_isWellOrderOn {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (cumulativeStagesOrder γ) (cumulativeStagesBelow γ) := by
  refine ⟨⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro X _ hXX
    obtain ⟨α, hαγ, β, hβγ, hαβ, hXα, hXβ⟩ := kpair_mem_cumulativeStagesOrder.mp hXX
    have hEq := cumulativeHierarchy_inj_on_ordinals (hγ.of_mem hαγ) (hγ.of_mem hβγ)
      (hXα.symm.trans hXβ)
    exact mem_irrefl α (hEq ▸ hαβ)
  · intro X Y Z _ _ _ hXY hYZ
    obtain ⟨α, hαγ, β, hβγ, hαβ, rfl, rfl⟩ := kpair_mem_cumulativeStagesOrder.mp hXY
    obtain ⟨β', hβ'γ, δ, hδγ, hβ'δ, hEqβ, rfl⟩ := kpair_mem_cumulativeStagesOrder.mp hYZ
    have hβEq := cumulativeHierarchy_inj_on_ordinals (hγ.of_mem hβγ) (hγ.of_mem hβ'γ) hEqβ
    subst hβEq
    exact kpair_mem_cumulativeStagesOrder.mpr
      ⟨α, hαγ, δ, hδγ, hγ.transitive β hβγ α hαβ |> fun _ ↦ (hγ.of_mem hδγ).transitive β hβ'δ α hαβ,
        rfl, rfl⟩
  · intro X hX Y hY
    obtain ⟨α, hαγ, rfl⟩ := mem_cumulativeStagesBelow.mp hX
    obtain ⟨β, hβγ, rfl⟩ := mem_cumulativeStagesBelow.mp hY
    letI := hγ.of_mem hαγ
    letI := hγ.of_mem hβγ
    rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hLt | rfl | hGt
    · exact Or.inl (kpair_mem_cumulativeStagesOrder.mpr ⟨α, hαγ, β, hβγ, hLt, rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (kpair_mem_cumulativeStagesOrder.mpr ⟨β, hβγ, α, hαγ, hGt, rfl, rfl⟩))
  · intro A hASub hANe
    obtain ⟨X₀, hX₀A⟩ := ne_empty_iff_isNonempty.mp hANe |>.nonempty
    obtain ⟨α₀, hα₀γ, rfl⟩ := mem_cumulativeStagesBelow.mp (hASub X₀ hX₀A)
    obtain ⟨α, hαOrd, ⟨hαγ, hMemA⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun β ↦ β ∈ γ ∧ cumulativeHierarchy β ∈ A) (by definability)
      ⟨α₀, hγ.of_mem hα₀γ, hα₀γ, hX₀A⟩
    refine ⟨cumulativeHierarchy α, hMemA, ?_⟩
    intro Y hYA
    obtain ⟨β, hβγ, rfl⟩ := mem_cumulativeStagesBelow.mp (hASub Y hYA)
    letI := hαOrd
    letI := hγ.of_mem hβγ
    rcases IsOrdinal.subset_iff.mp (hLeast β (hγ.of_mem hβγ) ⟨hβγ, hYA⟩) with rfl | hLt
    · exact Or.inl rfl
    · exact Or.inr (kpair_mem_cumulativeStagesOrder.mpr ⟨α, hαγ, β, hβγ, hLt, rfl, rfl⟩)

/-! ### Gödel-Closure Stages `odStage γ` and Canonical Well-Orders `odStageOrder γ` -/

/-- The `γ`-th Gödel-closure stage `godelClosure {V_β | β ∈ γ}`. -/
noncomputable def odStage (γ : V) : V :=
  godelClosure (cumulativeStagesBelow γ)

instance odStage.definable : ℒₛₑₜ-function₁[V] odStage := by
  unfold odStage
  definability

theorem odStage_closed (γ : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ odStage γ) :=
  godelClosure_closed (cumulativeStagesBelow γ)

theorem odStage_mono {α β : V} (hαβ : α ⊆ β) : odStage α ⊆ odStage β :=
  godelClosure_mono (cumulativeStagesBelow_mono hαβ)

theorem cumulativeHierarchy_mem_odStage {β γ : V} (hβγ : β ∈ γ) :
    cumulativeHierarchy β ∈ odStage γ :=
  subset_godelClosure _ _ (mem_cumulativeStagesBelow.mpr ⟨β, hβγ, rfl⟩)

/-- Uniform extraction of ordinals from cumulative stages via the `Δ₀` predicate `IsOrdinal`:
for every ordinal `β ∈ γ`, `β = {z ∈ V_β | IsOrdinal z} ∈ odStage γ`. -/
theorem ordinal_mem_odStage {β γ : V} (hβ : IsOrdinal β) (hβγ : β ∈ γ) :
    β ∈ odStage γ := by
  obtain ⟨Y, hYMem, hYSpec⟩ := (odStage_closed γ).exists_bounded_separation
    IsOrdinal.dfn isOrdinal_membershipBounded (cumulativeHierarchy_mem_odStage hβγ)
    ![] (fun i ↦ Fin.elim0 i)
  have hYEq : Y = β := by
    apply mem_ext
    intro z
    rw [hYSpec z]
    have hOrdDef : Semiformula.Evalbm V (z :> ![]) IsOrdinal.dfn ↔ IsOrdinal z := by
      simp [IsOrdinal.defined.eval_iff]
    rw [hOrdDef]
    constructor
    · rintro ⟨hzV, hzOrd⟩
      exact (ordinal_mem_cumulativeHierarchy_iff hβ hzOrd).mp hzV
    · intro hzβ
      exact ⟨ordinal_subset_cumulativeHierarchy hβ z hzβ, hβ.of_mem hzβ⟩
  exact hYEq ▸ hYMem

/-- Canonical definable well-ordering on `odStage γ = godelClosure {V_β | β ∈ γ}`. -/
noncomputable def odStageOrder (γ : V) : V :=
  godelOrderingHullOrder (cumulativeStagesOrder γ) (cumulativeStagesBelow γ)

instance odStageOrder.definable : ℒₛₑₜ-function₁[V] odStageOrder := by
  unfold odStageOrder
  definability

theorem odStageOrder_isWellOrderOn {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (odStageOrder γ) (odStage γ) :=
  godelOrderingHullOrder_isWellOrderOn (cumulativeStagesOrder_isWellOrderOn hγ)

/-! ### The Internal Class `OD` (`IsOrdinalDefinable`) and Its Definable Well-Ordering -/

/-- Internal definition of the class `OD`: sets belonging to the Gödel-operation closure of
`{V_β | β ∈ γ}` for some ordinal `γ`. -/
def IsOrdinalDefinable (x : V) : Prop :=
  ∃ γ : V, IsOrdinal γ ∧ x ∈ odStage γ

instance IsOrdinalDefinable.definable : ℒₛₑₜ-predicate[V] IsOrdinalDefinable := by
  unfold IsOrdinalDefinable
  definability

theorem isOrdinalDefinable_cumulativeHierarchy {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinable (cumulativeHierarchy β) :=
  ⟨succ β, hβ.succ, cumulativeHierarchy_mem_odStage (mem_succ_self β)⟩

theorem isOrdinalDefinable_of_isOrdinal {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinable β :=
  ⟨succ β, hβ.succ, ordinal_mem_odStage hβ (mem_succ_self β)⟩

theorem isOrdinalDefinable_isClosedUnderGodelOperations :
    IsClosedUnderGodelOperations (IsOrdinalDefinable (V := V)) := by
  have hBinary (i : Fin 5) {a b : V} (ha : IsOrdinalDefinable a) (hb : IsOrdinalDefinable b) :
      IsOrdinalDefinable (godelBinaryOperation i a b) := by
    obtain ⟨α, hα, haα⟩ := ha
    obtain ⟨β, hβ, hbβ⟩ := hb
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β, hMax, (odStage_closed (ordinalMax α β)).binaryOperation i
      (odStage_mono (subset_union_left α β) a haα)
      (odStage_mono (subset_union_right α β) b hbβ)⟩
  have hUnary (i : Fin 5) {a : V} (ha : IsOrdinalDefinable a) :
      IsOrdinalDefinable (godelUnaryOperation i a) := by
    obtain ⟨α, hα, haα⟩ := ha
    exact ⟨α, hα, (odStage_closed α).unaryOperation i haα⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact hBinary 0 ha hb
  · intro a b ha hb; exact hBinary 1 ha hb
  · intro a b ha hb; exact hBinary 2 ha hb
  · intro a b ha hb; exact hBinary 3 ha hb
  · intro a b ha hb; exact hBinary 4 ha hb
  · intro a ha; exact hUnary 0 ha
  · intro a ha; exact hUnary 1 ha
  · intro a ha; exact hUnary 2 ha
  · intro a ha; exact hUnary 3 ha
  · intro a ha; exact hUnary 4 ha

/-- `γ` is the least ordinal stage `odStage γ` containing `x`. -/
def IsODRank (γ x : V) : Prop :=
  IsOrdinal γ ∧ x ∈ odStage γ ∧ ∀ β ∈ γ, x ∉ odStage β

instance IsODRank.definable : ℒₛₑₜ-relation[V] IsODRank := by
  unfold IsODRank
  definability

theorem existsUnique_isODRank {x : V} (hx : IsOrdinalDefinable x) :
    ∃! γ : V, IsODRank γ x := by
  obtain ⟨γ, hγ, hxγ, hLeast⟩ := exists_least_ordinal_of_exists
    (fun β ↦ x ∈ odStage β) (by definability) hx
  refine ⟨γ, ⟨hγ, hxγ, ?_⟩, ?_⟩
  · intro β hβγ hxβ
    exact mem_irrefl β (hLeast β (hγ.of_mem hβγ) hxβ β hβγ)
  · rintro δ ⟨hδ, hxδ, hMinδ⟩
    letI := hγ
    letI := hδ
    rcases IsOrdinal.mem_trichotomy (α := γ) (β := δ) with hLt | hEq | hGt
    · exact (hMinδ γ hLt hxγ).elim
    · exact hEq.symm
    · exact (mem_irrefl δ (hLeast δ hδ hxδ δ hGt)).elim

/-- Least Gödel-closure ordinal stage containing `x` (returning `0` off `OD`). -/
noncomputable def odRank (x : V) : V := by
  classical
  exact if h : IsOrdinalDefinable x then Classical.choose! (existsUnique_isODRank h) else 0

theorem odRank_spec {x : V} (hx : IsOrdinalDefinable x) : IsODRank (odRank x) x := by
  simp only [odRank, dif_pos hx]
  exact Classical.choose!_spec (existsUnique_isODRank hx)

theorem odRank_eq_of_isODRank {γ x : V} (h : IsODRank γ x) : odRank x = γ := by
  have hx : IsOrdinalDefinable x := ⟨γ, h.1, h.2.1⟩
  exact (existsUnique_isODRank hx).unique (odRank_spec hx) h

instance odRank.definable : ℒₛₑₜ-function₁[V] odRank := by
  have hd : ℒₛₑₜ-relation[V] (fun γ x ↦
      IsODRank γ x ∨ (¬ IsOrdinalDefinable x ∧ γ = 0)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = odRank (v 1) ↔ _
  by_cases hx : IsOrdinalDefinable (v 1)
  · constructor
    · intro hEq; rw [hEq]; exact Or.inl (odRank_spec hx)
    · rintro (hR | ⟨hNot, _⟩)
      · exact (odRank_eq_of_isODRank hR).symm
      · exact (hNot hx).elim
  · unfold odRank
    rw [dif_neg hx]
    constructor
    · intro hEq; exact Or.inr ⟨hx, hEq⟩
    · rintro (hR | ⟨_, hEq⟩)
      · exact (hx ⟨v 0, hR.1, hR.2.1⟩).elim
      · exact hEq

/-- The canonical definable strict class well-ordering of `OD`: ordered first by least
stage `odRank`, then by the canonical Gödel-closure well-order `odStageOrder`. -/
def odLess (x y : V) : Prop :=
  ∃ α β : V, IsODRank α x ∧ IsODRank β y ∧
    (α ∈ β ∨ (α = β ∧ ⟨x, y⟩ₖ ∈ odStageOrder α))

instance odLess.definable : ℒₛₑₜ-relation[V] odLess := by
  unfold odLess
  definability

theorem odLess_support {x y : V} (h : odLess x y) :
    IsOrdinalDefinable x ∧ IsOrdinalDefinable y := by
  obtain ⟨α, β, hα, hβ, _⟩ := h
  exact ⟨⟨α, hα.1, hα.2.1⟩, ⟨β, hβ.1, hβ.2.1⟩⟩

theorem odLess_iff {x y : V} (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y) :
    odLess x y ↔
      odRank x ∈ odRank y ∨ (odRank x = odRank y ∧ ⟨x, y⟩ₖ ∈ odStageOrder (odRank x)) := by
  constructor
  · rintro ⟨α, β, hα, hβ, hOrd⟩
    rw [odRank_eq_of_isODRank hα, odRank_eq_of_isODRank hβ]
    exact hOrd
  · intro hOrd
    exact ⟨odRank x, odRank y, odRank_spec hx, odRank_spec hy, hOrd⟩

theorem odLess_irrefl (x : V) : ¬ odLess x x := by
  intro h
  have hx := (odLess_support h).1
  rcases (odLess_iff hx hx).mp h with hLt | ⟨_, hPair⟩
  · exact mem_irrefl _ hLt
  · exact (odStageOrder_isWellOrderOn (odRank_spec hx).1).1.irrefl (odRank_spec hx).2.1 hPair

theorem odLess_trans {x y z : V} (hxy : odLess x y) (hyz : odLess y z) : odLess x z := by
  have hx := (odLess_support hxy).1
  have hy := (odLess_support hxy).2
  have hz := (odLess_support hyz).2
  have h1 := (odLess_iff hx hy).mp hxy
  have h2 := (odLess_iff hy hz).mp hyz
  apply (odLess_iff hx hz).mpr
  rcases h1 with hLt1 | ⟨hEq1, hP1⟩
  · rcases h2 with hLt2 | ⟨hEq2, _⟩
    · exact Or.inl ((odRank_spec hz).1.transitive _ hLt2 _ hLt1)
    · exact Or.inl (hEq2 ▸ hLt1)
  · rcases h2 with hLt2 | ⟨hEq2, hP2⟩
    · exact Or.inl (hEq1.symm ▸ hLt2)
    · refine Or.inr ⟨hEq1.trans hEq2, ?_⟩
      have hWO := odStageOrder_isWellOrderOn (odRank_spec hx).1
      rw [← hEq1] at hP2
      exact hWO.1.trans (odRank_spec hx).2.1 (hEq1 ▸ (odRank_spec hy).2.1)
        ((hEq1.trans hEq2) ▸ (odRank_spec hz).2.1) hP1 hP2

theorem odLess_asymm {x y : V} (hxy : odLess x y) : ¬ odLess y x :=
  fun hyx ↦ odLess_irrefl x (odLess_trans hxy hyx)

theorem odLess_trichotomy {x y : V} (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y) :
    odLess x y ∨ x = y ∨ odLess y x := by
  letI := (odRank_spec hx).1
  letI := (odRank_spec hy).1
  rcases IsOrdinal.mem_trichotomy (α := odRank x) (β := odRank y) with hLt | hEq | hGt
  · exact Or.inl ((odLess_iff hx hy).mpr (Or.inl hLt))
  · have hWO := odStageOrder_isWellOrderOn (odRank_spec hx).1
    rcases hWO.1.trichotomy (odRank_spec hx).2.1 (hEq ▸ (odRank_spec hy).2.1) with h1 | rfl | h2
    · exact Or.inl ((odLess_iff hx hy).mpr (Or.inr ⟨hEq, h1⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odLess_iff hy hx).mpr (Or.inr ⟨hEq.symm, hEq ▸ h2⟩)))
  · exact Or.inr (Or.inr ((odLess_iff hy hx).mpr (Or.inl hGt)))

theorem odLess_isSetLikeClassRelation :
    IsSetLikeClassRelation (IsOrdinalDefinable (V := V)) odLess := by
  intro x hx
  let E : V := {y ∈ odStage (odRank x) ; odLess y x}
  refine ⟨E, fun y ↦ ?_⟩
  change y ∈ {y ∈ odStage (odRank x) ; odLess y x} ↔ IsOrdinalDefinable y ∧ odLess y x
  rw [mem_sep_iff]
  constructor
  · rintro ⟨hyM, hLess⟩
    exact ⟨⟨odRank x, (odRank_spec hx).1, hyM⟩, hLess⟩
  · rintro ⟨hy, hLess⟩
    refine ⟨?_, hLess⟩
    rcases (odLess_iff hy hx).mp hLess with hLt | ⟨hEq, _⟩
    · exact odStage_mono ((odRank_spec hx).1.transitive (odRank y) hLt) y (odRank_spec hy).2.1
    · exact hEq ▸ (odRank_spec hy).2.1

theorem odLess_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (IsOrdinalDefinable (V := V)) odLess := by
  refine ⟨odLess_isSetLikeClassRelation, ?_⟩
  intro A hA ⟨a₀, ha₀⟩
  obtain ⟨γ, hγ, ⟨a₁, ha₁, hRank₁⟩, hLeastγ⟩ := exists_least_ordinal_of_exists
    (fun β ↦ ∃ a ∈ A, odRank a = β) (by definability)
    ⟨odRank a₀, (odRank_spec (hA a₀ ha₀)).1, a₀, ha₀, rfl⟩
  let B : V := {a ∈ A ; odRank a = γ}
  have hBSub : B ⊆ odStage γ := by
    intro a ha
    obtain ⟨haA, haR⟩ := mem_sep_iff.mp ha
    exact haR ▸ (odRank_spec (hA a haA)).2.1
  have hBNe : B ≠ ∅ :=
    ne_empty_iff_isNonempty.mpr ⟨⟨a₁, mem_sep_iff.mpr ⟨ha₁, hRank₁⟩⟩⟩
  obtain ⟨m, hmB, hLeastM⟩ := (odStageOrder_isWellOrderOn hγ).2 B hBSub hBNe
  obtain ⟨hmA, hmR⟩ := mem_sep_iff.mp hmB
  refine ⟨m, hmA, fun y hyA hyLess ↦ ?_⟩
  have hy := hA y hyA
  have hm := hA m hmA
  rcases (odLess_iff hy hm).mp hyLess with hLt | ⟨hEq, hPair⟩
  · rw [hmR] at hLt
    exact mem_irrefl (odRank y) (hLeastγ (odRank y) (odRank_spec hy).1 ⟨y, hyA, rfl⟩ _ hLt)
  · have hyB : y ∈ B := mem_sep_iff.mpr ⟨hyA, hEq.trans hmR⟩
    rcases hLeastM y hyB with rfl | hmPair
    · exact odLess_irrefl y hyLess
    · rw [hEq.trans hmR] at hPair
      exact (odStageOrder_isWellOrderOn hγ).1.asymm (hBSub m hmB) (hBSub y hyB) hmPair hPair

theorem odLess_isExtensionalClassRelation :
    IsExtensionalClassRelation (IsOrdinalDefinable (V := V)) odLess := by
  intro x hx y hy hEq
  rcases odLess_trichotomy hx hy with hxy | rfl | hyx
  · exact (odLess_irrefl x ((hEq x hx).mpr hxy)).elim
  · rfl
  · exact (odLess_irrefl y ((hEq y hy).mp hyx)).elim

/-! ### Definable Class Injection `odOrdinalIndex : OD ↪ Ord` -/

/-- Canonical ordinal index of each `OD` set, obtained as the Mostowski collapse of
`(IsOrdinalDefinable, odLess)`. -/
noncomputable def odOrdinalIndex : V → V :=
  transitiveCollapse IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable odLess_isWellFoundedClassRelation

instance odOrdinalIndex.definable : ℒₛₑₜ-function₁[V] odOrdinalIndex :=
  transitiveCollapse.definable IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable odLess_isWellFoundedClassRelation

theorem mem_odOrdinalIndex {x z : V} (hx : IsOrdinalDefinable x) :
    z ∈ odOrdinalIndex x ↔ ∃ y : V, IsOrdinalDefinable y ∧ odLess y x ∧ z = odOrdinalIndex y :=
  mem_transitiveCollapse IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable odLess_isWellFoundedClassRelation hx

theorem odOrdinalIndex_injective {x y : V}
    (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y)
    (hEq : odOrdinalIndex x = odOrdinalIndex y) : x = y :=
  transitiveCollapse_injective IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable
    odLess_isWellFoundedClassRelation odLess_isExtensionalClassRelation x hx y hy hEq

theorem odOrdinalIndex_mem_iff {x y : V}
    (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y) :
    odLess x y ↔ odOrdinalIndex x ∈ odOrdinalIndex y :=
  transitiveCollapse_rel_iff_mem IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable
    odLess_isWellFoundedClassRelation odLess_isExtensionalClassRelation hx hy

/-- Every value `odOrdinalIndex x` for `x ∈ OD` is an ordinal. -/
theorem odOrdinalIndex_isOrdinal {x : V} (hx : IsOrdinalDefinable x) :
    IsOrdinal (odOrdinalIndex x) := by
  apply isOrdinal_iff.mpr
  refine ⟨⟨?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨u, hu, hux, rfl⟩ := (mem_odOrdinalIndex hx).mp ha
    obtain ⟨w, hw, hwu, rfl⟩ := (mem_odOrdinalIndex hu).mp hb
    exact (mem_odOrdinalIndex hx).mpr ⟨w, hw, odLess_trans hwu hux, rfl⟩
  · intro a ha b hb
    obtain ⟨u, hu, _, rfl⟩ := (mem_odOrdinalIndex hx).mp ha
    obtain ⟨w, hw, _, rfl⟩ := (mem_odOrdinalIndex hx).mp hb
    rcases odLess_trichotomy hu hw with hLt | rfl | hGt
    · exact Or.inl ((odOrdinalIndex_mem_iff hu hw).mp hLt)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odOrdinalIndex_mem_iff hw hu).mp hGt))

/-! ### Parameter-Free First-Order Definitions (`Semisentence ℒₛₑₜ`) for `OD` -/

private instance godelClosure.defined :
    ℒₛₑₜ-function₁[V] godelClosure via godelClosureFormula :=
  ⟨fun v ↦ eval_godelClosureFormula v Empty.elim⟩

private instance godelOrderingHullOrder.defined :
    ℒₛₑₜ-function₂[V] godelOrderingHullOrder via godelOrderingHullOrderFormula :=
  ⟨fun v ↦ eval_godelOrderingHullOrderFormula v Empty.elim⟩

def IsCumulativeStagesBelow (S γ : V) : Prop :=
  IsOrdinal γ ∧ S = cumulativeStagesBelow γ

def IsCumulativeStagesBelow.dfn : Semisentence ℒₛₑₜ 2 := f“S γ.
  !IsOrdinal.dfn γ ∧ ∀ Y, Y ∈ S ↔ ∃ β ∈ γ, !IsCumulativeHierarchyValue.dfn Y β”

instance IsCumulativeStagesBelow.defined :
    ℒₛₑₜ-relation[V] IsCumulativeStagesBelow via IsCumulativeStagesBelow.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsCumulativeStagesBelow.dfn ↔
      IsOrdinal (v 1) ∧ ∀ Y : V, Y ∈ v 0 ↔ ∃ β ∈ v 1, IsCumulativeHierarchyValue Y β := by
    simp [IsCumulativeStagesBelow.dfn]
  rw [hRaw]
  change (IsOrdinal (v 1) ∧ ∀ Y : V, Y ∈ v 0 ↔ ∃ β ∈ v 1, IsCumulativeHierarchyValue Y β) ↔
    IsOrdinal (v 1) ∧ v 0 = cumulativeStagesBelow (v 1)
  refine and_congr_right fun hγ ↦ ?_
  rw [mem_ext_iff]
  refine forall_congr' fun Y ↦ iff_congr Iff.rfl ?_
  rw [mem_cumulativeStagesBelow]
  exact exists_congr fun β ↦ and_congr_right fun hβγ ↦ by
    simp [IsCumulativeHierarchyValue, hγ.of_mem hβγ]

def IsCumulativeStagesOrder (R γ : V) : Prop :=
  IsOrdinal γ ∧ R = cumulativeStagesOrder γ

def IsCumulativeStagesOrder.dfn : Semisentence ℒₛₑₜ 2 := f“R γ.
  !IsOrdinal.dfn γ ∧ ∀ p, p ∈ R ↔
    ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ ∃ X, ∃ Y,
      !IsCumulativeHierarchyValue.dfn X α ∧ !IsCumulativeHierarchyValue.dfn Y β ∧
      p = !kpair.dfn X Y”

instance IsCumulativeStagesOrder.defined :
    ℒₛₑₜ-relation[V] IsCumulativeStagesOrder via IsCumulativeStagesOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsCumulativeStagesOrder.dfn ↔
      IsOrdinal (v 1) ∧ ∀ p : V, p ∈ v 0 ↔
        ∃ α ∈ v 1, ∃ β ∈ v 1, α ∈ β ∧ ∃ X Y : V,
          IsCumulativeHierarchyValue X α ∧ IsCumulativeHierarchyValue Y β ∧ p = ⟨X, Y⟩ₖ := by
    simp [IsCumulativeStagesOrder.dfn]
  rw [hRaw]
  change (IsOrdinal (v 1) ∧ ∀ p : V, p ∈ v 0 ↔
      ∃ α ∈ v 1, ∃ β ∈ v 1, α ∈ β ∧ ∃ X Y : V,
        IsCumulativeHierarchyValue X α ∧ IsCumulativeHierarchyValue Y β ∧ p = ⟨X, Y⟩ₖ) ↔
    IsOrdinal (v 1) ∧ v 0 = cumulativeStagesOrder (v 1)
  refine and_congr_right fun hγ ↦ ?_
  rw [mem_ext_iff]
  refine forall_congr' fun p ↦ iff_congr Iff.rfl ?_
  simp only [cumulativeStagesOrder, mem_sep_iff, mem_prod_iff, mem_cumulativeStagesBelow]
  constructor
  · rintro ⟨α, hαγ, β, hβγ, hαβ, X, Y, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩
    exact ⟨⟨cumulativeHierarchy α, ⟨α, hαγ, rfl⟩, cumulativeHierarchy β, ⟨β, hβγ, rfl⟩, rfl⟩,
      α, hαγ, β, hβγ, hαβ, rfl⟩
  · rintro ⟨_, α, hαγ, β, hβγ, hαβ, rfl⟩
    exact ⟨α, hαγ, β, hβγ, hαβ, cumulativeHierarchy α, cumulativeHierarchy β,
      ⟨hγ.of_mem hαγ, rfl⟩, ⟨hγ.of_mem hβγ, rfl⟩, rfl⟩

def IsODStage (M γ : V) : Prop :=
  IsOrdinal γ ∧ M = odStage γ

def IsODStage.dfn : Semisentence ℒₛₑₜ 2 := f“M γ.
  !IsOrdinal.dfn γ ∧ ∃ S, !IsCumulativeStagesBelow.dfn S γ ∧ !godelClosureFormula M S”

instance IsODStage.defined : ℒₛₑₜ-relation[V] IsODStage via IsODStage.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODStage.dfn, IsODStage, IsCumulativeStagesBelow, odStage]

def IsODStageOrder (W γ : V) : Prop :=
  IsOrdinal γ ∧ W = odStageOrder γ

def IsODStageOrder.dfn : Semisentence ℒₛₑₜ 2 := f“W γ.
  !IsOrdinal.dfn γ ∧ ∃ R, ∃ S,
    !IsCumulativeStagesOrder.dfn R γ ∧ !IsCumulativeStagesBelow.dfn S γ ∧
    !godelOrderingHullOrderFormula W R S”

instance IsODStageOrder.defined : ℒₛₑₜ-relation[V] IsODStageOrder via IsODStageOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODStageOrder.dfn, IsODStageOrder, IsCumulativeStagesOrder,
    IsCumulativeStagesBelow, odStageOrder]

def IsOrdinalDefinable.dfn : Semisentence ℒₛₑₜ 1 := f“x.
  ∃ γ, ∃ M, !IsODStage.dfn M γ ∧ x ∈ M”

instance IsOrdinalDefinable.defined :
    ℒₛₑₜ-predicate[V] IsOrdinalDefinable via IsOrdinalDefinable.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsOrdinalDefinable.dfn, IsOrdinalDefinable, IsODStage]

def IsODRank.dfn : Semisentence ℒₛₑₜ 2 := f“γ x.
  (∃ M, !IsODStage.dfn M γ ∧ x ∈ M) ∧ ∀ β ∈ γ, ∀ N, !IsODStage.dfn N β → x ∉ N”

instance IsODRank.defined : ℒₛₑₜ-relation[V] IsODRank via IsODRank.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsODRank.dfn ↔
      (∃ M : V, IsODStage M (v 0) ∧ v 1 ∈ M) ∧
        ∀ β ∈ v 0, ∀ N : V, IsODStage N β → v 1 ∉ N := by
    simp [IsODRank.dfn]
  rw [hRaw]
  change ((∃ M : V, IsODStage M (v 0) ∧ v 1 ∈ M) ∧
      ∀ β ∈ v 0, ∀ N : V, IsODStage N β → v 1 ∉ N) ↔
    IsOrdinal (v 0) ∧ v 1 ∈ odStage (v 0) ∧ ∀ β ∈ v 0, v 1 ∉ odStage β
  constructor
  · rintro ⟨⟨M, ⟨hγ, rfl⟩, hxM⟩, hMin⟩
    exact ⟨hγ, hxM, fun β hβγ hxβ ↦ hMin β hβγ (odStage β) ⟨hγ.of_mem hβγ, rfl⟩ hxβ⟩
  · rintro ⟨hγ, hxγ, hMin⟩
    refine ⟨⟨odStage (v 0), ⟨hγ, rfl⟩, hxγ⟩, ?_⟩
    rintro β hβγ N ⟨_, rfl⟩ hxβ
    exact hMin β hβγ hxβ

def odLess.dfn : Semisentence ℒₛₑₜ 2 := f“x y.
  ∃ α, ∃ β, !IsODRank.dfn α x ∧ !IsODRank.dfn β y ∧
    (α ∈ β ∨ (α = β ∧ ∃ W, !IsODStageOrder.dfn W α ∧ !kpair.dfn x y ∈ W))”

instance odLess.defined : ℒₛₑₜ-relation[V] odLess via odLess.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v odLess.dfn ↔
      ∃ α β : V, IsODRank α (v 0) ∧ IsODRank β (v 1) ∧
        (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODStageOrder W α ∧ ⟨v 0, v 1⟩ₖ ∈ W)) := by
    simp [odLess.dfn]
  rw [hRaw]
  change (∃ α β : V, IsODRank α (v 0) ∧ IsODRank β (v 1) ∧
      (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODStageOrder W α ∧ ⟨v 0, v 1⟩ₖ ∈ W))) ↔
    ∃ α β : V, IsODRank α (v 0) ∧ IsODRank β (v 1) ∧
      (α ∈ β ∨ (α = β ∧ ⟨v 0, v 1⟩ₖ ∈ odStageOrder α))
  refine exists_congr fun α ↦ exists_congr fun β ↦
    and_congr_right fun hα ↦ and_congr_right fun _ ↦
      or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨W, ⟨_, rfl⟩, hMem⟩
    exact hMem
  · intro hMem
    exact ⟨odStageOrder α, ⟨hα.1, rfl⟩, hMem⟩

/-! ### Parameter-Free Characterization of `odOrdinalIndex` and Equivalence with External OD -/

/-- The relation `ξ = odOrdinalIndex x` restricted to `x ∈ OD`. -/
def IsODOrdinalIndex (ξ x : V) : Prop :=
  IsOrdinalDefinable x ∧ ξ = odOrdinalIndex x

def IsODOrdinalIndex.dfn : Semisentence ℒₛₑₜ 2 := f“ξ x.
  !IsOrdinalDefinable.dfn x ∧ !IsOrdinal.dfn ξ ∧
    ∃ f, !IsFunction.dfn f ∧
      (∀ y, y ∈ !domain.dfn f ↔ !odLess.dfn y x) ∧
      (∀ z, z ∈ !range.dfn f ↔ z ∈ ξ) ∧
      ∀ a ∈ !domain.dfn f, ∀ b ∈ !domain.dfn f,
        !odLess.dfn a b ↔ !value.dfn f a ∈ !value.dfn f b”

theorem isODOrdinalIndex_iff_exists_iso {ξ x : V} :
    IsODOrdinalIndex ξ x ↔
      IsOrdinalDefinable x ∧ IsOrdinal ξ ∧
        ∃ f : V, IsFunction f ∧
          (∀ y, y ∈ domain f ↔ odLess y x) ∧
          (∀ z, z ∈ range f ↔ z ∈ ξ) ∧
          ∀ a ∈ domain f, ∀ b ∈ domain f, odLess a b ↔ f ‘ a ∈ f ‘ b := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, odOrdinalIndex_isOrdinal hx, ?_⟩
    let I := relationExtensionSet IsOrdinalDefinable odLess
      odLess_isWellFoundedClassRelation.setLike x
    let f := classFunctionRestriction odOrdinalIndex odOrdinalIndex.definable I
    have hDom (y : V) : y ∈ domain f ↔ odLess y x := by
      rw [domain_classFunctionRestriction, mem_relationExtensionSet]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, (odLess_support h).1, h⟩⟩
    have hRan : range f = odOrdinalIndex x :=
      (transitiveCollapse_eq IsOrdinalDefinable odLess
        IsOrdinalDefinable.definable odLess.definable
        odLess_isWellFoundedClassRelation hx).symm
    have hfVal (a : V) (ha : a ∈ domain f) : f ‘ a = odOrdinalIndex a := by
      have haI : a ∈ I := by rwa [domain_classFunctionRestriction] at ha
      letI := classFunctionRestriction.isFunction odOrdinalIndex odOrdinalIndex.definable I
      have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
      exact value_eq_of_kpair_mem hfFun (kpair_mem_classFunctionRestriction.mpr ⟨haI, rfl⟩)
    refine ⟨f, classFunctionRestriction.isFunction _ _ _, hDom, fun z ↦ by rw [hRan], ?_⟩
    intro a ha b hb
    rw [hfVal a ha, hfVal b hb]
    exact odOrdinalIndex_mem_iff (odLess_support ((hDom a).mp ha)).1
      (odLess_support ((hDom b).mp hb)).1
  · rintro ⟨hx, hξ, f, hf, hDom, hRan, hIso⟩
    refine ⟨hx, ?_⟩
    letI := hf
    have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
    have hAgree : ∀ a ∈ domain f, f ‘ a = odOrdinalIndex a := by
      by_contra hNot
      push_neg at hNot
      let Bad : V := {a ∈ domain f ; f ‘ a ≠ odOrdinalIndex a}
      have hBadSub : ∀ a ∈ Bad, IsOrdinalDefinable a := fun a ha ↦
        (odLess_support ((hDom a).mp (mem_sep_iff.mp ha).1)).1
      have hBadNe : ∃ a, a ∈ Bad := by
        obtain ⟨a, ha, hNe⟩ := hNot
        exact ⟨a, mem_sep_iff.mpr ⟨ha, hNe⟩⟩
      obtain ⟨a, haBad, hMin⟩ :=
        odLess_isWellFoundedClassRelation.minimal Bad hBadSub hBadNe
      obtain ⟨haDom, haNe⟩ := mem_sep_iff.mp haBad
      have haOD : IsOrdinalDefinable a := (odLess_support ((hDom a).mp haDom)).1
      have hLow (b : V) (hbDom : b ∈ domain f) (hba : odLess b a) :
          f ‘ b = odOrdinalIndex b := by
        by_contra hbNe
        exact hMin b (mem_sep_iff.mpr ⟨hbDom, hbNe⟩) hba
      apply haNe
      apply mem_ext
      intro z
      rw [mem_odOrdinalIndex haOD]
      constructor
      · intro hz
        have hfaRan : f ‘ a ∈ range f := value_mem_range hfFun haDom
        have hzRan : z ∈ range f := (hRan z).mpr (hξ.transitive _ ((hRan _).mp hfaRan) z hz)
        obtain ⟨b, hb⟩ := mem_range_iff.mp hzRan
        have hbDom : b ∈ domain f := mem_domain_of_kpair_mem hb
        have hfb : f ‘ b = z := value_eq_of_kpair_mem hfFun hb
        have hba : odLess b a := (hIso b hbDom a haDom).mpr (hfb.symm ▸ hz)
        exact ⟨b, (odLess_support hba).1, hba, hfb.symm.trans (hLow b hbDom hba)⟩
      · rintro ⟨b, _, hba, rfl⟩
        have hbDom : b ∈ domain f := (hDom b).mpr (odLess_trans hba ((hDom a).mp haDom))
        rw [← hLow b hbDom hba]
        exact (hIso b hbDom a haDom).mp hba
    apply mem_ext
    intro z
    rw [mem_odOrdinalIndex hx, ← hRan z]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := mem_range_iff.mp hz
      have haDom : a ∈ domain f := mem_domain_of_kpair_mem ha
      have hfa : f ‘ a = z := value_eq_of_kpair_mem hfFun ha
      exact ⟨a, (odLess_support ((hDom a).mp haDom)).1, (hDom a).mp haDom,
        hfa.symm.trans (hAgree a haDom)⟩
    · rintro ⟨a, _, hax, rfl⟩
      have haDom : a ∈ domain f := (hDom a).mpr hax
      rw [← hAgree a haDom]
      exact value_mem_range hfFun haDom

instance IsODOrdinalIndex.defined :
    ℒₛₑₜ-relation[V] IsODOrdinalIndex via IsODOrdinalIndex.dfn := by
  refine ⟨fun v ↦ ?_⟩
  rw [isODOrdinalIndex_iff_exists_iso]
  simp [IsODOrdinalIndex.dfn]

/-- The single parameter-free formula `x ∈ Z` where `Z` is the unique `OD` set with
canonical ordinal index `ξ`. -/
def odMemberByOrdinal.dfn : Semisentence ℒₛₑₜ 2 := f“x ξ.
  ∃ Z, !IsODOrdinalIndex.dfn ξ Z ∧ x ∈ Z”

theorem eval_odMemberByOrdinal (x ξ : V) :
    (V ⊧/![x, ξ] odMemberByOrdinal.dfn) ↔ ∃ Z : V, IsODOrdinalIndex ξ Z ∧ x ∈ Z := by
  simp [odMemberByOrdinal.dfn]

/-! ### External Ordinal Definability and Myhill–Scott Equivalence -/

/-- A set `X` is externally ordinal-definable if there exists a first-order set-theoretic
formula `φ(x, y₁, …, yₖ)` and ordinals `α₁, …, αₖ` such that `X = {x | V ⊧ φ(x, α₁, …, αₖ)}`. -/
def IsExternallyOrdinalDefinable (X : V) : Prop :=
  ∃ (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 1)) (α : Fin k → V),
    (∀ i, IsOrdinal (α i)) ∧ ∀ x : V, x ∈ X ↔ V ⊧/(x :> α) φ

/-- Every element of `OD` is externally ordinal-definable using a single ordinal parameter
(`odOrdinalIndex X`) and the fixed formula `odMemberByOrdinal.dfn`. -/
theorem IsOrdinalDefinable.externallyOrdinalDefinable {X : V} (hX : IsOrdinalDefinable X) :
    IsExternallyOrdinalDefinable X := by
  refine ⟨1, odMemberByOrdinal.dfn, ![odOrdinalIndex X],
    Fin.cases (odOrdinalIndex_isOrdinal hX) (fun i ↦ Fin.elim0 i), ?_⟩
  intro x
  have hVec : (x :> ![odOrdinalIndex X]) = ![x, odOrdinalIndex X] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [hVec, eval_odMemberByOrdinal]
  constructor
  · intro hxX
    exact ⟨X, ⟨hX, rfl⟩, hxX⟩
  · rintro ⟨Z, ⟨hZ, hIdx⟩, hxZ⟩
    have hEq : Z = X := odOrdinalIndex_injective hZ hX hIdx.symm
    exact hEq ▸ hxZ

/-- Every externally ordinal-definable set belongs to `odStage (succ δ)` for a reflecting
cumulative stage `V_δ` capturing `X` and all ordinal parameters. -/
theorem IsExternallyOrdinalDefinable.ordinalDefinable {X : V}
    (hX : IsExternallyOrdinalDefinable X) : IsOrdinalDefinable X := by
  obtain ⟨k, φ, α, hα, hDef⟩ := hX
  have hBoundOrd : ∀ (m : ℕ) (β : Fin m → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro m β hβ
    induction m with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  obtain ⟨γ₀, hγ₀, hαSub⟩ := hBoundOrd k α hα
  let β₀ := ordinalMax (rank X) γ₀
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal (rank_isOrdinal X) hγ₀
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans (subset_union_left (rank X) γ₀) (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hαMemδ (i : Fin k) : α i ∈ δ := by
    have hSub : α i ⊆ β₀ := subset_trans (hαSub i) (subset_union_right (rank X) γ₀)
    letI := hα i
    letI := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ (α i) hLt
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hαOD (i : Fin k) : α i ∈ odStage (succ δ) :=
    ordinal_mem_odStage (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i)))
  obtain ⟨B, hBMem, hBSpec⟩ := (odStage_closed (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odStage (mem_succ_self δ)) α hαOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> α) (Fin.cases hxV hαMemVδ)
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> α) (Fin.cases hxV hαMemVδ)
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

/-- **Myhill–Scott Theorem:** A set is externally ordinal-definable (definable by a first-order
formula with ordinal parameters) if and only if it belongs to the Gödel-operation closure of
`{V_β | β ∈ γ}` for some ordinal `γ`. -/
theorem isOrdinalDefinable_iff_externallyOrdinalDefinable (X : V) :
    IsOrdinalDefinable X ↔ IsExternallyOrdinalDefinable X :=
  ⟨IsOrdinalDefinable.externallyOrdinalDefinable, IsExternallyOrdinalDefinable.ordinalDefinable⟩

/-- Convenience criterion: any set whose membership is defined by a parameter-free binary
formula `φ(x, α)` at an ordinal parameter `α` is ordinal-definable. -/
theorem isOrdinalDefinable_of_defined_with_ordinal {X α : V} (hα : IsOrdinal α)
    (φ : Semisentence ℒₛₑₜ 2) (hSpec : ∀ x : V, x ∈ X ↔ V ⊧/![x, α] φ) :
    IsOrdinalDefinable X := by
  apply IsExternallyOrdinalDefinable.ordinalDefinable
  refine ⟨1, φ, ![α], Fin.cases hα (fun i ↦ Fin.elim0 i), fun x ↦ ?_⟩
  have hVec : (x :> ![α]) = ![x, α] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [hVec]
  exact hSpec x

end LO.FirstOrder.SetTheory
