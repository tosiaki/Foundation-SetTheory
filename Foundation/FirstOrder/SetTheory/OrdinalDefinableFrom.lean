module

public import Foundation.FirstOrder.SetTheory.OrdinalDefinable
public import Foundation.FirstOrder.SetTheory.WellOrderDisjointSum

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Sets Ordinal-Definable from a Parameter `A` (`OD_A`)

We generalize `OrdinalDefinable.lean` to allow a fixed parameter set `A` in addition to
ordinals:
1. For each ordinal `γ`, let `cumulativeStagesWithParam A γ = insert A {V_β | β ∈ γ}`,
   endowed with its canonical well-ordering `cumulativeStagesWithParamOrder A γ` (extending
   `cumulativeStagesOrder γ` by placing `A` at the top when `A ∉ {V_β | β ∈ γ}`), and let
   `odFromStage A γ = godelClosure (cumulativeStagesWithParam A γ)`.
2. Applying `godelOrderingHullOrder` well-orders every stage `odFromStage A γ`, inducing a
   definable strict class well-ordering `odFromLess A` on `IsOrdinalDefinableFrom A` and a
   definable order-preserving class injection `odFromOrdinalIndex A : OD_A ↪ Ord`.
3. **Myhill–Scott equivalence for `OD_A`** (`isOrdinalDefinableFrom_iff_externallyOrdinalDefinableFrom`):
   a set `X` belongs to `IsOrdinalDefinableFrom A` iff there exists a parameter-free formula
   `φ(x, A, α₁, …, αₖ)` (`Semisentence ℒₛₑₜ (k + 2)`) and ordinals `α₁, …, αₖ` such that
   `∀ x, x ∈ X ↔ V ⊧/(x :> A :> α) φ`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Seed Sets `{V_β | β ∈ γ} ∪ {A}` and Their Canonical Well-Ordering -/

/-- The seed set `{V_β | β ∈ γ} ∪ {A}` of cumulative stages below `γ` together with `A`. -/
noncomputable def cumulativeStagesWithParam (A γ : V) : V :=
  insert A (cumulativeStagesBelow γ)

instance cumulativeStagesWithParam.definable (A : V) :
    ℒₛₑₜ-function₁[V] (cumulativeStagesWithParam A) := by
  unfold cumulativeStagesWithParam
  definability

theorem mem_cumulativeStagesWithParam {A γ Y : V} :
    Y ∈ cumulativeStagesWithParam A γ ↔ Y = A ∨ ∃ β ∈ γ, Y = cumulativeHierarchy β := by
  simp only [cumulativeStagesWithParam, mem_insert, mem_cumulativeStagesBelow]

theorem self_mem_cumulativeStagesWithParam (A γ : V) :
    A ∈ cumulativeStagesWithParam A γ :=
  mem_insert.mpr (Or.inl rfl)

theorem cumulativeStagesBelow_subset_withParam (A γ : V) :
    cumulativeStagesBelow γ ⊆ cumulativeStagesWithParam A γ :=
  fun _ h ↦ mem_insert.mpr (Or.inr h)

theorem cumulativeStagesWithParam_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    cumulativeStagesWithParam A α ⊆ cumulativeStagesWithParam A β := by
  intro Y hY
  rcases mem_insert.mp hY with rfl | hY'
  · exact mem_insert.mpr (Or.inl rfl)
  · exact mem_insert.mpr (Or.inr (cumulativeStagesBelow_mono hαβ Y hY'))

/-- Canonical strict well-ordering on `insert A {V_β | β ∈ γ}`: identical to
`cumulativeStagesOrder γ` when `A ∈ {V_β | β ∈ γ}`, and otherwise placing `A` strictly
after every `V_β` (`β ∈ γ`). -/
noncomputable def cumulativeStagesWithParamOrder (A γ : V) : V :=
  {p ∈ cumulativeStagesWithParam A γ ×ˢ cumulativeStagesWithParam A γ ;
    p ∈ cumulativeStagesOrder γ ∨
      (A ∉ cumulativeStagesBelow γ ∧ ∃ X ∈ cumulativeStagesBelow γ, p = ⟨X, A⟩ₖ)}

instance cumulativeStagesWithParamOrder.definable (A : V) :
    ℒₛₑₜ-function₁[V] (cumulativeStagesWithParamOrder A) := by
  have hd : ℒₛₑₜ-relation[V] (fun R γ ↦ ∀ p : V, p ∈ R ↔
      p ∈ cumulativeStagesWithParam A γ ×ˢ cumulativeStagesWithParam A γ ∧
        (p ∈ cumulativeStagesOrder γ ∨
          (A ∉ cumulativeStagesBelow γ ∧ ∃ X ∈ cumulativeStagesBelow γ, p = ⟨X, A⟩ₖ))) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cumulativeStagesWithParamOrder A (v 1) ↔ _
  simp only [mem_ext_iff, cumulativeStagesWithParamOrder, mem_sep_iff]

theorem cumulativeStagesWithParamOrder_isWellOrderOn (A : V) {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (cumulativeStagesWithParamOrder A γ) (cumulativeStagesWithParam A γ) := by
  by_cases hA : A ∈ cumulativeStagesBelow γ
  · have hCarrier : cumulativeStagesWithParam A γ = cumulativeStagesBelow γ := by
      apply mem_ext; intro Y
      simp only [cumulativeStagesWithParam, mem_insert]
      exact ⟨fun h ↦ h.elim (fun hEq ↦ hEq ▸ hA) id, Or.inr⟩
    have hOrder : cumulativeStagesWithParamOrder A γ = cumulativeStagesOrder γ := by
      apply mem_ext; intro p
      simp only [cumulativeStagesWithParamOrder, mem_sep_iff, hCarrier, hA, not_true_eq_false,
        false_and, or_false]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(cumulativeStagesOrder_isWellOrderOn hγ).1.subset_prod p h, h⟩⟩
    rw [hCarrier, hOrder]
    exact cumulativeStagesOrder_isWellOrderOn hγ
  · have hCarrier : cumulativeStagesWithParam A γ = cumulativeStagesBelow γ ∪ ({A} : V) := by
      apply mem_ext; intro Y
      simp only [cumulativeStagesWithParam, mem_insert, mem_union_iff, mem_singleton_iff, or_comm]
    have hDisj : cumulativeStagesBelow γ ∩ ({A} : V) = ∅ := by
      apply mem_ext; intro Y
      simp only [mem_inter_iff, mem_singleton_iff, not_mem_empty, iff_false]
      rintro ⟨hY, rfl⟩
      exact hA hY
    have hOrder : cumulativeStagesWithParamOrder A γ =
        orderedUnionRel (cumulativeStagesOrder γ) (cumulativeStagesBelow γ) ∅ ({A} : V) := by
      apply mem_ext; intro p
      simp only [cumulativeStagesWithParamOrder, mem_sep_iff, hCarrier, hA, not_false_eq_true,
        true_and]
      constructor
      · rintro ⟨_, hpOrd | ⟨X, hX, rfl⟩⟩
        · obtain ⟨X, hX, Y, hY, rfl⟩ :=
            mem_prod_iff.mp ((cumulativeStagesOrder_isWellOrderOn hγ).1.subset_prod p hpOrd)
          exact kpair_mem_orderedUnionRel_iff.mpr
            ⟨mem_union_iff.mpr (Or.inl hX), mem_union_iff.mpr (Or.inl hY),
              Or.inl ⟨hX, hY, hpOrd⟩⟩
        · exact orderedUnionRel_left_before_right hX (mem_singleton_iff.mpr rfl)
      · intro hp
        have hSub := (orderedUnion_isWellOrderOn (cumulativeStagesOrder_isWellOrderOn hγ)
          (singleton_isWellOrderOn A) hDisj).1.subset_prod p hp
        obtain ⟨X, hX, Y, hY, rfl⟩ := mem_prod_iff.mp hSub
        refine ⟨hSub, ?_⟩
        rcases (kpair_mem_orderedUnionRel_iff.mp hp).2.2 with
          ⟨_, _, hOrd⟩ | ⟨hX', hYA⟩ | ⟨_, _, hEmpty⟩
        · exact Or.inl hOrd
        · rw [mem_singleton_iff.mp hYA]
          exact Or.inr ⟨X, hX', rfl⟩
        · exact (not_mem_empty hEmpty).elim
    rw [hCarrier, hOrder]
    exact orderedUnion_isWellOrderOn (cumulativeStagesOrder_isWellOrderOn hγ)
      (singleton_isWellOrderOn A) hDisj

/-! ### Gödel-Closure Stages `odFromStage A γ` and Canonical Well-Orders -/

/-- The `γ`-th Gödel-closure stage `godelClosure ({V_β | β ∈ γ} ∪ {A})`. -/
noncomputable def odFromStage (A γ : V) : V :=
  godelClosure (cumulativeStagesWithParam A γ)

instance odFromStage.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromStage A) := by
  unfold odFromStage
  definability

theorem odFromStage_closed (A γ : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ odFromStage A γ) :=
  godelClosure_closed (cumulativeStagesWithParam A γ)

theorem odFromStage_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    odFromStage A α ⊆ odFromStage A β :=
  godelClosure_mono (cumulativeStagesWithParam_mono A hαβ)

theorem odStage_subset_odFromStage (A γ : V) :
    odStage γ ⊆ odFromStage A γ :=
  godelClosure_mono (cumulativeStagesBelow_subset_withParam A γ)

theorem self_mem_odFromStage (A γ : V) : A ∈ odFromStage A γ :=
  subset_godelClosure _ _ (self_mem_cumulativeStagesWithParam A γ)

theorem cumulativeHierarchy_mem_odFromStage (A : V) {β γ : V} (hβγ : β ∈ γ) :
    cumulativeHierarchy β ∈ odFromStage A γ :=
  odStage_subset_odFromStage A γ _ (cumulativeHierarchy_mem_odStage hβγ)

theorem ordinal_mem_odFromStage (A : V) {β γ : V} (hβ : IsOrdinal β) (hβγ : β ∈ γ) :
    β ∈ odFromStage A γ :=
  odStage_subset_odFromStage A γ _ (ordinal_mem_odStage hβ hβγ)

/-- Canonical definable well-ordering on `odFromStage A γ`. -/
noncomputable def odFromStageOrder (A γ : V) : V :=
  godelOrderingHullOrder (cumulativeStagesWithParamOrder A γ) (cumulativeStagesWithParam A γ)

instance odFromStageOrder.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromStageOrder A) := by
  unfold odFromStageOrder
  definability

theorem odFromStageOrder_isWellOrderOn (A : V) {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (odFromStageOrder A γ) (odFromStage A γ) :=
  godelOrderingHullOrder_isWellOrderOn (cumulativeStagesWithParamOrder_isWellOrderOn A hγ)

/-! ### The Internal Class `OD_A` (`IsOrdinalDefinableFrom A`) and Its Well-Ordering -/

/-- Internal definition of `OD_A`: sets belonging to `godelClosure ({V_β | β ∈ γ} ∪ {A})`
for some ordinal `γ`. -/
def IsOrdinalDefinableFrom (A x : V) : Prop :=
  ∃ γ : V, IsOrdinal γ ∧ x ∈ odFromStage A γ

instance IsOrdinalDefinableFrom.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsOrdinalDefinableFrom A) := by
  unfold IsOrdinalDefinableFrom
  definability

theorem isOrdinalDefinableFrom_self (A : V) : IsOrdinalDefinableFrom A A :=
  ⟨0, IsOrdinal.zero, self_mem_odFromStage A 0⟩

theorem isOrdinalDefinableFrom_of_isOrdinalDefinable (A : V) {x : V}
    (hx : IsOrdinalDefinable x) : IsOrdinalDefinableFrom A x := by
  obtain ⟨γ, hγ, hxγ⟩ := hx
  exact ⟨γ, hγ, odStage_subset_odFromStage A γ x hxγ⟩

theorem isOrdinalDefinableFrom_of_isOrdinal (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableFrom A β :=
  isOrdinalDefinableFrom_of_isOrdinalDefinable A (isOrdinalDefinable_of_isOrdinal hβ)

theorem isOrdinalDefinableFrom_cumulativeHierarchy (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableFrom A (cumulativeHierarchy β) :=
  isOrdinalDefinableFrom_of_isOrdinalDefinable A (isOrdinalDefinable_cumulativeHierarchy hβ)

theorem isOrdinalDefinableFrom_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsOrdinalDefinableFrom A) := by
  have hBinary (i : Fin 5) {a b : V}
      (ha : IsOrdinalDefinableFrom A a) (hb : IsOrdinalDefinableFrom A b) :
      IsOrdinalDefinableFrom A (godelBinaryOperation i a b) := by
    obtain ⟨α, hα, haα⟩ := ha
    obtain ⟨β, hβ, hbβ⟩ := hb
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β, hMax, (odFromStage_closed A (ordinalMax α β)).binaryOperation i
      (odFromStage_mono A (subset_union_left α β) a haα)
      (odFromStage_mono A (subset_union_right α β) b hbβ)⟩
  have hUnary (i : Fin 5) {a : V} (ha : IsOrdinalDefinableFrom A a) :
      IsOrdinalDefinableFrom A (godelUnaryOperation i a) := by
    obtain ⟨α, hα, haα⟩ := ha
    exact ⟨α, hα, (odFromStage_closed A α).unaryOperation i haα⟩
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

/-- `γ` is the least ordinal stage `odFromStage A γ` containing `x`. -/
def IsODFromRank (A γ x : V) : Prop :=
  IsOrdinal γ ∧ x ∈ odFromStage A γ ∧ ∀ β ∈ γ, x ∉ odFromStage A β

instance IsODFromRank.definable (A : V) : ℒₛₑₜ-relation[V] (IsODFromRank A) := by
  unfold IsODFromRank
  definability

theorem existsUnique_isODFromRank {A x : V} (hx : IsOrdinalDefinableFrom A x) :
    ∃! γ : V, IsODFromRank A γ x := by
  obtain ⟨γ, hγ, hxγ, hLeast⟩ := exists_least_ordinal_of_exists
    (fun β ↦ x ∈ odFromStage A β) (by definability) hx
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

noncomputable def odFromRank (A x : V) : V := by
  classical
  exact if h : IsOrdinalDefinableFrom A x then Classical.choose! (existsUnique_isODFromRank h) else 0

theorem odFromRank_spec {A x : V} (hx : IsOrdinalDefinableFrom A x) :
    IsODFromRank A (odFromRank A x) x := by
  simp only [odFromRank, dif_pos hx]
  exact Classical.choose!_spec (existsUnique_isODFromRank hx)

theorem odFromRank_eq_of_isODFromRank {A γ x : V} (h : IsODFromRank A γ x) :
    odFromRank A x = γ := by
  have hx : IsOrdinalDefinableFrom A x := ⟨γ, h.1, h.2.1⟩
  exact (existsUnique_isODFromRank hx).unique (odFromRank_spec hx) h

instance odFromRank.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromRank A) := by
  have hd : ℒₛₑₜ-relation[V] (fun γ x ↦
      IsODFromRank A γ x ∨ (¬ IsOrdinalDefinableFrom A x ∧ γ = 0)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = odFromRank A (v 1) ↔ _
  by_cases hx : IsOrdinalDefinableFrom A (v 1)
  · constructor
    · intro hEq; rw [hEq]; exact Or.inl (odFromRank_spec hx)
    · rintro (hR | ⟨hNot, _⟩)
      · exact (odFromRank_eq_of_isODFromRank hR).symm
      · exact (hNot hx).elim
  · unfold odFromRank
    rw [dif_neg hx]
    constructor
    · intro hEq; exact Or.inr ⟨hx, hEq⟩
    · rintro (hR | ⟨_, hEq⟩)
      · exact (hx ⟨v 0, hR.1, hR.2.1⟩).elim
      · exact hEq

/-- The canonical definable strict class well-ordering of `OD_A`. -/
def odFromLess (A x y : V) : Prop :=
  ∃ α β : V, IsODFromRank A α x ∧ IsODFromRank A β y ∧
    (α ∈ β ∨ (α = β ∧ ⟨x, y⟩ₖ ∈ odFromStageOrder A α))

instance odFromLess.definable (A : V) : ℒₛₑₜ-relation[V] (odFromLess A) := by
  unfold odFromLess
  definability

theorem odFromLess_support {A x y : V} (h : odFromLess A x y) :
    IsOrdinalDefinableFrom A x ∧ IsOrdinalDefinableFrom A y := by
  obtain ⟨α, β, hα, hβ, _⟩ := h
  exact ⟨⟨α, hα.1, hα.2.1⟩, ⟨β, hβ.1, hβ.2.1⟩⟩

theorem odFromLess_iff {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y) :
    odFromLess A x y ↔
      odFromRank A x ∈ odFromRank A y ∨
        (odFromRank A x = odFromRank A y ∧ ⟨x, y⟩ₖ ∈ odFromStageOrder A (odFromRank A x)) := by
  constructor
  · rintro ⟨α, β, hα, hβ, hOrd⟩
    rw [odFromRank_eq_of_isODFromRank hα, odFromRank_eq_of_isODFromRank hβ]
    exact hOrd
  · intro hOrd
    exact ⟨odFromRank A x, odFromRank A y, odFromRank_spec hx, odFromRank_spec hy, hOrd⟩

theorem odFromLess_irrefl (A x : V) : ¬ odFromLess A x x := by
  intro h
  have hx := (odFromLess_support h).1
  rcases (odFromLess_iff hx hx).mp h with hLt | ⟨_, hPair⟩
  · exact mem_irrefl _ hLt
  · exact (odFromStageOrder_isWellOrderOn A (odFromRank_spec hx).1).1.irrefl
      (odFromRank_spec hx).2.1 hPair

theorem odFromLess_trans {A x y z : V}
    (hxy : odFromLess A x y) (hyz : odFromLess A y z) : odFromLess A x z := by
  have hx := (odFromLess_support hxy).1
  have hy := (odFromLess_support hxy).2
  have hz := (odFromLess_support hyz).2
  have h1 := (odFromLess_iff hx hy).mp hxy
  have h2 := (odFromLess_iff hy hz).mp hyz
  apply (odFromLess_iff hx hz).mpr
  rcases h1 with hLt1 | ⟨hEq1, hP1⟩
  · rcases h2 with hLt2 | ⟨hEq2, _⟩
    · exact Or.inl ((odFromRank_spec hz).1.transitive _ hLt2 _ hLt1)
    · exact Or.inl (hEq2 ▸ hLt1)
  · rcases h2 with hLt2 | ⟨hEq2, hP2⟩
    · exact Or.inl (hEq1.symm ▸ hLt2)
    · refine Or.inr ⟨hEq1.trans hEq2, ?_⟩
      have hWO := odFromStageOrder_isWellOrderOn A (odFromRank_spec hx).1
      rw [← hEq1] at hP2
      exact hWO.1.trans (odFromRank_spec hx).2.1 (hEq1 ▸ (odFromRank_spec hy).2.1)
        ((hEq1.trans hEq2) ▸ (odFromRank_spec hz).2.1) hP1 hP2

theorem odFromLess_trichotomy {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y) :
    odFromLess A x y ∨ x = y ∨ odFromLess A y x := by
  letI := (odFromRank_spec hx).1
  letI := (odFromRank_spec hy).1
  rcases IsOrdinal.mem_trichotomy (α := odFromRank A x) (β := odFromRank A y) with
    hLt | hEq | hGt
  · exact Or.inl ((odFromLess_iff hx hy).mpr (Or.inl hLt))
  · have hWO := odFromStageOrder_isWellOrderOn A (odFromRank_spec hx).1
    rcases hWO.1.trichotomy (odFromRank_spec hx).2.1 (hEq ▸ (odFromRank_spec hy).2.1) with
      h1 | rfl | h2
    · exact Or.inl ((odFromLess_iff hx hy).mpr (Or.inr ⟨hEq, h1⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odFromLess_iff hy hx).mpr (Or.inr ⟨hEq.symm, hEq ▸ h2⟩)))
  · exact Or.inr (Or.inr ((odFromLess_iff hy hx).mpr (Or.inl hGt)))

theorem odFromLess_isSetLikeClassRelation (A : V) :
    IsSetLikeClassRelation (IsOrdinalDefinableFrom A) (odFromLess A) := by
  intro x hx
  let E : V := {y ∈ odFromStage A (odFromRank A x) ; odFromLess A y x}
  refine ⟨E, fun y ↦ ?_⟩
  change y ∈ {y ∈ odFromStage A (odFromRank A x) ; odFromLess A y x} ↔
    IsOrdinalDefinableFrom A y ∧ odFromLess A y x
  rw [mem_sep_iff]
  constructor
  · rintro ⟨hyM, hLess⟩
    exact ⟨⟨odFromRank A x, (odFromRank_spec hx).1, hyM⟩, hLess⟩
  · rintro ⟨hy, hLess⟩
    refine ⟨?_, hLess⟩
    rcases (odFromLess_iff hy hx).mp hLess with hLt | ⟨hEq, _⟩
    · exact odFromStage_mono A ((odFromRank_spec hx).1.transitive (odFromRank A y) hLt) y
        (odFromRank_spec hy).2.1
    · exact hEq ▸ (odFromRank_spec hy).2.1

theorem odFromLess_isWellFoundedClassRelation (A : V) :
    IsWellFoundedClassRelation (IsOrdinalDefinableFrom A) (odFromLess A) := by
  refine ⟨odFromLess_isSetLikeClassRelation A, ?_⟩
  intro S hS ⟨a₀, ha₀⟩
  obtain ⟨γ, hγ, ⟨a₁, ha₁, hRank₁⟩, hLeastγ⟩ := exists_least_ordinal_of_exists
    (fun β ↦ ∃ a ∈ S, odFromRank A a = β) (by definability)
    ⟨odFromRank A a₀, (odFromRank_spec (hS a₀ ha₀)).1, a₀, ha₀, rfl⟩
  let B : V := {a ∈ S ; odFromRank A a = γ}
  have hBSub : B ⊆ odFromStage A γ := by
    intro a ha
    obtain ⟨haS, haR⟩ := mem_sep_iff.mp ha
    exact haR ▸ (odFromRank_spec (hS a haS)).2.1
  have hBNe : B ≠ ∅ :=
    ne_empty_iff_isNonempty.mpr ⟨⟨a₁, mem_sep_iff.mpr ⟨ha₁, hRank₁⟩⟩⟩
  obtain ⟨m, hmB, hLeastM⟩ := (odFromStageOrder_isWellOrderOn A hγ).2 B hBSub hBNe
  obtain ⟨hmS, hmR⟩ := mem_sep_iff.mp hmB
  refine ⟨m, hmS, fun y hyS hyLess ↦ ?_⟩
  have hy := hS y hyS
  have hm := hS m hmS
  rcases (odFromLess_iff hy hm).mp hyLess with hLt | ⟨hEq, hPair⟩
  · rw [hmR] at hLt
    exact mem_irrefl (odFromRank A y)
      (hLeastγ (odFromRank A y) (odFromRank_spec hy).1 ⟨y, hyS, rfl⟩ _ hLt)
  · have hyB : y ∈ B := mem_sep_iff.mpr ⟨hyS, hEq.trans hmR⟩
    rcases hLeastM y hyB with rfl | hmPair
    · exact odFromLess_irrefl A y hyLess
    · rw [hEq.trans hmR] at hPair
      exact (odFromStageOrder_isWellOrderOn A hγ).1.asymm (hBSub m hmB) (hBSub y hyB) hmPair hPair

theorem odFromLess_isExtensionalClassRelation (A : V) :
    IsExtensionalClassRelation (IsOrdinalDefinableFrom A) (odFromLess A) := by
  intro x hx y hy hEq
  rcases odFromLess_trichotomy hx hy with hxy | rfl | hyx
  · exact (odFromLess_irrefl A x ((hEq x hx).mpr hxy)).elim
  · rfl
  · exact (odFromLess_irrefl A y ((hEq y hy).mp hyx)).elim

/-! ### Definable Class Injection `odFromOrdinalIndex A : OD_A ↪ Ord` -/

/-- Canonical ordinal index of each set in `OD_A`, obtained as the Mostowski collapse of
`(IsOrdinalDefinableFrom A, odFromLess A)`. -/
noncomputable def odFromOrdinalIndex (A : V) : V → V :=
  transitiveCollapse (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A)

instance odFromOrdinalIndex.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromOrdinalIndex A) :=
  transitiveCollapse.definable (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A)

theorem mem_odFromOrdinalIndex {A x z : V} (hx : IsOrdinalDefinableFrom A x) :
    z ∈ odFromOrdinalIndex A x ↔
      ∃ y : V, IsOrdinalDefinableFrom A y ∧ odFromLess A y x ∧ z = odFromOrdinalIndex A y :=
  mem_transitiveCollapse (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A) hx

theorem odFromOrdinalIndex_injective {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y)
    (hEq : odFromOrdinalIndex A x = odFromOrdinalIndex A y) : x = y :=
  transitiveCollapse_injective (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A) (odFromLess_isExtensionalClassRelation A)
    x hx y hy hEq

theorem odFromOrdinalIndex_mem_iff {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y) :
    odFromLess A x y ↔ odFromOrdinalIndex A x ∈ odFromOrdinalIndex A y :=
  transitiveCollapse_rel_iff_mem (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A) (odFromLess_isExtensionalClassRelation A) hx hy

/-- Every value `odFromOrdinalIndex A x` for `x ∈ OD_A` is an ordinal. -/
theorem odFromOrdinalIndex_isOrdinal {A x : V} (hx : IsOrdinalDefinableFrom A x) :
    IsOrdinal (odFromOrdinalIndex A x) := by
  apply isOrdinal_iff.mpr
  refine ⟨⟨?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨u, hu, hux, rfl⟩ := (mem_odFromOrdinalIndex hx).mp ha
    obtain ⟨w, hw, hwu, rfl⟩ := (mem_odFromOrdinalIndex hu).mp hb
    exact (mem_odFromOrdinalIndex hx).mpr ⟨w, hw, odFromLess_trans hwu hux, rfl⟩
  · intro a ha b hb
    obtain ⟨u, hu, _, rfl⟩ := (mem_odFromOrdinalIndex hx).mp ha
    obtain ⟨w, hw, _, rfl⟩ := (mem_odFromOrdinalIndex hx).mp hb
    rcases odFromLess_trichotomy hu hw with hLt | rfl | hGt
    · exact Or.inl ((odFromOrdinalIndex_mem_iff hu hw).mp hLt)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odFromOrdinalIndex_mem_iff hw hu).mp hGt))

/-! ### Parameter-Free First-Order Definitions (`Semisentence ℒₛₑₜ`) for `OD_A` -/

private instance godelClosure.definedFrom :
    ℒₛₑₜ-function₁[V] godelClosure via godelClosureFormula :=
  ⟨fun v ↦ eval_godelClosureFormula v Empty.elim⟩

private instance godelOrderingHullOrder.definedFrom :
    ℒₛₑₜ-function₂[V] godelOrderingHullOrder via godelOrderingHullOrderFormula :=
  ⟨fun v ↦ eval_godelOrderingHullOrderFormula v Empty.elim⟩

def IsCumulativeStagesWithParam (S A γ : V) : Prop :=
  IsOrdinal γ ∧ S = cumulativeStagesWithParam A γ

def IsCumulativeStagesWithParam.dfn : Semisentence ℒₛₑₜ 3 := f“S A γ.
  !IsOrdinal.dfn γ ∧ ∃ B, !IsCumulativeStagesBelow.dfn B γ ∧ ∀ Y, Y ∈ S ↔ Y = A ∨ Y ∈ B”

instance IsCumulativeStagesWithParam.defined :
    ℒₛₑₜ-relation₃[V] IsCumulativeStagesWithParam via IsCumulativeStagesWithParam.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsCumulativeStagesWithParam.dfn ↔
      IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesBelow B (v 2) ∧
        ∀ Y : V, Y ∈ v 0 ↔ Y = v 1 ∨ Y ∈ B := by
    simp [IsCumulativeStagesWithParam.dfn]
  rw [hRaw]
  change (IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesBelow B (v 2) ∧
      ∀ Y : V, Y ∈ v 0 ↔ Y = v 1 ∨ Y ∈ B) ↔
    IsOrdinal (v 2) ∧ v 0 = cumulativeStagesWithParam (v 1) (v 2)
  refine and_congr_right fun hγ ↦ ?_
  constructor
  · rintro ⟨B, ⟨_, rfl⟩, hMem⟩
    apply mem_ext; intro Y
    rw [hMem Y, cumulativeStagesWithParam, mem_insert]
  · intro hEq
    refine ⟨cumulativeStagesBelow (v 2), ⟨hγ, rfl⟩, fun Y ↦ ?_⟩
    rw [hEq, cumulativeStagesWithParam, mem_insert]

def IsCumulativeStagesWithParamOrder (R A γ : V) : Prop :=
  IsOrdinal γ ∧ R = cumulativeStagesWithParamOrder A γ

def IsCumulativeStagesWithParamOrder.dfn : Semisentence ℒₛₑₜ 3 := f“R A γ.
  !IsOrdinal.dfn γ ∧ ∃ S, ∃ B, ∃ Q,
    !IsCumulativeStagesWithParam.dfn S A γ ∧
    !IsCumulativeStagesBelow.dfn B γ ∧
    !IsCumulativeStagesOrder.dfn Q γ ∧
    ∀ p, p ∈ R ↔ p ∈ !prod.dfn S S ∧ (p ∈ Q ∨ (A ∉ B ∧ ∃ X ∈ B, p = !kpair.dfn X A))”

instance IsCumulativeStagesWithParamOrder.defined :
    ℒₛₑₜ-relation₃[V] IsCumulativeStagesWithParamOrder via IsCumulativeStagesWithParamOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsCumulativeStagesWithParamOrder.dfn ↔
      IsOrdinal (v 2) ∧ ∃ S B Q : V,
        IsCumulativeStagesWithParam S (v 1) (v 2) ∧
        IsCumulativeStagesBelow B (v 2) ∧
        IsCumulativeStagesOrder Q (v 2) ∧
        ∀ p : V, p ∈ v 0 ↔
          p ∈ S ×ˢ S ∧ (p ∈ Q ∨ (v 1 ∉ B ∧ ∃ X ∈ B, p = ⟨X, v 1⟩ₖ)) := by
    simp [IsCumulativeStagesWithParamOrder.dfn]
  rw [hRaw]
  change (IsOrdinal (v 2) ∧ ∃ S B Q : V,
      IsCumulativeStagesWithParam S (v 1) (v 2) ∧
      IsCumulativeStagesBelow B (v 2) ∧
      IsCumulativeStagesOrder Q (v 2) ∧
      ∀ p : V, p ∈ v 0 ↔
        p ∈ S ×ˢ S ∧ (p ∈ Q ∨ (v 1 ∉ B ∧ ∃ X ∈ B, p = ⟨X, v 1⟩ₖ))) ↔
    IsOrdinal (v 2) ∧ v 0 = cumulativeStagesWithParamOrder (v 1) (v 2)
  refine and_congr_right fun hγ ↦ ?_
  constructor
  · rintro ⟨S, B, Q, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, hMem⟩
    apply mem_ext; intro p
    rw [hMem p, cumulativeStagesWithParamOrder, mem_sep_iff]
  · intro hEq
    refine ⟨cumulativeStagesWithParam (v 1) (v 2), cumulativeStagesBelow (v 2),
      cumulativeStagesOrder (v 2), ⟨hγ, rfl⟩, ⟨hγ, rfl⟩, ⟨hγ, rfl⟩, fun p ↦ ?_⟩
    rw [hEq, cumulativeStagesWithParamOrder, mem_sep_iff]

def IsODFromStage (M A γ : V) : Prop :=
  IsOrdinal γ ∧ M = odFromStage A γ

def IsODFromStage.dfn : Semisentence ℒₛₑₜ 3 := f“M A γ.
  !IsOrdinal.dfn γ ∧ ∃ S, !IsCumulativeStagesWithParam.dfn S A γ ∧ !godelClosureFormula M S”

instance IsODFromStage.defined :
    ℒₛₑₜ-relation₃[V] IsODFromStage via IsODFromStage.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODFromStage.dfn, IsODFromStage, IsCumulativeStagesWithParam, odFromStage]

def IsODFromStageOrder (W A γ : V) : Prop :=
  IsOrdinal γ ∧ W = odFromStageOrder A γ

def IsODFromStageOrder.dfn : Semisentence ℒₛₑₜ 3 := f“W A γ.
  !IsOrdinal.dfn γ ∧ ∃ R, ∃ S,
    !IsCumulativeStagesWithParamOrder.dfn R A γ ∧
    !IsCumulativeStagesWithParam.dfn S A γ ∧
    !godelOrderingHullOrderFormula W R S”

instance IsODFromStageOrder.defined :
    ℒₛₑₜ-relation₃[V] IsODFromStageOrder via IsODFromStageOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODFromStageOrder.dfn, IsODFromStageOrder, IsCumulativeStagesWithParamOrder,
    IsCumulativeStagesWithParam, odFromStageOrder]

def IsOrdinalDefinableFrom.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  ∃ γ, ∃ M, !IsODFromStage.dfn M A γ ∧ x ∈ M”

instance IsOrdinalDefinableFrom.defined :
    ℒₛₑₜ-relation[V] IsOrdinalDefinableFrom via IsOrdinalDefinableFrom.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsOrdinalDefinableFrom.dfn, IsOrdinalDefinableFrom, IsODFromStage]

def IsODFromRank.dfn : Semisentence ℒₛₑₜ 3 := f“A γ x.
  (∃ M, !IsODFromStage.dfn M A γ ∧ x ∈ M) ∧
    ∀ β ∈ γ, ∀ N, !IsODFromStage.dfn N A β → x ∉ N”

instance IsODFromRank.defined :
    ℒₛₑₜ-relation₃[V] IsODFromRank via IsODFromRank.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsODFromRank.dfn ↔
      (∃ M : V, IsODFromStage M (v 0) (v 1) ∧ v 2 ∈ M) ∧
        ∀ β ∈ v 1, ∀ N : V, IsODFromStage N (v 0) β → v 2 ∉ N := by
    simp [IsODFromRank.dfn]
  rw [hRaw]
  change ((∃ M : V, IsODFromStage M (v 0) (v 1) ∧ v 2 ∈ M) ∧
      ∀ β ∈ v 1, ∀ N : V, IsODFromStage N (v 0) β → v 2 ∉ N) ↔
    IsOrdinal (v 1) ∧ v 2 ∈ odFromStage (v 0) (v 1) ∧ ∀ β ∈ v 1, v 2 ∉ odFromStage (v 0) β
  constructor
  · rintro ⟨⟨M, ⟨hγ, rfl⟩, hxM⟩, hMin⟩
    exact ⟨hγ, hxM, fun β hβγ hxβ ↦ hMin β hβγ (odFromStage (v 0) β) ⟨hγ.of_mem hβγ, rfl⟩ hxβ⟩
  · rintro ⟨hγ, hxγ, hMin⟩
    refine ⟨⟨odFromStage (v 0) (v 1), ⟨hγ, rfl⟩, hxγ⟩, ?_⟩
    rintro β hβγ N ⟨_, rfl⟩ hxβ
    exact hMin β hβγ hxβ

def odFromLess.dfn : Semisentence ℒₛₑₜ 3 := f“A x y.
  ∃ α, ∃ β, !IsODFromRank.dfn A α x ∧ !IsODFromRank.dfn A β y ∧
    (α ∈ β ∨ (α = β ∧ ∃ W, !IsODFromStageOrder.dfn W A α ∧ !kpair.dfn x y ∈ W))”

instance odFromLess.defined :
    ℒₛₑₜ-relation₃[V] odFromLess via odFromLess.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v odFromLess.dfn ↔
      ∃ α β : V, IsODFromRank (v 0) α (v 1) ∧ IsODFromRank (v 0) β (v 2) ∧
        (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODFromStageOrder W (v 0) α ∧ ⟨v 1, v 2⟩ₖ ∈ W)) := by
    simp [odFromLess.dfn]
  rw [hRaw]
  change (∃ α β : V, IsODFromRank (v 0) α (v 1) ∧ IsODFromRank (v 0) β (v 2) ∧
      (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODFromStageOrder W (v 0) α ∧ ⟨v 1, v 2⟩ₖ ∈ W))) ↔
    ∃ α β : V, IsODFromRank (v 0) α (v 1) ∧ IsODFromRank (v 0) β (v 2) ∧
      (α ∈ β ∨ (α = β ∧ ⟨v 1, v 2⟩ₖ ∈ odFromStageOrder (v 0) α))
  refine exists_congr fun α ↦ exists_congr fun β ↦
    and_congr_right fun hα ↦ and_congr_right fun _ ↦
      or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨W, ⟨_, rfl⟩, hMem⟩
    exact hMem
  · intro hMem
    exact ⟨odFromStageOrder (v 0) α, ⟨hα.1, rfl⟩, hMem⟩

/-- The ternary relation `ξ = odFromOrdinalIndex A x` restricted to `x ∈ OD_A`. -/
def IsODFromOrdinalIndex (ξ A x : V) : Prop :=
  IsOrdinalDefinableFrom A x ∧ ξ = odFromOrdinalIndex A x

def IsODFromOrdinalIndex.dfn : Semisentence ℒₛₑₜ 3 := f“ξ A x.
  !IsOrdinalDefinableFrom.dfn A x ∧ !IsOrdinal.dfn ξ ∧
    ∃ f, !IsFunction.dfn f ∧
      (∀ y, y ∈ !domain.dfn f ↔ !odFromLess.dfn A y x) ∧
      (∀ z, z ∈ !range.dfn f ↔ z ∈ ξ) ∧
      ∀ a ∈ !domain.dfn f, ∀ b ∈ !domain.dfn f,
        !odFromLess.dfn A a b ↔ !value.dfn f a ∈ !value.dfn f b”

theorem isODFromOrdinalIndex_iff_exists_iso {ξ A x : V} :
    IsODFromOrdinalIndex ξ A x ↔
      IsOrdinalDefinableFrom A x ∧ IsOrdinal ξ ∧
        ∃ f : V, IsFunction f ∧
          (∀ y, y ∈ domain f ↔ odFromLess A y x) ∧
          (∀ z, z ∈ range f ↔ z ∈ ξ) ∧
          ∀ a ∈ domain f, ∀ b ∈ domain f, odFromLess A a b ↔ f ‘ a ∈ f ‘ b := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, odFromOrdinalIndex_isOrdinal hx, ?_⟩
    let I := relationExtensionSet (IsOrdinalDefinableFrom A) (odFromLess A)
      (odFromLess_isWellFoundedClassRelation A).setLike x
    let f := classFunctionRestriction (odFromOrdinalIndex A) (odFromOrdinalIndex.definable A) I
    have hDom (y : V) : y ∈ domain f ↔ odFromLess A y x := by
      rw [domain_classFunctionRestriction, mem_relationExtensionSet]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, (odFromLess_support h).1, h⟩⟩
    have hRan : range f = odFromOrdinalIndex A x :=
      (transitiveCollapse_eq (IsOrdinalDefinableFrom A) (odFromLess A)
        (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
        (odFromLess_isWellFoundedClassRelation A) hx).symm
    have hfVal (a : V) (ha : a ∈ domain f) : f ‘ a = odFromOrdinalIndex A a := by
      have haI : a ∈ I := by rwa [domain_classFunctionRestriction] at ha
      letI := classFunctionRestriction.isFunction (odFromOrdinalIndex A)
        (odFromOrdinalIndex.definable A) I
      have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
      exact value_eq_of_kpair_mem hfFun (kpair_mem_classFunctionRestriction.mpr ⟨haI, rfl⟩)
    refine ⟨f, classFunctionRestriction.isFunction _ _ _, hDom, fun z ↦ by rw [hRan], ?_⟩
    intro a ha b hb
    rw [hfVal a ha, hfVal b hb]
    exact odFromOrdinalIndex_mem_iff (odFromLess_support ((hDom a).mp ha)).1
      (odFromLess_support ((hDom b).mp hb)).1
  · rintro ⟨hx, hξ, f, hf, hDom, hRan, hIso⟩
    refine ⟨hx, ?_⟩
    letI := hf
    have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
    have hAgree : ∀ a ∈ domain f, f ‘ a = odFromOrdinalIndex A a := by
      by_contra hNot
      push_neg at hNot
      let Bad : V := {a ∈ domain f ; f ‘ a ≠ odFromOrdinalIndex A a}
      have hBadSub : ∀ a ∈ Bad, IsOrdinalDefinableFrom A a := fun a ha ↦
        (odFromLess_support ((hDom a).mp (mem_sep_iff.mp ha).1)).1
      have hBadNe : ∃ a, a ∈ Bad := by
        obtain ⟨a, ha, hNe⟩ := hNot
        exact ⟨a, mem_sep_iff.mpr ⟨ha, hNe⟩⟩
      obtain ⟨a, haBad, hMin⟩ :=
        (odFromLess_isWellFoundedClassRelation A).minimal Bad hBadSub hBadNe
      obtain ⟨haDom, haNe⟩ := mem_sep_iff.mp haBad
      have haOD : IsOrdinalDefinableFrom A a := (odFromLess_support ((hDom a).mp haDom)).1
      have hLow (b : V) (hbDom : b ∈ domain f) (hba : odFromLess A b a) :
          f ‘ b = odFromOrdinalIndex A b := by
        by_contra hbNe
        exact hMin b (mem_sep_iff.mpr ⟨hbDom, hbNe⟩) hba
      apply haNe
      apply mem_ext
      intro z
      rw [mem_odFromOrdinalIndex haOD]
      constructor
      · intro hz
        have hfaRan : f ‘ a ∈ range f := value_mem_range hfFun haDom
        have hzRan : z ∈ range f := (hRan z).mpr (hξ.transitive _ ((hRan _).mp hfaRan) z hz)
        obtain ⟨b, hb⟩ := mem_range_iff.mp hzRan
        have hbDom : b ∈ domain f := mem_domain_of_kpair_mem hb
        have hfb : f ‘ b = z := value_eq_of_kpair_mem hfFun hb
        have hba : odFromLess A b a := (hIso b hbDom a haDom).mpr (hfb.symm ▸ hz)
        exact ⟨b, (odFromLess_support hba).1, hba, hfb.symm.trans (hLow b hbDom hba)⟩
      · rintro ⟨b, _, hba, rfl⟩
        have hbDom : b ∈ domain f := (hDom b).mpr (odFromLess_trans hba ((hDom a).mp haDom))
        rw [← hLow b hbDom hba]
        exact (hIso b hbDom a haDom).mp hba
    apply mem_ext
    intro z
    rw [mem_odFromOrdinalIndex hx, ← hRan z]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := mem_range_iff.mp hz
      have haDom : a ∈ domain f := mem_domain_of_kpair_mem ha
      have hfa : f ‘ a = z := value_eq_of_kpair_mem hfFun ha
      exact ⟨a, (odFromLess_support ((hDom a).mp haDom)).1, (hDom a).mp haDom,
        hfa.symm.trans (hAgree a haDom)⟩
    · rintro ⟨a, _, hax, rfl⟩
      have haDom : a ∈ domain f := (hDom a).mpr hax
      rw [← hAgree a haDom]
      exact value_mem_range hfFun haDom

instance IsODFromOrdinalIndex.defined :
    ℒₛₑₜ-relation₃[V] IsODFromOrdinalIndex via IsODFromOrdinalIndex.dfn := by
  refine ⟨fun v ↦ ?_⟩
  rw [isODFromOrdinalIndex_iff_exists_iso]
  simp [IsODFromOrdinalIndex.dfn]

/-- The single parameter-free formula `x ∈ Z` where `Z` is the unique set in `OD_A` with
canonical ordinal index `ξ`. -/
def odFromMemberByOrdinal.dfn : Semisentence ℒₛₑₜ 3 := f“x A ξ.
  ∃ Z, !IsODFromOrdinalIndex.dfn ξ A Z ∧ x ∈ Z”

theorem eval_odFromMemberByOrdinal (x A ξ : V) :
    (V ⊧/![x, A, ξ] odFromMemberByOrdinal.dfn) ↔
      ∃ Z : V, IsODFromOrdinalIndex ξ A Z ∧ x ∈ Z := by
  simp [odFromMemberByOrdinal.dfn]

/-! ### External Ordinal Definability from `A` and Myhill–Scott Equivalence -/

/-- A set `X` is externally ordinal-definable from `A` if there exists a parameter-free
first-order formula `φ(x, A, α₁, …, αₖ)` and ordinals `α₁, …, αₖ` such that
`∀ x, x ∈ X ↔ V ⊧ φ(x, A, α₁, …, αₖ)`. -/
def IsExternallyOrdinalDefinableFrom (A X : V) : Prop :=
  ∃ (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 2)) (α : Fin k → V),
    (∀ i, IsOrdinal (α i)) ∧ ∀ x : V, x ∈ X ↔ V ⊧/(x :> A :> α) φ

/-- Every element of `OD_A` is externally ordinal-definable from `A` using a single ordinal
parameter (`odFromOrdinalIndex A X`) and the fixed formula `odFromMemberByOrdinal.dfn`. -/
theorem IsOrdinalDefinableFrom.externallyOrdinalDefinableFrom {A X : V}
    (hX : IsOrdinalDefinableFrom A X) : IsExternallyOrdinalDefinableFrom A X := by
  refine ⟨1, odFromMemberByOrdinal.dfn, ![odFromOrdinalIndex A X],
    Fin.cases (odFromOrdinalIndex_isOrdinal hX) (fun i ↦ Fin.elim0 i), ?_⟩
  intro x
  have hVec : (x :> A :> ![odFromOrdinalIndex A X]) = ![x, A, odFromOrdinalIndex A X] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m => exact Fin.elim0 m
  rw [hVec, eval_odFromMemberByOrdinal]
  constructor
  · intro hxX
    exact ⟨X, ⟨hX, rfl⟩, hxX⟩
  · rintro ⟨Z, ⟨hZ, hIdx⟩, hxZ⟩
    have hEq : Z = X := odFromOrdinalIndex_injective hZ hX hIdx.symm
    exact hEq ▸ hxZ

/-- Every set externally ordinal-definable from `A` belongs to `odFromStage A (succ δ)` for a
reflecting cumulative stage `V_δ` capturing `X`, `A`, and all ordinal parameters. -/
theorem IsExternallyOrdinalDefinableFrom.ordinalDefinableFrom {A X : V}
    (hX : IsExternallyOrdinalDefinableFrom A X) : IsOrdinalDefinableFrom A X := by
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
  let β₁ := ordinalMax (rank X) (rank A)
  have hβ₁ : IsOrdinal β₁ := ordinalMax_isOrdinal (rank_isOrdinal X) (rank_isOrdinal A)
  let β₀ := ordinalMax β₁ γ₀
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal hβ₁ hγ₀
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans (subset_trans (subset_union_left (rank X) (rank A)) (subset_union_left β₁ γ₀))
        (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hAMemVδ : A ∈ cumulativeHierarchy δ := by
    have hSub : rank A ⊆ β₀ :=
      subset_trans (subset_union_right (rank X) (rank A)) (subset_union_left β₁ γ₀)
    have hLt : rank A ∈ δ := by
      letI := rank_isOrdinal A
      letI := hβ₀
      rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
      · exact hEq ▸ hβ₀δ
      · exact hδ.1.transitive β₀ hβ₀δ (rank A) hLt
    exact (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr hLt
  have hαMemδ (i : Fin k) : α i ∈ δ := by
    have hSub : α i ⊆ β₀ := subset_trans (hαSub i) (subset_union_right β₁ γ₀)
    letI := hα i
    letI := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ (α i) hLt
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hParamsOD : ∀ i : Fin (k + 1), (A :> α) i ∈ odFromStage A (succ δ) :=
    Fin.cases (self_mem_odFromStage A (succ δ))
      (fun i ↦ ordinal_mem_odFromStage A (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i))))
  obtain ⟨B, hBMem, hBSpec⟩ := (odFromStage_closed A (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odFromStage A (mem_succ_self δ)) (A :> α) hParamsOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> A :> α) (Fin.cases hxV (Fin.cases hAMemVδ hαMemVδ))
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> A :> α) (Fin.cases hxV (Fin.cases hAMemVδ hαMemVδ))
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

/-- **Myhill–Scott Theorem for `OD_A`:** A set is definable by a first-order formula with
parameter `A` and ordinal parameters if and only if it belongs to the Gödel-operation closure
of `{V_β | β ∈ γ} ∪ {A}` for some ordinal `γ`. -/
theorem isOrdinalDefinableFrom_iff_externallyOrdinalDefinableFrom (A X : V) :
    IsOrdinalDefinableFrom A X ↔ IsExternallyOrdinalDefinableFrom A X :=
  ⟨IsOrdinalDefinableFrom.externallyOrdinalDefinableFrom,
   IsExternallyOrdinalDefinableFrom.ordinalDefinableFrom⟩

/-- Convenience criterion: any set whose membership is defined by a parameter-free ternary
formula `φ(x, A, α)` at parameter `A` and ordinal `α` belongs to `OD_A`. -/
theorem isOrdinalDefinableFrom_of_defined_with_param_ordinal {A X α : V} (hα : IsOrdinal α)
    (φ : Semisentence ℒₛₑₜ 3) (hSpec : ∀ x : V, x ∈ X ↔ V ⊧/![x, A, α] φ) :
    IsOrdinalDefinableFrom A X := by
  apply IsExternallyOrdinalDefinableFrom.ordinalDefinableFrom
  refine ⟨1, φ, ![α], Fin.cases hα (fun i ↦ Fin.elim0 i), fun x ↦ ?_⟩
  have hVec : (x :> A :> ![α]) = ![x, A, α] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m => exact Fin.elim0 m
  rw [hVec]
  exact hSpec x

end LO.FirstOrder.SetTheory
