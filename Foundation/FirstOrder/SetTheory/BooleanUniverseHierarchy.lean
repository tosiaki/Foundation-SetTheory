module

public import Foundation.FirstOrder.SetTheory.BooleanValuedModel
public import Foundation.FirstOrder.SetTheory.GeneralSuccLimitRecursion
public import Foundation.FirstOrder.SetTheory.WellFoundedClassRecursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### The Boolean-Valued Universe `V^B` and Recursive Atomic Valuations

For a complete Boolean algebra `(B, j, m, c, z, o)` in `ZF` (`[V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]`), we construct:
1. **The cumulative hierarchy `vbStage B α` (`V^B_α`)**:
   - `vbStage B 0 = ∅`
   - `vbStage B (succ α) = {f | ∃ D ⊆ vbStage B α, f ∈ B ^ D}`
   - `vbStage B λ = ⋃_{β < λ} vbStage B β` for limit ordinals `λ`.
   Every `x` in the class `InBooleanUniverse B x` (`V^B`) has a minimal rank `vbRank B x` with
   `x ∈ vbStage B (succ (vbRank B x))` (equivalently `x ∈ vbLayer B (vbRank B x)`), and every
   `t ∈ domain x` lies in `V^B` with `vbRank B t ∈ vbRank B x`.
2. **Well-foundedness of `OrdinalPairLT` on `IsOrdinalPair`** (`ordinalPairLT_isWellFoundedClassRelation`)
   with the three rank-decrease lemmas needed for mutual recursion.
3. **Mutually recursive atomic valuations `vbEqVal` (`‖x = y‖`) and `vbMemVal` (`‖x ∈ y‖`)**:
   constructed by well-founded class recursion (`classRecursion`) over `(IsOrdinalPair, OrdinalPairLT)`,
   mapping each ordinal pair `⟨α, β⟩ₖ` to the pair of internal functions on
   `vbLayer B α ×ˢ vbLayer B β` satisfying:
   - `‖x ∈ y‖ = ⋁_{t ∈ dom y} (‖x = t‖ ∧ y(t))`
   - `‖x = y‖ = (⋀_{t ∈ dom x} (c(x(t)) ∨ ‖t ∈ y‖)) ∧ (⋀_{s ∈ dom y} (c(y(s)) ∨ ‖s ∈ x‖))`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-! ### Part 1: The `V^B` Cumulative Hierarchy -/

/-- One successor step of the `V^B` hierarchy: all internal functions with domain a subset of `X`
and values in `B`. -/
noncomputable def vbSuccStep (B X : V) : V :=
  {f ∈ ℘ (X ×ˢ B) ; IsFunction f}

@[simp] theorem mem_vbSuccStep {B X f : V} :
    f ∈ vbSuccStep B X ↔ f ⊆ X ×ˢ B ∧ IsFunction f := by
  simp [vbSuccStep]

theorem mem_vbSuccStep_iff_domain_range {B X f : V} :
    f ∈ vbSuccStep B X ↔ IsFunction f ∧ domain f ⊆ X ∧ range f ⊆ B := by
  rw [mem_vbSuccStep]
  constructor
  · rintro ⟨hSub, hFun⟩
    exact ⟨hFun, domain_subset_of_subset_prod hSub, range_subset_of_subset_prod hSub⟩
  · rintro ⟨hFun, hDom, hRan⟩
    refine ⟨?_, hFun⟩
    intro p hp
    have hMem : f ∈ range f ^ domain f := IsFunction.mem_function f
    have hpProd : p ∈ domain f ×ˢ range f := (mem_function_iff.mp hMem).1 p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
    exact kpair_mem_iff.mpr ⟨hDom x hx, hRan y hy⟩

theorem mem_vbSuccStep_iff_exists_function {B X f : V} :
    f ∈ vbSuccStep B X ↔ ∃ D : V, D ⊆ X ∧ f ∈ B ^ D := by
  rw [mem_vbSuccStep_iff_domain_range]
  constructor
  · rintro ⟨hFun, hDom, hRan⟩
    exact ⟨domain f, hDom,
      mem_function_of_mem_function_of_subset (IsFunction.mem_function f) hRan⟩
  · rintro ⟨D, hD, hf⟩
    have hFun : IsFunction f := ⟨D, B, hf⟩
    refine ⟨hFun, ?_, range_subset_of_mem_function hf⟩
    exact (domain_eq_of_mem_function hf).symm ▸ hD

theorem vbSuccStep_mono {B X Y : V} (hXY : X ⊆ Y) :
    vbSuccStep B X ⊆ vbSuccStep B Y := by
  intro f hf
  obtain ⟨hFun, hDom, hRan⟩ := mem_vbSuccStep_iff_domain_range.mp hf
  exact mem_vbSuccStep_iff_domain_range.mpr ⟨hFun, subset_trans hDom hXY, hRan⟩

instance vbSuccStep.definable : ℒₛₑₜ-function₂[V] vbSuccStep := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S B X : V ↦
      ∀ f, f ∈ S ↔ f ∈ ℘ (X ×ˢ B) ∧ IsFunction f) := by definability
  apply hd.of_iff
  intro v
  change v 0 = vbSuccStep (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, vbSuccStep, mem_sep_iff]

theorem vbSuccStep_partial_definable (B : V) : ℒₛₑₜ-function₁[V] (vbSuccStep B) :=
  Language.DefinableFunction₂.comp (F := vbSuccStep)
    (Language.DefinableFunction.const B) (Language.DefinableFunction.projection 0)

variable [V ⊧ₘ* 𝗭𝗙]

/-- The `α`-th stage `V^B_α` of the Boolean-valued universe hierarchy. -/
noncomputable def vbStage (B α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep ∅ (vbSuccStep B) sUnion) α

instance vbStage.definable (B : V) : ℒₛₑₜ-function₁[V] (vbStage B) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (generalSuccLimitStep.definable ∅ (vbSuccStep B) sUnion
      (vbSuccStep_partial_definable B) sUnion.definable)

theorem vbStage_zero (B : V) : vbStage B (0 : V) = ∅ :=
  generalSuccLimitValue_zero ∅ (vbSuccStep B) sUnion
    (vbSuccStep_partial_definable B) sUnion.definable

theorem vbStage_succ (B : V) {α : V} (hα : IsOrdinal α) :
    vbStage B (succ α) = vbSuccStep B (vbStage B α) :=
  generalSuccLimitValue_succ ∅ (vbSuccStep B) sUnion
    (vbSuccStep_partial_definable B) sUnion.definable hα

theorem mem_vbStage_limit (B : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ vbStage B α ↔ ∃ β ∈ α, x ∈ vbStage B β := by
  unfold vbStage
  rw [generalSuccLimitValue_limit ∅ (vbSuccStep B) sUnion
    (vbSuccStep_partial_definable B) sUnion.definable hα, mem_sUnion_iff]
  constructor
  · rintro ⟨S, hSRan, hxS⟩
    obtain ⟨β, hβα, rfl⟩ := (mem_range_transfiniteRecursionValueFnReplacementGraph _ _ α S).mp hSRan
    exact ⟨β, hβα, hxS⟩
  · rintro ⟨β, hβα, hxβ⟩
    exact ⟨_, (mem_range_transfiniteRecursionValueFnReplacementGraph _ _ α _).mpr ⟨β, hβα, rfl⟩, hxβ⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinal_cases {α : V} (hα : IsOrdinal α) :
    α = 0 ∨ (∃ β : V, IsOrdinal β ∧ α = succ β) ∨ IsLimitOrdinal α := by
  by_cases h0 : α = 0
  · exact Or.inl h0
  · by_cases hS : ∃ β : V, α = succ β
    · obtain ⟨β, hβEq⟩ := hS
      exact Or.inr (Or.inl ⟨β, hα.of_mem (hβEq.symm ▸ mem_succ_self β), hβEq⟩)
    · exact Or.inr (Or.inr ⟨hα, h0, fun ⟨β, hβ⟩ ↦ hS ⟨β, hβ⟩⟩)

theorem vbStage_mono (B : V) :
    ∀ {α β : V}, IsOrdinal α → IsOrdinal β → α ⊆ β → vbStage B α ⊆ vbStage B β := by
  letI := vbStage.definable B
  have hAll : ∀ β : Ordinal V, ∀ α : V, IsOrdinal α → α ⊆ β.val →
      vbStage B α ⊆ vbStage B β.val := by
    apply transfinite_induction (P := fun β ↦ ∀ α : V, IsOrdinal α → α ⊆ β →
        vbStage B α ⊆ vbStage B β) (by definability)
    intro β ih α hα hαβ
    rcases (IsOrdinal.subset_iff (α := α) (β := β.val)).mp hαβ with rfl | hαMem
    · exact subset_refl _
    · rcases ordinal_cases β.ordinal with h0 | ⟨γ, hγ, hβEq⟩ | hLim
      · rw [h0, zero_def] at hαMem
        exact False.elim (not_mem_empty hαMem)
      · rw [hβEq, vbStage_succ B hγ]
        have hαγ : α ⊆ γ := by
          have hmem : α ∈ succ γ := hβEq ▸ hαMem
          rcases mem_succ_iff.mp hmem with rfl | hlt
          · exact subset_refl _
          · exact (IsOrdinal.subset_iff (α := α) (β := γ)).mpr (Or.inr hlt)
        have hPrev : vbStage B α ⊆ vbStage B γ :=
          ih (IsOrdinal.toOrdinal γ) (Ordinal.lt_def.mpr (by simp [hβEq]))
            α hα hαγ
        -- Show `vbStage B γ ⊆ vbSuccStep B (vbStage B γ)` via cases on `γ`.
        have hStep : vbStage B γ ⊆ vbSuccStep B (vbStage B γ) := by
          rcases ordinal_cases hγ with hγ0 | ⟨δ, hδ, rfl⟩ | hγLim
          · rw [hγ0, vbStage_zero]; exact empty_subset _
          · rw [vbStage_succ B hδ]
            have hδγ : δ ⊆ succ δ := fun u hu ↦ mem_succ_iff.mpr (Or.inr hu)
            have hSub : vbStage B δ ⊆ vbStage B (succ δ) :=
              ih (IsOrdinal.toOrdinal (succ δ))
                (Ordinal.lt_def.mpr (by simp [hβEq]))
                δ hδ hδγ
            rw [vbStage_succ B hδ] at hSub
            exact vbSuccStep_mono hSub
          · intro x hx
            obtain ⟨δ, hδγ, hxδ⟩ := (mem_vbStage_limit B hγLim).mp hx
            have hδ : IsOrdinal δ := hγLim.1.of_mem hδγ
            have hSuccMem : succ δ ∈ γ := hγLim.succ_mem hδγ
            have hSub1 : vbStage B δ ⊆ vbStage B (succ δ) :=
              ih (IsOrdinal.toOrdinal (succ δ))
                (Ordinal.lt_def.mpr (by
                  have hlt : succ δ ∈ β.val := by
                    rw [hβEq]
                    exact mem_succ_iff.mpr (Or.inr hSuccMem)
                  simpa using hlt))
                δ hδ (fun u hu ↦ mem_succ_iff.mpr (Or.inr hu))
            have hSub2 : vbStage B δ ⊆ vbStage B γ :=
              ih (IsOrdinal.toOrdinal γ)
                (Ordinal.lt_def.mpr (by simp [hβEq]))
                δ hδ ((IsOrdinal.subset_iff (α := δ) (β := γ)).mpr (Or.inr hδγ))
            have hxSucc : x ∈ vbSuccStep B (vbStage B δ) :=
              (vbStage_succ B hδ) ▸ hSub1 x hxδ
            exact vbSuccStep_mono hSub2 x hxSucc
        exact subset_trans hPrev hStep
      · intro x hx
        exact (mem_vbStage_limit B hLim).mpr ⟨α, hαMem, hx⟩
  intro α β hα hβ hαβ
  exact hAll (IsOrdinal.toOrdinal β) α hα hαβ

/-- The Boolean-valued universe class `V^B = ⋃_{α ∈ Ord} V^B_α`. -/
def InBooleanUniverse (B x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ vbStage B α

instance InBooleanUniverse.definable (B : V) : ℒₛₑₜ-predicate[V] (InBooleanUniverse B) := by
  letI := vbStage.definable B
  unfold InBooleanUniverse
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem mem_vbStage_inBooleanUniverse {B α x : V} (hα : IsOrdinal α) (hx : x ∈ vbStage B α) :
    InBooleanUniverse B x :=
  ⟨α, hα, hx⟩

theorem exists_least_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    ∃ α : V, IsOrdinal α ∧ x ∈ vbStage B (succ α) ∧ ∀ β ∈ α, x ∉ vbStage B (succ β) := by
  letI := vbStage.definable B
  obtain ⟨γ, hγ, hxγ, hLeast⟩ := exists_least_ordinal_of_exists (P := fun ξ ↦ x ∈ vbStage B ξ)
    (by definability) hx
  rcases ordinal_cases hγ with h0 | ⟨α, hα, rfl⟩ | hLim
  · exact False.elim (not_mem_empty (vbStage_zero B ▸ h0 ▸ hxγ))
  · refine ⟨α, hα, hxγ, ?_⟩
    intro β hβα hxβ
    have hβ : IsOrdinal β := hα.of_mem hβα
    have hSub : succ α ⊆ succ β := hLeast (succ β) (IsOrdinal.succ (α := β)) hxβ
    have hαMem : α ∈ succ β := hSub α (mem_succ_self α)
    rcases mem_succ_iff.mp hαMem with rfl | hαβ
    · exact mem_irrefl α hβα
    · exact mem_irrefl α (hα.toIsTransitive.transitive β hβα α hαβ)
  · obtain ⟨β, hβγ, hxβ⟩ := (mem_vbStage_limit B hLim).mp hxγ
    have hSub : γ ⊆ β := hLeast β (hLim.1.of_mem hβγ) hxβ
    exact False.elim (mem_irrefl β (hSub β hβγ))

/-- The `V^B`-rank of `x`: the least ordinal `α` such that `x ∈ vbStage B (succ α)` (when
`InBooleanUniverse B x`), and `0` otherwise. -/
noncomputable def vbRank (B x : V) : V := by
  classical
  exact if h : InBooleanUniverse B x then Classical.choose (exists_least_vbRank h) else 0

theorem vbRank_spec {B x : V} (hx : InBooleanUniverse B x) :
    IsOrdinal (vbRank B x) ∧ x ∈ vbStage B (succ (vbRank B x)) ∧
      ∀ β ∈ vbRank B x, x ∉ vbStage B (succ β) := by
  classical
  simpa [vbRank, hx] using Classical.choose_spec (exists_least_vbRank hx)

theorem vbRank_eq_zero_of_not_mem {B x : V} (hx : ¬ InBooleanUniverse B x) :
    vbRank B x = 0 := by
  classical
  simp [vbRank, hx]

theorem vbRank_isOrdinal (B x : V) : IsOrdinal (vbRank B x) := by
  classical
  by_cases hx : InBooleanUniverse B x
  · exact (vbRank_spec hx).1
  · rw [vbRank_eq_zero_of_not_mem hx]; exact IsOrdinal.zero

theorem mem_vbStage_succ_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    x ∈ vbStage B (succ (vbRank B x)) :=
  (vbRank_spec hx).2.1

theorem vbRank_eq_iff (B x α : V) :
    α = vbRank B x ↔
      (InBooleanUniverse B x ∧ IsOrdinal α ∧ x ∈ vbStage B (succ α) ∧
        ∀ β ∈ α, x ∉ vbStage B (succ β)) ∨
      (¬ InBooleanUniverse B x ∧ α = 0) := by
  constructor
  · rintro rfl
    by_cases hx : InBooleanUniverse B x
    · exact Or.inl ⟨hx, vbRank_spec hx⟩
    · exact Or.inr ⟨hx, vbRank_eq_zero_of_not_mem hx⟩
  · rintro (⟨hx, hα, hxα, hMin⟩ | ⟨hx, rfl⟩)
    · have hSpec := vbRank_spec hx
      letI : IsOrdinal α := hα
      letI : IsOrdinal (vbRank B x) := hSpec.1
      rcases IsOrdinal.mem_trichotomy (α := α) (β := vbRank B x) with hlt | hEq | hgt
      · exact False.elim (hSpec.2.2 α hlt hxα)
      · exact hEq
      · exact False.elim (hMin (vbRank B x) hgt hSpec.2.1)
    · exact (vbRank_eq_zero_of_not_mem hx).symm

instance vbRank.definable (B : V) : ℒₛₑₜ-function₁[V] (vbRank B) := by
  letI := vbStage.definable B
  letI := InBooleanUniverse.definable B
  have hd : ℒₛₑₜ-relation[V] (fun α x : V ↦
      (InBooleanUniverse B x ∧ IsOrdinal α ∧ x ∈ vbStage B (succ α) ∧
        ∀ β ∈ α, x ∉ vbStage B (succ β)) ∨
      (¬ InBooleanUniverse B x ∧ α = 0)) := by definability
  apply hd.of_iff
  intro v
  exact vbRank_eq_iff B (v 1) (v 0)

theorem vbRank_le_of_mem_succ {B α x : V} (hα : IsOrdinal α) (hx : x ∈ vbStage B (succ α)) :
    vbRank B x ⊆ α := by
  have hxV : InBooleanUniverse B x := ⟨succ α, IsOrdinal.succ (α := α), hx⟩
  have hSpec := vbRank_spec hxV
  letI : IsOrdinal α := hα
  letI : IsOrdinal (vbRank B x) := hSpec.1
  rcases IsOrdinal.mem_trichotomy (α := α) (β := vbRank B x) with hlt | hEq | hgt
  · exact False.elim (hSpec.2.2 α hlt hx)
  · rw [hEq]
  · exact (IsOrdinal.subset_iff (α := vbRank B x) (β := α)).mpr (Or.inr hgt)

theorem vbRank_lt_of_mem_stage {B α x : V} (hα : IsOrdinal α) (hx : x ∈ vbStage B α) :
    vbRank B x ∈ α := by
  rcases ordinal_cases hα with h0 | ⟨β, hβ, rfl⟩ | hLim
  · exact False.elim (not_mem_empty (vbStage_zero B ▸ h0 ▸ hx))
  · have hSub : vbRank B x ⊆ β := vbRank_le_of_mem_succ hβ hx
    letI : IsOrdinal β := hβ
    letI : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
    rcases (IsOrdinal.subset_iff (α := vbRank B x) (β := β)).mp hSub with rfl | hlt
    · exact mem_succ_self _
    · exact mem_succ_iff.mpr (Or.inr hlt)
  · obtain ⟨β, hβα, hxβ⟩ := (mem_vbStage_limit B hLim).mp hx
    have hβ : IsOrdinal β := hLim.1.of_mem hβα
    have hSucc : succ β ∈ α := hLim.succ_mem hβα
    have hSub : vbRank B x ⊆ β := vbRank_le_of_mem_succ hβ
      (vbStage_mono B hβ (IsOrdinal.succ (α := β)) (fun u hu ↦ mem_succ_iff.mpr (Or.inr hu)) x hxβ)
    letI : IsOrdinal β := hβ
    letI : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
    rcases (IsOrdinal.subset_iff (α := vbRank B x) (β := β)).mp hSub with rfl | hlt
    · exact hβα
    · exact hLim.1.toIsTransitive.transitive β hβα _ hlt

theorem isFunction_of_inBooleanUniverse {B x : V} (hx : InBooleanUniverse B x) : IsFunction x := by
  have hxSucc := mem_vbStage_succ_vbRank hx
  rw [vbStage_succ B (vbRank_isOrdinal B x), mem_vbSuccStep] at hxSucc
  exact hxSucc.2

theorem domain_subset_vbStage_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    domain x ⊆ vbStage B (vbRank B x) := by
  have hxSucc := mem_vbStage_succ_vbRank hx
  rw [vbStage_succ B (vbRank_isOrdinal B x), mem_vbSuccStep_iff_domain_range] at hxSucc
  exact hxSucc.2.1

theorem range_subset_of_inBooleanUniverse {B x : V} (hx : InBooleanUniverse B x) :
    range x ⊆ B := by
  have hxSucc := mem_vbStage_succ_vbRank hx
  rw [vbStage_succ B (vbRank_isOrdinal B x), mem_vbSuccStep_iff_domain_range] at hxSucc
  exact hxSucc.2.2

theorem mem_function_of_inBooleanUniverse {B x : V} (hx : InBooleanUniverse B x) :
    x ∈ B ^ domain x := by
  letI : IsFunction x := isFunction_of_inBooleanUniverse hx
  exact mem_function_of_mem_function_of_subset (IsFunction.mem_function x)
    (range_subset_of_inBooleanUniverse hx)

theorem vbVal_mem_carrier {B x t : V} (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    x ‘ t ∈ B :=
  range_subset_of_mem_function (mem_function_of_inBooleanUniverse hx) _
    (value_mem_range (mem_function_of_inBooleanUniverse hx) ht)

theorem inBooleanUniverse_of_mem_domain {B x t : V} (hx : InBooleanUniverse B x)
    (ht : t ∈ domain x) : InBooleanUniverse B t :=
  ⟨vbRank B x, vbRank_isOrdinal B x, domain_subset_vbStage_vbRank hx t ht⟩

theorem vbRank_lt_of_mem_domain {B x t : V} (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    vbRank B t ∈ vbRank B x :=
  vbRank_lt_of_mem_stage (vbRank_isOrdinal B x) (domain_subset_vbStage_vbRank hx t ht)

/-- The `α`-th exact-rank layer of `V^B`: elements whose first appearance is `vbStage B (succ α)`. -/
noncomputable def vbLayer (B α : V) : V :=
  vbStage B (succ α) \ vbStage B α

instance vbLayer.definable (B : V) : ℒₛₑₜ-function₁[V] (vbLayer B) := by
  letI := vbStage.definable B
  unfold vbLayer
  definability

theorem mem_vbLayer_iff {B α x : V} (hα : IsOrdinal α) :
    x ∈ vbLayer B α ↔ InBooleanUniverse B x ∧ vbRank B x = α := by
  simp only [vbLayer, mem_sdiff_iff]
  constructor
  · rintro ⟨hxSucc, hxNot⟩
    have hxV : InBooleanUniverse B x := ⟨succ α, IsOrdinal.succ (α := α), hxSucc⟩
    have hSub : vbRank B x ⊆ α := vbRank_le_of_mem_succ hα hxSucc
    letI : IsOrdinal α := hα
    letI : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
    rcases (IsOrdinal.subset_iff (α := vbRank B x) (β := α)).mp hSub with hEq | hlt
    · exact ⟨hxV, hEq⟩
    · have hSuccSub : succ (vbRank B x) ⊆ α := IsOrdinal.succ_subset_of_mem hlt
      exact False.elim (hxNot (vbStage_mono B (IsOrdinal.succ (α := vbRank B x)) hα hSuccSub x
        (mem_vbStage_succ_vbRank hxV)))
  · rintro ⟨hxV, hRank⟩
    refine ⟨hRank ▸ mem_vbStage_succ_vbRank hxV, fun hxα ↦ ?_⟩
    have hlt := vbRank_lt_of_mem_stage hα hxα
    rw [hRank] at hlt
    exact mem_irrefl α hlt

theorem mem_vbLayer_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    x ∈ vbLayer B (vbRank B x) :=
  (mem_vbLayer_iff (vbRank_isOrdinal B x)).mpr ⟨hx, rfl⟩

/-! ### Part 2: Well-Foundedness of `OrdinalPairLT` and Rank-Decrease Lemmas -/

omit [V ⊧ₘ* 𝗭𝗙] in
/-- `OrdinalPairLT` is an internal well-founded, set-like class relation on `IsOrdinalPair`. -/
theorem ordinalPairLT_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (IsOrdinalPair (V := V)) OrdinalPairLT := by
  constructor
  · intro p hp
    refine ⟨ordinalPairInitialSegment p, fun q ↦ ?_⟩
    rw [mem_ordinalPairInitialSegment_iff_of_isOrdinalPair hp]
    exact ⟨fun hqp ↦ ⟨hqp.1, hqp⟩, fun h ↦ h.2⟩
  · intro A hA ⟨p₀, hp₀⟩
    have hAne : A ≠ ∅ := fun hEq ↦ not_mem_empty (hEq ▸ hp₀)
    obtain ⟨m, hmA, hLeast⟩ := exists_least_ordinalPairLT_of_ne_empty hA hAne
    refine ⟨m, hmA, fun q hqA hqm ↦ ?_⟩
    rcases hLeast q hqA with hEq | hmq
    · exact ordinalPairLT_irrefl (hA m hmA) (hEq ▸ hqm)
    · exact ordinalPairLT_irrefl (hA q hqA)
        (ordinalPairLT_trans (hA q hqA) (hA m hmA) (hA q hqA) hqm hmq)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem ordinalPairLT_kpair_iff {α₁ β₁ α₂ β₂ : V}
    (hα₁ : IsOrdinal α₁) (hβ₁ : IsOrdinal β₁)
    (hα₂ : IsOrdinal α₂) (hβ₂ : IsOrdinal β₂) :
    OrdinalPairLT ⟨α₁, β₁⟩ₖ ⟨α₂, β₂⟩ₖ ↔
      OrdinalLex3 (ordinalMax α₁ β₁) α₁ β₁ (ordinalMax α₂ β₂) α₂ β₂ := by
  simp [OrdinalPairLT, IsOrdinalPair, OrdinalLex3, OrdinalLex2, hα₁, hβ₁, hα₂, hβ₂]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMax_eq_left_of_subset {α β : V} (h : β ⊆ α) : ordinalMax α β = α :=
  union_eq_iff_right.mpr h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMax_eq_right_of_subset {α β : V} (h : α ⊆ β) : ordinalMax α β = β :=
  union_eq_iff_left.mpr h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMax_lt_of_both_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαγ : α ∈ γ) (hβγ : β ∈ γ) :
    ordinalMax α β ∈ γ := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · rwa [ordinalMax_eq_right_of_subset h]
  · rwa [ordinalMax_eq_left_of_subset h]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Decreasing the second coordinate strictly decreases an ordinal pair in `OrdinalPairLT`. -/
theorem ordinalPairLT_of_snd_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγβ : γ ∈ β) :
    OrdinalPairLT ⟨α, γ⟩ₖ ⟨α, β⟩ₖ := by
  have hγ : IsOrdinal γ := hβ.of_mem hγβ
  rw [ordinalPairLT_kpair_iff hα hγ hα hβ]
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hαβ | rfl | hβα
  · left
    rw [ordinalMax_eq_right_of_subset ((IsOrdinal.subset_iff (α := α) (β := β)).mpr (Or.inr hαβ))]
    exact ordinalMax_lt_of_both_lt hα hγ hαβ hγβ
  · right
    have hγSub : γ ⊆ α := (IsOrdinal.subset_iff (α := γ) (β := α)).mpr (Or.inr hγβ)
    refine ⟨?_, Or.inr ⟨rfl, hγβ⟩⟩
    rw [ordinalMax_eq_left_of_subset hγSub, ordinalMax_eq_left_of_subset (subset_refl α)]
  · right
    have hγα : γ ∈ α := hα.toIsTransitive.transitive β hβα γ hγβ
    have hγSub : γ ⊆ α := (IsOrdinal.subset_iff (α := γ) (β := α)).mpr (Or.inr hγα)
    have hβSub : β ⊆ α := (IsOrdinal.subset_iff (α := β) (β := α)).mpr (Or.inr hβα)
    refine ⟨?_, Or.inr ⟨rfl, hγβ⟩⟩
    rw [ordinalMax_eq_left_of_subset hγSub, ordinalMax_eq_left_of_subset hβSub]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Decreasing the first coordinate strictly decreases an ordinal pair in `OrdinalPairLT`. -/
theorem ordinalPairLT_of_fst_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγα : γ ∈ α) :
    OrdinalPairLT ⟨γ, β⟩ₖ ⟨α, β⟩ₖ := by
  have hγ : IsOrdinal γ := hα.of_mem hγα
  rw [ordinalPairLT_kpair_iff hγ hβ hα hβ]
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hαβ | rfl | hβα
  · right
    have hγβ : γ ∈ β := hβ.toIsTransitive.transitive α hαβ γ hγα
    have hγSub : γ ⊆ β := (IsOrdinal.subset_iff (α := γ) (β := β)).mpr (Or.inr hγβ)
    have hαSub : α ⊆ β := (IsOrdinal.subset_iff (α := α) (β := β)).mpr (Or.inr hαβ)
    refine ⟨?_, Or.inl hγα⟩
    rw [ordinalMax_eq_right_of_subset hγSub, ordinalMax_eq_right_of_subset hαSub]
  · right
    have hγSub : γ ⊆ α := (IsOrdinal.subset_iff (α := γ) (β := α)).mpr (Or.inr hγα)
    refine ⟨?_, Or.inl hγα⟩
    rw [ordinalMax_eq_right_of_subset hγSub, ordinalMax_eq_left_of_subset (subset_refl α)]
  · left
    rw [ordinalMax_eq_left_of_subset ((IsOrdinal.subset_iff (α := β) (β := α)).mpr (Or.inr hβα))]
    exact ordinalMax_lt_of_both_lt hγ hβ hγα hβα

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Decreasing the second coordinate and swapping (`⟨δ, α⟩ₖ < ⟨α, β⟩ₖ` for `δ ∈ β`). -/
theorem ordinalPairLT_swap_of_snd_lt {α β δ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hδβ : δ ∈ β) :
    OrdinalPairLT ⟨δ, α⟩ₖ ⟨α, β⟩ₖ := by
  have hδ : IsOrdinal δ := hβ.of_mem hδβ
  rw [ordinalPairLT_kpair_iff hδ hα hα hβ]
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hαβ | rfl | hβα
  · left
    rw [ordinalMax_eq_right_of_subset ((IsOrdinal.subset_iff (α := α) (β := β)).mpr (Or.inr hαβ))]
    exact ordinalMax_lt_of_both_lt hδ hα hδβ hαβ
  · right
    have hδSub : δ ⊆ α := (IsOrdinal.subset_iff (α := δ) (β := α)).mpr (Or.inr hδβ)
    refine ⟨?_, Or.inl hδβ⟩
    rw [ordinalMax_eq_right_of_subset hδSub, ordinalMax_eq_left_of_subset (subset_refl α)]
  · right
    have hδα : δ ∈ α := hα.toIsTransitive.transitive β hβα δ hδβ
    have hδSub : δ ⊆ α := (IsOrdinal.subset_iff (α := δ) (β := α)).mpr (Or.inr hδα)
    have hβSub : β ⊆ α := (IsOrdinal.subset_iff (α := β) (β := α)).mpr (Or.inr hβα)
    refine ⟨?_, Or.inl hδα⟩
    rw [ordinalMax_eq_right_of_subset hδSub, ordinalMax_eq_left_of_subset hβSub]

/-! ### Part 3: Mutually Recursive Valuation Functions `vbEqVal` and `vbMemVal` -/

noncomputable def vbEqFromHist (B h x y : V) : V :=
  (kpair.π₁ (h ‘ ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

noncomputable def vbMemFromHist (B h x y : V) : V :=
  (kpair.π₂ (h ‘ ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

instance vbEqFromHist.definable (B : V) : ℒₛₑₜ-function₃[V] (vbEqFromHist B) := by
  letI := vbRank.definable B
  unfold vbEqFromHist
  definability

instance vbMemFromHist.definable (B : V) : ℒₛₑₜ-function₃[V] (vbMemFromHist B) := by
  letI := vbRank.definable B
  unfold vbMemFromHist
  definability

def vbStepMemUB (B m O h x y b : V) : Prop :=
  b ∈ B ∧ ∀ t ∈ domain y, ⟨m ‘ ⟨vbEqFromHist B h x t, y ‘ t⟩ₖ, b⟩ₖ ∈ O

instance vbStepMemUB.definable (B m O : V) : ℒₛₑₜ-relation₄[V] (vbStepMemUB B m O) := by
  letI := vbEqFromHist.definable B
  unfold vbStepMemUB
  definability

def vbStepMemRel (B m O h x y b : V) : Prop :=
  vbStepMemUB B m O h x y b ∧ ∀ d : V, vbStepMemUB B m O h x y d → ⟨b, d⟩ₖ ∈ O

instance vbStepMemRel.definable (B m O : V) : ℒₛₑₜ-relation₄[V] (vbStepMemRel B m O) := by
  letI := vbStepMemUB.definable B m O
  unfold vbStepMemRel
  definability

def vbStepSubLB (B j c O h x y b : V) : Prop :=
  b ∈ B ∧ ∀ t ∈ domain x, ⟨b, j ‘ ⟨c ‘ (x ‘ t), vbMemFromHist B h t y⟩ₖ⟩ₖ ∈ O

instance vbStepSubLB.definable (B j c O : V) : ℒₛₑₜ-relation₄[V] (vbStepSubLB B j c O) := by
  letI := vbMemFromHist.definable B
  unfold vbStepSubLB
  definability

def vbStepSubRel (B j c O h x y b : V) : Prop :=
  vbStepSubLB B j c O h x y b ∧ ∀ d : V, vbStepSubLB B j c O h x y d → ⟨d, b⟩ₖ ∈ O

instance vbStepSubRel.definable (B j c O : V) : ℒₛₑₜ-relation₄[V] (vbStepSubRel B j c O) := by
  letI := vbStepSubLB.definable B j c O
  unfold vbStepSubRel
  definability

def vbStepEqRel (B j m c O h x y b : V) : Prop :=
  ∃ b₁ b₂ : V, vbStepSubRel B j c O h x y b₁ ∧ vbStepSubRel B j c O h y x b₂ ∧ b = m ‘ ⟨b₁, b₂⟩ₖ

instance vbStepEqRel.definable (B j m c O : V) :
    ℒₛₑₜ-relation₄[V] (vbStepEqRel B j m c O) := by
  letI := vbStepSubRel.definable B j c O
  unfold vbStepEqRel
  definability

noncomputable def vbRecStepEq (B j m c O p h : V) : V :=
  letI := vbStepEqRel.definable B j m c O
  {w ∈ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B ;
    vbStepEqRel B j m c O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w)}

noncomputable def vbRecStepMem (B m O p h : V) : V :=
  letI := vbStepMemRel.definable B m O
  {w ∈ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B ;
    vbStepMemRel B m O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w)}

instance vbRecStepEq.definable (B j m c O : V) :
    ℒₛₑₜ-function₂[V] (vbRecStepEq B j m c O) := by
  letI := vbLayer.definable B
  letI := vbStepEqRel.definable B j m c O
  have hd : ℒₛₑₜ-relation₃[V] (fun E p h : V ↦
      ∀ w, w ∈ E ↔ w ∈ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B ∧
        vbStepEqRel B j m c O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbRecStepEq B j m c O (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, vbRecStepEq, mem_sep_iff]

instance vbRecStepMem.definable (B m O : V) :
    ℒₛₑₜ-function₂[V] (vbRecStepMem B m O) := by
  letI := vbLayer.definable B
  letI := vbStepMemRel.definable B m O
  have hd : ℒₛₑₜ-relation₃[V] (fun M' p h : V ↦
      ∀ w, w ∈ M' ↔ w ∈ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B ∧
        vbStepMemRel B m O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbRecStepMem B m O (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, vbRecStepMem, mem_sep_iff]

noncomputable def vbRecStep (B j m c z p h : V) : V :=
  ⟨vbRecStepEq B j m c (booleanOrder B m c z) p h,
   vbRecStepMem B m (booleanOrder B m c z) p h⟩ₖ

instance vbRecStep.definable (B j m c z : V) :
    ℒₛₑₜ-function₂[V] (vbRecStep B j m c z) := by
  letI := vbRecStepEq.definable B j m c (booleanOrder B m c z)
  letI := vbRecStepMem.definable B m (booleanOrder B m c z)
  unfold vbRecStep
  definability

/-- The transfinite recursion over `(IsOrdinalPair, OrdinalPairLT)` assigning to each ordinal pair
`⟨α, β⟩ₖ` the pair of internal functions `⟨E_{α,β}, M_{α,β}⟩ₖ` on `vbLayer B α ×ˢ vbLayer B β`. -/
noncomputable def vbValLayerTable (B j m c z p : V) : V :=
  classRecursion (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (vbRecStep B j m c z) (vbRecStep.definable B j m c z) p

instance vbValLayerTable.definable (B j m c z : V) :
    ℒₛₑₜ-function₁[V] (vbValLayerTable B j m c z) :=
  classRecursion.definable (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (vbRecStep B j m c z) (vbRecStep.definable B j m c z)

/-- The Boolean equality truth value `‖x = y‖^B` for `x, y ∈ V^B`. -/
noncomputable def vbEqVal (B j m c z x y : V) : V :=
  (kpair.π₁ (vbValLayerTable B j m c z ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

/-- The Boolean membership truth value `‖x ∈ y‖^B` for `x, y ∈ V^B`. -/
noncomputable def vbMemVal (B j m c z x y : V) : V :=
  (kpair.π₂ (vbValLayerTable B j m c z ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

/-- The one-sided inclusion truth value `‖x ⊆ y‖^B = ⋀_{t ∈ dom x} (c(x(t)) ∨ ‖t ∈ y‖^B)`. -/
noncomputable def vbSubVal (B j m c z x y : V) : V :=
  booleanFamilyMeet B m c z (domain x) (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ)

instance vbEqVal.definable (B j m c z : V) : ℒₛₑₜ-function₂[V] (vbEqVal B j m c z) := by
  letI := vbValLayerTable.definable B j m c z
  letI := vbRank.definable B
  unfold vbEqVal
  definability

instance vbMemVal.definable (B j m c z : V) : ℒₛₑₜ-function₂[V] (vbMemVal B j m c z) := by
  letI := vbValLayerTable.definable B j m c z
  letI := vbRank.definable B
  unfold vbMemVal
  definability

private theorem vbValLayerTable_eq {B j m c z p : V} (hp : IsOrdinalPair p) :
    vbValLayerTable B j m c z p =
      vbRecStep B j m c z p
        (classFunctionRestriction (vbValLayerTable B j m c z)
          (vbValLayerTable.definable B j m c z)
          (relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
            ordinalPairLT_isWellFoundedClassRelation.setLike p)) :=
  classRecursion_eq (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (vbRecStep B j m c z) (vbRecStep.definable B j m c z) hp

/-- Inductive verification that at every ordinal pair `⟨α, β⟩ₖ`, the recursion table produces
total internal functions `E_{α,β}, M_{α,β} ∈ B ^ (vbLayer B α ×ˢ vbLayer B β)`. -/
theorem vbValLayerTable_isFunctionPair {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ p : V, IsOrdinalPair p →
      kpair.π₁ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ∧
      kpair.π₂ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) := by
  have hB := hComp.1
  letI := vbValLayerTable.definable B j m c z
  letI := vbLayer.definable B
  apply classRelation_induction (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (fun p ↦
      kpair.π₁ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ∧
      kpair.π₂ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)))
    (by definability)
  intro p hp ih
  rcases hp with ⟨α, β, rfl, hα, hβ⟩
  have hpOrd : IsOrdinalPair ⟨α, β⟩ₖ := IsOrdinalPair.mk hα hβ
  set Pred := relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
    ordinalPairLT_isWellFoundedClassRelation.setLike ⟨α, β⟩ₖ
  set hist := classFunctionRestriction (vbValLayerTable B j m c z)
    (vbValLayerTable.definable B j m c z) Pred
  have hEqTable : vbValLayerTable B j m c z ⟨α, β⟩ₖ =
      ⟨vbRecStepEq B j m c (booleanOrder B m c z) ⟨α, β⟩ₖ hist,
       vbRecStepMem B m (booleanOrder B m c z) ⟨α, β⟩ₖ hist⟩ₖ :=
    vbValLayerTable_eq hpOrd
  rw [hEqTable, kpair.π₁_kpair, kpair.π₂_kpair, kpair.π₁_kpair, kpair.π₂_kpair]
  have hHistVal : ∀ q : V, IsOrdinalPair q → OrdinalPairLT q ⟨α, β⟩ₖ →
      hist ‘ q = vbValLayerTable B j m c z q := by
    intro q hq hqlt
    have hqPred : q ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hq, hqlt⟩
    letI : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    exact value_eq_of_kpair_mem (IsFunction.mem_function hist)
      (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
  -- Helper: `vbEqFromHist` and `vbMemFromHist` land in `B` whenever the pair is strictly smaller.
  have hEqHistMem (x y : V) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
      (hlt : OrdinalPairLT ⟨vbRank B x, vbRank B y⟩ₖ ⟨α, β⟩ₖ) :
      vbEqFromHist B hist x y ∈ B := by
    have hPairOrd := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    have hFun := (ih _ hPairOrd hlt).1
    rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
    unfold vbEqFromHist
    rw [hHistVal _ hPairOrd hlt]
    exact range_subset_of_mem_function hFun _
      (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))
  have hMemHistMem (x y : V) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
      (hlt : OrdinalPairLT ⟨vbRank B x, vbRank B y⟩ₖ ⟨α, β⟩ₖ) :
      vbMemFromHist B hist x y ∈ B := by
    have hPairOrd := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    have hFun := (ih _ hPairOrd hlt).2
    rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
    unfold vbMemFromHist
    rw [hHistVal _ hPairOrd hlt]
    exact range_subset_of_mem_function hFun _
      (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))
  letI := vbEqFromHist.definable B
  letI := vbMemFromHist.definable B
  let O := booleanOrder B m c z
  -- Helper: existence and uniqueness of `vbStepSubRel` for `x ∈ L_γ, y ∈ L_δ` with `t ∈ dom x → (t, y) < (α, β)`.
  have hSubExists (x y : V) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
      (hDomLt : ∀ t ∈ domain x, OrdinalPairLT ⟨vbRank B t, vbRank B y⟩ₖ ⟨α, β⟩ₖ) :
      ∃! b : V, vbStepSubRel B j c O hist x y b := by
    let H : V := sep B (fun u ↦ ∃ t ∈ domain x, u = j ‘ ⟨c ‘ (x ‘ t), vbMemFromHist B hist t y⟩ₖ)
      (by definability)
    have hH : ∀ u, u ∈ H ↔ ∃ t ∈ domain x, u = j ‘ ⟨c ‘ (x ‘ t), vbMemFromHist B hist t y⟩ₖ := by
      intro u
      simp only [H, mem_sep_iff]
      constructor
      · exact And.right
      · rintro ⟨t, ht, rfl⟩
        have hValB := vbVal_mem_carrier hx ht
        have hMemB := hMemHistMem t y (inBooleanUniverse_of_mem_domain hx ht) hy (hDomLt t ht)
        exact ⟨hB.join_mem (hB.compl_mem hValB) hMemB, t, ht, rfl⟩
    obtain ⟨b, hbMeet⟩ := (hComp.2 H sep_subset).2
    have hLB : ∀ d : V, BooleanLowerBound B m c z H d ↔ vbStepSubLB B j c O hist x y d := by
      intro d
      simp only [BooleanLowerBound, vbStepSubLB, O]
      apply and_congr_right
      intro _
      constructor
      · intro hAll t ht
        exact hAll _ ((hH _).mpr ⟨t, ht, rfl⟩)
      · intro hAll u hu
        obtain ⟨t, ht, rfl⟩ := (hH u).mp hu
        exact hAll t ht
    have hbRel : vbStepSubRel B j c O hist x y b :=
      ⟨(hLB b).mp hbMeet.1, fun d hd ↦ hbMeet.2 d ((hLB d).mpr hd)⟩
    refine ExistsUnique.intro b hbRel ?_
    intro b' hb'
    exact hB.order_antisymm hb'.1.1 hbRel.1.1 (hbRel.2 b' hb'.1) (hb'.2 b hbRel.1)
  constructor
  · -- `E_{α, β} ∈ B ^ (L_α ×ˢ L_β)`
    apply mem_function.intro (by
      intro w hw
      have hwProd := (mem_sep_iff.mp hw).1
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hwProd)
    intro pair hpair
    obtain ⟨x, hxL, y, hyL, rfl⟩ := mem_prod_iff.mp hpair
    obtain ⟨hxV, hxRank⟩ := (mem_vbLayer_iff hα).mp hxL
    obtain ⟨hyV, hyRank⟩ := (mem_vbLayer_iff hβ).mp hyL
    obtain ⟨b₁, hb₁, hb₁Uniq⟩ := hSubExists x y hxV hyV (fun t ht ↦ by
      have hlt := vbRank_lt_of_mem_domain hxV ht
      rw [hxRank] at hlt
      rw [hyRank]
      exact ordinalPairLT_of_fst_lt hα hβ hlt)
    obtain ⟨b₂, hb₂, hb₂Uniq⟩ := hSubExists y x hyV hxV (fun s hs ↦ by
      have hlt := vbRank_lt_of_mem_domain hyV hs
      rw [hyRank] at hlt
      rw [hxRank]
      exact ordinalPairLT_swap_of_snd_lt hα hβ hlt)
    have hbMem : m ‘ ⟨b₁, b₂⟩ₖ ∈ B := hB.meet_mem hb₁.1.1 hb₂.1.1
    refine ExistsUnique.intro (m ‘ ⟨b₁, b₂⟩ₖ) ?_ ?_
    · exact mem_sep_iff.mpr
        ⟨by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
            kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hxL, hyL⟩, hbMem⟩,
         by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ⟨b₁, b₂, hb₁, hb₂, rfl⟩⟩
    · intro b hb
      have hRel : vbStepEqRel B j m c O hist x y b := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb).2
      obtain ⟨b₁', b₂', hb₁', hb₂', rfl⟩ := hRel
      rw [hb₁Uniq b₁' hb₁', hb₂Uniq b₂' hb₂']
  · -- `M_{α, β} ∈ B ^ (L_α ×ˢ L_β)`
    apply mem_function.intro (by
      intro w hw
      have hwProd := (mem_sep_iff.mp hw).1
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hwProd)
    intro pair hpair
    obtain ⟨x, hxL, y, hyL, rfl⟩ := mem_prod_iff.mp hpair
    obtain ⟨hxV, hxRank⟩ := (mem_vbLayer_iff hα).mp hxL
    obtain ⟨hyV, hyRank⟩ := (mem_vbLayer_iff hβ).mp hyL
    let H : V := sep B (fun u ↦ ∃ t ∈ domain y, u = m ‘ ⟨vbEqFromHist B hist x t, y ‘ t⟩ₖ)
      (by definability)
    have hH : ∀ u, u ∈ H ↔ ∃ t ∈ domain y, u = m ‘ ⟨vbEqFromHist B hist x t, y ‘ t⟩ₖ := by
      intro u
      simp only [H, mem_sep_iff]
      constructor
      · exact And.right
      · rintro ⟨t, ht, rfl⟩
        have hlt := vbRank_lt_of_mem_domain hyV ht
        rw [hyRank] at hlt
        have hEqB := hEqHistMem x t hxV (inBooleanUniverse_of_mem_domain hyV ht)
          (by rw [hxRank]; exact ordinalPairLT_of_snd_lt hα hβ hlt)
        exact ⟨hB.meet_mem hEqB (vbVal_mem_carrier hyV ht), t, ht, rfl⟩
    obtain ⟨b, hbJoin⟩ := (hComp.2 H sep_subset).1
    have hUB : ∀ d : V, BooleanUpperBound B m c z H d ↔ vbStepMemUB B m O hist x y d := by
      intro d
      simp only [BooleanUpperBound, vbStepMemUB, O]
      apply and_congr_right
      intro _
      constructor
      · intro hAll t ht
        exact hAll _ ((hH _).mpr ⟨t, ht, rfl⟩)
      · intro hAll u hu
        obtain ⟨t, ht, rfl⟩ := (hH u).mp hu
        exact hAll t ht
    have hbRel : vbStepMemRel B m O hist x y b :=
      ⟨(hUB b).mp hbJoin.1, fun d hd ↦ hbJoin.2 d ((hUB d).mpr hd)⟩
    refine ExistsUnique.intro b ?_ ?_
    · exact mem_sep_iff.mpr
        ⟨by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
            kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hxL, hyL⟩, hbRel.1.1⟩,
         by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hbRel⟩
    · intro b' hb'
      have hRel' : vbStepMemRel B m O hist x y b' := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb').2
      exact hB.order_antisymm hRel'.1.1 hbRel.1.1 (hRel'.2 b hbRel.1) (hbRel.2 b' hRel'.1)

/-! ### Exact Recursive Equations for `vbEqVal` and `vbMemVal` -/

theorem vbEqVal_mem {B j m c z o x y : V} (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z x y ∈ B := by
  have hPair := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hPair).1
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  exact range_subset_of_mem_function hFun _
    (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))

theorem vbMemVal_mem {B j m c z o x y : V} (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z x y ∈ B := by
  have hPair := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hPair).2
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  exact range_subset_of_mem_function hFun _
    (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))

/-- The exact recursive specification of `‖x ∈ y‖^B`:
`‖x ∈ y‖^B = ⋁_{t ∈ dom y} (‖x = t‖^B ∧ y(t))`. -/
theorem vbMemVal_isFamilyJoin {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    IsBooleanFamilyJoin B m c z (domain y)
      (fun t ↦ m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ) (vbMemVal B j m c z x y) := by
  set α := vbRank B x
  set β := vbRank B y
  have hα := vbRank_isOrdinal B x
  have hβ := vbRank_isOrdinal B y
  have hpOrd : IsOrdinalPair ⟨α, β⟩ₖ := IsOrdinalPair.mk hα hβ
  set Pred := relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
    ordinalPairLT_isWellFoundedClassRelation.setLike ⟨α, β⟩ₖ
  set hist := classFunctionRestriction (vbValLayerTable B j m c z)
    (vbValLayerTable.definable B j m c z) Pred
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hpOrd).2
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  have hEqTable : vbValLayerTable B j m c z ⟨α, β⟩ₖ =
      ⟨vbRecStepEq B j m c (booleanOrder B m c z) ⟨α, β⟩ₖ hist,
       vbRecStepMem B m (booleanOrder B m c z) ⟨α, β⟩ₖ hist⟩ₖ :=
    vbValLayerTable_eq hpOrd
  have hPairIn : ⟨⟨x, y⟩ₖ, vbMemVal B j m c z x y⟩ₖ ∈
      kpair.π₂ (vbValLayerTable B j m c z ⟨α, β⟩ₖ) := by
    have hDom : ⟨x, y⟩ₖ ∈ vbLayer B α ×ˢ vbLayer B β :=
      kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩
    obtain ⟨b, _, hkb⟩ := exists_of_mem_function hFun ⟨x, y⟩ₖ hDom
    have hVal : vbMemVal B j m c z x y = b := value_eq_of_kpair_mem hFun hkb
    exact hVal.symm ▸ hkb
  rw [hEqTable, kpair.π₂_kpair] at hPairIn
  have hRel : vbStepMemRel B m (booleanOrder B m c z) hist x y (vbMemVal B j m c z x y) := by
    simpa only [vbRecStepMem, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hPairIn).2
  have hHistEq (t : V) (ht : t ∈ domain y) :
      vbEqFromHist B hist x t = vbEqVal B j m c z x t := by
    have hlt := vbRank_lt_of_mem_domain hy ht
    have hqOrd := IsOrdinalPair.mk hα (vbRank_isOrdinal B t)
    have hqlt : OrdinalPairLT ⟨α, vbRank B t⟩ₖ ⟨α, β⟩ₖ := ordinalPairLT_of_snd_lt hα hβ hlt
    have hqPred : ⟨α, vbRank B t⟩ₖ ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hqOrd, hqlt⟩
    letI : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    have hVal : hist ‘ ⟨α, vbRank B t⟩ₖ = vbValLayerTable B j m c z ⟨α, vbRank B t⟩ₖ :=
      value_eq_of_kpair_mem (IsFunction.mem_function hist)
        (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
    unfold vbEqFromHist vbEqVal
    rw [hVal]
  refine ⟨hRel.1.1, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [← hHistEq t ht]
    exact hRel.1.2 t ht
  · intro d hd hUb
    apply hRel.2 d
    refine ⟨hd, fun t ht ↦ ?_⟩
    rw [hHistEq t ht]
    exact hUb t ht

theorem vbMemVal_eq_familyJoin {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z x y =
      booleanFamilyJoin B m c z (domain y) (fun t ↦ m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ) :=
  (hComp.1.booleanFamilyJoin_eq_of (vbMemVal_isFamilyJoin hComp hx hy)).symm

/-- The exact recursive specification of `‖x = y‖^B`:
`‖x = y‖^B = (⋀_{t ∈ dom x} (c(x(t)) ∨ ‖t ∈ y‖^B)) ∧ (⋀_{s ∈ dom y} (c(y(s)) ∨ ‖s ∈ x‖^B))`. -/
theorem vbEqVal_spec {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    IsBooleanFamilyMeet B m c z (domain x)
      (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) (vbSubVal B j m c z x y) ∧
    IsBooleanFamilyMeet B m c z (domain y)
      (fun s ↦ j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ) (vbSubVal B j m c z y x) ∧
    vbEqVal B j m c z x y = m ‘ ⟨vbSubVal B j m c z x y, vbSubVal B j m c z y x⟩ₖ := by
  have hB := hComp.1
  set α := vbRank B x
  set β := vbRank B y
  have hα := vbRank_isOrdinal B x
  have hβ := vbRank_isOrdinal B y
  have hpOrd : IsOrdinalPair ⟨α, β⟩ₖ := IsOrdinalPair.mk hα hβ
  set Pred := relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
    ordinalPairLT_isWellFoundedClassRelation.setLike ⟨α, β⟩ₖ
  set hist := classFunctionRestriction (vbValLayerTable B j m c z)
    (vbValLayerTable.definable B j m c z) Pred
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hpOrd).1
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  have hEqTable : vbValLayerTable B j m c z ⟨α, β⟩ₖ =
      ⟨vbRecStepEq B j m c (booleanOrder B m c z) ⟨α, β⟩ₖ hist,
       vbRecStepMem B m (booleanOrder B m c z) ⟨α, β⟩ₖ hist⟩ₖ :=
    vbValLayerTable_eq hpOrd
  have hPairIn : ⟨⟨x, y⟩ₖ, vbEqVal B j m c z x y⟩ₖ ∈
      kpair.π₁ (vbValLayerTable B j m c z ⟨α, β⟩ₖ) := by
    have hDom : ⟨x, y⟩ₖ ∈ vbLayer B α ×ˢ vbLayer B β :=
      kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩
    obtain ⟨b, _, hkb⟩ := exists_of_mem_function hFun ⟨x, y⟩ₖ hDom
    have hVal : vbEqVal B j m c z x y = b := value_eq_of_kpair_mem hFun hkb
    exact hVal.symm ▸ hkb
  rw [hEqTable, kpair.π₁_kpair] at hPairIn
  have hRel : vbStepEqRel B j m c (booleanOrder B m c z) hist x y (vbEqVal B j m c z x y) := by
    simpa only [vbRecStepEq, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hPairIn).2
  obtain ⟨b₁, b₂, hb₁, hb₂, hEqMeet⟩ := hRel
  have hHistMemLeft (t : V) (ht : t ∈ domain x) :
      vbMemFromHist B hist t y = vbMemVal B j m c z t y := by
    have hlt := vbRank_lt_of_mem_domain hx ht
    have hqOrd := IsOrdinalPair.mk (vbRank_isOrdinal B t) hβ
    have hqlt : OrdinalPairLT ⟨vbRank B t, β⟩ₖ ⟨α, β⟩ₖ := ordinalPairLT_of_fst_lt hα hβ hlt
    have hqPred : ⟨vbRank B t, β⟩ₖ ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hqOrd, hqlt⟩
    letI : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    have hVal : hist ‘ ⟨vbRank B t, β⟩ₖ = vbValLayerTable B j m c z ⟨vbRank B t, β⟩ₖ :=
      value_eq_of_kpair_mem (IsFunction.mem_function hist)
        (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
    unfold vbMemFromHist vbMemVal
    rw [hVal]
  have hHistMemRight (s : V) (hs : s ∈ domain y) :
      vbMemFromHist B hist s x = vbMemVal B j m c z s x := by
    have hlt := vbRank_lt_of_mem_domain hy hs
    have hqOrd := IsOrdinalPair.mk (vbRank_isOrdinal B s) hα
    have hqlt : OrdinalPairLT ⟨vbRank B s, α⟩ₖ ⟨α, β⟩ₖ := ordinalPairLT_swap_of_snd_lt hα hβ hlt
    have hqPred : ⟨vbRank B s, α⟩ₖ ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hqOrd, hqlt⟩
    letI : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    have hVal : hist ‘ ⟨vbRank B s, α⟩ₖ = vbValLayerTable B j m c z ⟨vbRank B s, α⟩ₖ :=
      value_eq_of_kpair_mem (IsFunction.mem_function hist)
        (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
    unfold vbMemFromHist vbMemVal
    rw [hVal]
  have hb₁Meet : IsBooleanFamilyMeet B m c z (domain x)
      (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) b₁ := by
    refine ⟨hb₁.1.1, fun t ht ↦ ?_, fun d hd hLow ↦ hb₁.2 d ⟨hd, fun t ht ↦ ?_⟩⟩
    · dsimp only; rw [← hHistMemLeft t ht]; exact hb₁.1.2 t ht
    · rw [hHistMemLeft t ht]; exact hLow t ht
  have hb₂Meet : IsBooleanFamilyMeet B m c z (domain y)
      (fun s ↦ j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ) b₂ := by
    refine ⟨hb₂.1.1, fun s hs ↦ ?_, fun d hd hLow ↦ hb₂.2 d ⟨hd, fun s hs ↦ ?_⟩⟩
    · dsimp only; rw [← hHistMemRight s hs]; exact hb₂.1.2 s hs
    · rw [hHistMemRight s hs]; exact hLow s hs
  have hSub₁ : vbSubVal B j m c z x y = b₁ := hB.booleanFamilyMeet_eq_of hb₁Meet
  have hSub₂ : vbSubVal B j m c z y x = b₂ := hB.booleanFamilyMeet_eq_of hb₂Meet
  rw [hSub₁, hSub₂]
  exact ⟨hb₁Meet, hb₂Meet, hEqMeet⟩

theorem vbSubVal_isFamilyMeet {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    IsBooleanFamilyMeet B m c z (domain x)
      (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) (vbSubVal B j m c z x y) :=
  (vbEqVal_spec hComp hx hy).1

theorem vbSubVal_mem {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbSubVal B j m c z x y ∈ B :=
  (vbSubVal_isFamilyMeet hComp hx hy).1

theorem vbEqVal_eq_meet_sub {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z x y = m ‘ ⟨vbSubVal B j m c z x y, vbSubVal B j m c z y x⟩ₖ :=
  (vbEqVal_spec hComp hx hy).2.2

theorem meet_eq_val_le_vbMemVal {B j m c z o x y t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ht : t ∈ domain y) :
    ⟨m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ, vbMemVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z :=
  (vbMemVal_isFamilyJoin hComp hx hy).2.1 t ht

end LO.FirstOrder.SetTheory
